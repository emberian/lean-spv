import LeanSpv.Verify.WordMap
import LeanSpv.Verify.KeccakGkrLut192Binary
import LeanSpv.Verify.KeccakGkrLut320Binary

/-!
# A shipped shader builds the byte tables of a GKR layer (`LeanSpv.Verify.KeccakGkrLut`)

`keccak_gkr_lut.comp` of dsig-vulkan, as its build compiles it for the challenge fields GF(2^192) and GF(2^320), whose elements
have `L = 6` and `L = 10` words. The kernels after it contract bits of a trace against 256 field elements, a byte at a time;
entry `(d, v)` of the table is the sum of the elements `8 d + t` for which bit `t` of `v` is set.

The two binaries lift to one program with different constants, so one proof about `L` covers both.
-/

namespace LeanSpv.Verify.KeccakGkrLut

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift KeccakGkrLut192

/-- XOR over the first `k` bits `t` of `v` that are set, of word `w` of element `8 d + t`. -/
def bits (coef : List (BitVec 32)) (L d v w : Nat) : Nat → BitVec 32
  | 0 => 0
  | t + 1 => bits coef L d v w t ^^^ if v.testBit t then coef[(8 * d + t) * L + w]?.getD 0 else 0

/-- What invocation `i` stores. -/
def out (coef : List (BitVec 32)) (L i : Nat) : BitVec 32 := bits coef L (i / L / 256) (i / L % 256) (i % L) 8

/-- The constants of the module for elements of `L` words. -/
def consts (L : BitVec 32) : List (Id × Value) :=
  [(12, .scalar (.u32 0)), (17, .scalar (.u32 (8192 * L))), (25, .scalar (.u32 L)), (34, .scalar (.u32 8)), (38, .scalar (.u32 255)),
    (52, .scalar (.u32 1)), (62, .scalar (.u32 0)), (76, .scalar (.u32 1)), (85, .scalar (.u32 64)), (86, .comp [.u32 64, .u32 1, .u32 1]),
    (60, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (81, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]

def kernel (L : BitVec 32) : Entry := { entry with consts := consts L }

theorem kernel_192 : KeccakGkrLut192.entry = kernel 6 := by decide +kernel
theorem kernel_320 : KeccakGkrLut320.entry = kernel 10 := by decide +kernel

/-! ## The run of an invocation -/

section
variable {L : BitVec 32} {p x : List (BitVec 32)} {y : List (Option (BitVec 32))}

/-- The registers that are read in more than one block. -/
def base (L : BitVec 32) : List (Id × Value) :=
  let v (i : Nat) : Value := .scalar (.ptr (varPtr .function i 0))
  (94, v 1) :: (95, v 2) :: (96, v 3) :: (97, v 4) :: (98, v 5) :: (99, v 6) :: (100, v 7) :: consts L

/-- The variables: the built-in, `i`, `e`, `w`, `d`, `v`, `x` and `t`. -/
def vars (g : List (Option (BitVec 32))) (i e w d v s t : BitVec 32) : List Var :=
  [(.private_, g), (.function, [some i]), (.function, [some e]), (.function, [some w]), (.function, [some d]), (.function, [some v]),
    (.function, [some s]), (.function, [some t])]

/-- An invocation at the start of a block. -/
def at_ (L : BitVec 32) (d : Dyn) (prev : Id) (st : List Simt.Frame) (vs : List Var) (po : Nat) : Thread :=
  { dyn := d, prev, stack := st, regs := base L, priv := varMem 0 vs, po }

theorem testBit_eq (v t : BitVec 32) : ((v >>> t.toNat) &&& 1#32 != 0#32) = v.toNat.testBit t.toNat := by
  rw [Nat.testBit, bne, bne, Bool.not_eq_eq_eq_not, Bool.not_not, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, show v.toNat >>> t.toNat &&& (1#32).toNat = 1 &&& v.toNat >>> t.toNat from Nat.and_comm _ _]
  rfl

/-- Steps of the last `m` rounds: a round for a bit that is set takes 14 more. -/
def steps (v : Nat) : Nat → Nat
  | 0 => 12
  | m + 1 => steps v m + if v.testBit (7 - m) then 34 else 20

theorem wp_loop {i d v w : BitVec 32} (hw : w.toNat < L.toNat) (hL : L.toNat ≤ 10) (hd32 : d.toNat < 32) (hx : 256 * L.toNat ≤ x.length)
    (hi : i.toNat < y.length) :
    ∀ (m : Nat) (t : BitVec 32), t.toNat + m = 8 → ∀ (G : Prop) g e s c prev st po,
      c.label = 117 → (G → s = bits x L.toNat d.toNat v.toNat w.toNat t.toNat) →
      Wp prog (mapMem p x y) noResults (steps v.toNat m) (Does x (outAt i.toNat) (some (bits x L.toNat d.toNat v.toNat w.toNat 8)) G)
        (at_ L c prev st (vars g i e w d v s t) po)
  | 0, t, ht, G, g, e, s, c, prev, st, po, hd, hs => by
    show Wp _ _ _ 12 _ _
    have hb : prog.block? c.label = some prog.blocks[4] := by rw [hd]; rfl
    wp_label
    refine wp_goto rfl hb rfl rfl fun c st hd => ?_
    have hb : prog.block? c.label = some prog.blocks[5] := by rw [hd]; rfl
    wp_label
    wp_get
    wp_bin (.bool (decide (t < 8#32)))
    refine wp_cond rfl hb rfl rfl rfl fun c st hd => ?_
    rw [decide_eq_false (by rw [BitVec.lt_def, show (8#32).toNat = 8 from rfl]; omega)] at hd
    have hb : prog.block? c.label = some prog.blocks[10] := by rw [hd]; rfl
    wp_label
    wp_get
    wp_get
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_out rfl hb rfl rfl i.toNat rfl rfl hi ?_
    refine .term rfl hb rfl rfl (.halt rfl (.store fun hG => ?_))
    rw [hs hG, show t.toNat = 8 by omega]
  | m + 1, t, ht, G, g, e, s, c, prev, st, po, hd, hs => by
    have ht1 : (t + 1#32).toNat = t.toNat + 1 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hm : 7 - m = t.toNat := by omega
    have ih := wp_loop (v := v) hw hL hd32 hx hi m (t + 1#32) (by omega)
    -- the end of a round
    have next : ∀ (G : Prop) s c prev st po regs, c.label = 139 → (G → s = bits x L.toNat d.toNat v.toNat w.toNat (t.toNat + 1)) →
        Ext (base L) regs → Wp prog (mapMem p x y) noResults (steps v.toNat m + 7)
          (Does x (outAt i.toNat) (some (bits x L.toNat d.toNat v.toNat w.toNat 8)) G)
          { at_ L c prev st (vars g i e w d v s t) po with regs } := by
      intro G s c prev st po regs hd hs hr
      refine .forget (r := base L) hr ?_
      show Wp _ _ _ _ _ (at_ L c prev st (vars g i e w d v s t) po)
      have hb : prog.block? c.label = some prog.blocks[8] := by rw [hd]; rfl
      wp_label
      refine wp_goto rfl hb rfl rfl fun c st hd => ?_
      have hb : prog.block? c.label = some prog.blocks[9] := by rw [hd]; rfl
      wp_label
      wp_get
      wp_bin (.u32 (t + 1#32))
      wp_set
      refine wp_goto rfl hb rfl rfl fun c st hd => ?_
      exact .forget (r := base L) (regs_ext (by kernel_rfl)) (ih _ g e s c _ st _ hd fun hG => by rw [ht1]; exact hs hG)
    obtain ⟨S, hS⟩ : ∃ S, steps v.toNat (m + 1) = S + 13 ∧ S = steps v.toNat m + 7 + if v.toNat.testBit t.toNat then 14 else 0 :=
      ⟨_, by rw [steps, hm]; split <;> omega, rfl⟩
    rw [hS.1]
    have hb : prog.block? c.label = some prog.blocks[4] := by rw [hd]; rfl
    wp_label
    refine wp_goto rfl hb rfl rfl fun c st hd => ?_
    have hb : prog.block? c.label = some prog.blocks[5] := by rw [hd]; rfl
    wp_label
    wp_get
    wp_bin (.bool (decide (t < 8#32)))
    refine wp_cond rfl hb rfl rfl rfl fun c st hd => ?_
    rw [decide_eq_true (by rw [BitVec.lt_def, show (8#32).toNat = 8 from rfl]; omega)] at hd
    have hb : prog.block? c.label = some prog.blocks[6] := by rw [hd]; rfl
    wp_label
    wp_get
    wp_get
    wp_bin (.u32 (v >>> t.toNat)) by (by
      show (do .ok (Value.scalar (← shift .u32 .shiftRightLogical v t.toNat)) : Res Value) = _
      rw [shift, ite_eq_right (by omega)]; rfl)
    wp_bin (.u32 (v >>> t.toNat &&& 1#32))
    wp_bin (.bool (v >>> t.toNat &&& 1#32 != 0#32))
    refine wp_cond rfl hb rfl rfl rfl fun c st hd => ?_
    rw [testBit_eq] at hd
    by_cases hbit : v.toNat.testBit t.toNat = true
    · rw [hbit] at hd
      rw [hS.2, ite_eq_left hbit]
      have hj : ((8#32 * d + t) * L + w).toNat = (8 * d.toNat + t.toNat) * L.toNat + w.toNat := by
        have h1 : (8#32 * d + t).toNat = 8 * d.toNat + t.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, show (8#32).toNat = 8 from rfl]; omega
        have h2 : (8 * d.toNat + t.toNat) * L.toNat ≤ 255 * 10 := Nat.mul_le_mul (by omega) hL
        rw [BitVec.toNat_add, BitVec.toNat_mul, h1]; omega
      have hlt : ((8#32 * d + t) * L + w).toNat < x.length := by
        have : (8 * d.toNat + t.toNat + 1) * L.toNat ≤ 256 * L.toNat := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega
      have hb : prog.block? c.label = some prog.blocks[7] := by rw [hd]; rfl
      wp_label
      wp_get
      wp_bin (.u32 (8#32 * d))
      wp_get
      wp_bin (.u32 (8#32 * d + t))
      wp_bin (.u32 ((8#32 * d + t) * L))
      wp_get
      wp_bin (.u32 ((8#32 * d + t) * L + w))
      refine wp_index rfl hb rfl rfl rfl rfl ?_
      refine wp_in rfl hb rfl rfl ((8#32 * d + t) * L + w).toNat rfl hlt fun u => ?_
      wp_get
      wp_bin (.u32 (s ^^^ u))
      wp_set
      refine wp_goto rfl hb rfl rfl fun c st hd => ?_
      refine next _ (s ^^^ u) c _ st _ _ hd (fun hG => ?_) (regs_ext (by kernel_rfl))
      rw [bits, ite_eq_left hbit, hG.2, hs hG.1, ← hj, List.getElem?_eq_getElem hlt, Option.getD_some]
    · rw [Bool.not_eq_true] at hbit
      rw [hbit] at hd
      rw [hS.2, ite_eq_right (by simp [hbit])]
      refine next _ s c _ st _ _ hd (fun hG => ?_) (regs_ext (by kernel_rfl))
      rw [bits, hbit, hs hG]; simp

/-- **From the comparison to the loop**: the element, the word, the byte and its value. -/
theorem wp_split {I : BitVec 32} (hL : L ≠ 0) {K : Nat} {P : List LaneEvent → Prop} {g : List (Option (BitVec 32))} {c : Dyn} {prev : Core.Id}
    {st : List Simt.Frame} {po : Nat} (hd : c.label = 106)
    (h : ∀ c prev st, c.label = 117 → Wp prog (mapMem p x y) noResults K P
      (at_ L c prev st (vars g I (I / L) (I - L * (I / L)) ((I / L) >>> 8) (I / L &&& 255#32) 0 0) po)) :
    Wp prog (mapMem p x y) noResults (K + 18) P
      (at_ L c prev st ((.private_, g) :: (.function, [some I]) :: List.replicate 6 (.function, [none])) po) := by
  have hb : prog.block? c.label = some prog.blocks[3] := by rw [hd]; rfl
  wp_label
  wp_get
  wp_bin (.u32 (I / L)) by (by
    show (do .ok (Value.scalar (← intBin .u32 .uDiv _ L)) : Res Value) = _
    rw [intBin, ite_eq_right hL]; rfl)
  wp_set
  wp_get
  wp_get
  wp_bin (.u32 (L * (I / L)))
  wp_bin (.u32 (I - L * (I / L)))
  wp_set
  wp_get
  wp_bin (.u32 ((I / L) >>> 8))
  wp_set
  wp_get
  wp_bin (.u32 (I / L &&& 255#32))
  wp_set
  wp_set
  wp_set
  refine wp_goto rfl hb rfl rfl fun c st hd => ?_
  exact .forget (r := base L) (regs_ext (by kernel_rfl)) (h c _ st hd)

/-- **The run of invocation `i`**, whatever it loads. -/
theorem lane_wp {i : Nat} (hi : i < 8192 * L.toNat) (h0 : 0 < L.toNat) (hL : L.toNat ≤ 10) (hx : 256 * L.toNat ≤ x.length) (hy : 8192 * L.toNat ≤ y.length)
    (β : BuiltInVar → Nat → Nat) (hβ : β .globalInvocationId 0 = i) :
    Wp prog (mapMem p x y) noResults (steps (i / L.toNat % 256) 8 + 40) (Does x (outAt i) (some (out x L.toNat i)) True) ((kernel L).lane β) := by
  have hLne : L ≠ 0 := fun h => by rw [h] at h0; exact absurd h0 (by decide)
  have hlim : (8192#32 * L).toNat = 8192 * L.toNat := by
    rw [BitVec.toNat_mul, show (8192#32).toNat = 8192 from rfl]; omega
  -- the loop, from the values that the invocation has derived from its number
  have loop : ∀ (I : BitVec 32), I.toNat = i → ∀ g c prev st po, c.label = 117 →
      Wp prog (mapMem p x y) noResults (steps (i / L.toNat % 256) 8) (Does x (outAt i) (some (out x L.toNat i)) True)
        (at_ L c prev st (vars g I (I / L) (I - L * (I / L)) ((I / L) >>> 8) (I / L &&& 255#32) 0 0) po) := by
    intro I h1 g c prev st po hc
    have he : (I / L).toNat = i / L.toNat := by rw [BitVec.toNat_udiv, h1]
    have helt : i / L.toNat < 8192 := (Nat.div_lt_iff_lt_mul h0).mpr hi
    have hd : ((I / L) >>> 8).toNat = i / L.toNat / 256 := by rw [BitVec.toNat_ushiftRight, he, Nat.shiftRight_eq_div_pow]
    have hv : (I / L &&& 255#32).toNat = i / L.toNat % 256 := by
      rw [BitVec.toNat_and, he]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have hmul : L.toNat * (i / L.toNat) ≤ i := Nat.mul_div_le ..
    have hw : (I - L * (I / L)).toNat = i % L.toNat := by
      have h2 := Nat.div_add_mod i L.toNat
      rw [BitVec.toNat_sub, BitVec.toNat_mul, he, h1]
      generalize L.toNat * (i / L.toNat) = z at h2 hmul ⊢
      omega
    have h := wp_loop (p := p) (x := x) (y := y) (i := I) (d := (I / L) >>> 8) (v := I / L &&& 255#32) (w := I - L * (I / L)) (L := L)
      (by rw [hw]; exact Nat.mod_lt _ h0) hL (by rw [hd]; omega) hx (by omega) 8 0 rfl True g (I / L) 0 c prev st po hc fun _ => rfl
    rw [h1, hd, hv, hw] at h
    exact h
  have h1 : (BitVec.ofNat 32 (β .globalInvocationId 0)).toNat = i := by rw [hβ]; exact Nat.mod_eq_of_lt (by omega)
  generalize steps (i / L.toNat % 256) 8 = S at loop ⊢
  show Wp _ _ _ _ _ { (kernel L).lane β with priv := varMem 0 [] }
  have hb : prog.block? ((kernel L).lane β).dyn.label = some prog.blocks[0] := rfl
  wp_label
  wp_new
  wp_set
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 1
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 2
  refine wp_goto rfl hb rfl rfl fun c st hd => ?_
  have hb : prog.block? c.label = some prog.blocks[1] := by rw [hd]; rfl
  wp_label
  iterate 7 wp_new
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_get
  wp_set
  wp_get
  wp_bin (.bool (decide (8192#32 * L ≤ BitVec.ofNat 32 (β .globalInvocationId 0))))
  refine wp_cond rfl hb rfl rfl rfl fun c st hd => ?_
  rw [decide_eq_false (by rw [BitVec.le_def, h1, hlim]; omega)] at hd
  exact .forget (r := base L) (regs_ext (by kernel_rfl)) (wp_split hLne hd fun c prev st hd => loop _ h1 _ c prev st _ hd)

/-- What the host has to provide: 256 elements in the input and room for the table in the output. -/
structure Ready (L : Nat) (x : List (BitVec 32)) (y : List (Option (BitVec 32))) : Prop where
  input  : 256 * L ≤ x.length
  output : 8192 * L ≤ y.length

/-- The dispatch of the prover: `128 L` workgroups of 64, one invocation for each word of the table. -/
theorem wordMap (h0 : 0 < L.toNat) (hL : L.toNat ≤ 10) (h : Ready L.toNat x y) :
    WordMap (kernel L) (128 * L.toNat) p x y (fun i => some (out x L.toNat i)) where
  row := ⟨64, rfl⟩
  numbers := by show 128 * L.toNat * 64 ≤ _; omega
  steady := show Verify.steady prog = true by decide +kernel
  barriers := show fullBarriers prog = true by decide +kernel
  alone := show noCollectives prog = true by decide +kernel
  room i _ hi _ := by have : i < 128 * L.toNat * 64 := hi; have := h.output; omega
  lane i hi := ⟨_, lane_wp (by have : i < 128 * L.toNat * 64 := hi; omega) h0 hL h.input h.output⟩

end

/-- Invocation `(256 d + v) L + w` stores word `w` of entry `(d, v)`. -/
theorem out_entry (coef : List (BitVec 32)) {L d v w : Nat} (hv : v < 256) (hw : w < L) :
    out coef L ((256 * d + v) * L + w) = bits coef L d v w 8 := by
  have h0 : 0 < L := by omega
  have h1 : ((256 * d + v) * L + w) / L = 256 * d + v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hw, Nat.zero_add]
  have h2 : ((256 * d + v) * L + w) % L = w := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  rw [out, h1, h2, show (256 * d + v) / 256 = d by omega, show (256 * d + v) % 256 = v by omega]

/-- What the two instances have in common. -/
theorem verified {e : Entry} {ws : Array UInt32} {L : BitVec 32} (he : e = kernel L) (hc : CompilesTo ws e) (h0 : 0 < L.toNat) (hL : L.toNat ≤ 10)
    {p coef : List (BitVec 32)} {y : List (Option (BitVec 32))} (h : Ready L.toNat coef y) (n : Nat) :
    let D := e.dispatch (128 * L.toNat) n (mapMem p coef y)
    CompilesTo ws e ∧ (∀ pol (w : Fin D.numWg) (g : Fin D.sgPerWg), Safe pol (D.env w g) D.prog (D.start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}, VulkanDispatchExec pol D R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
      (0 < n → ∀ d v w, d < 32 → v < 256 → w < L.toNat →
        R.out (outAt ((256 * d + v) * L.toNat + w)) = word (bits coef L.toNat d v w 8)) := by
  subst he
  have hv := (wordMap (p := p) h0 hL h).verified n
  refine ⟨hc, hv.1, fun he => ⟨(hv.2 he).1, (hv.2 he).2.1, fun hn d v w hd hv' hw => ?_⟩⟩
  refine (hv.2 he).2.2 hn _ _ ?_ (congrArg some (out_entry coef hv' hw))
  have : (256 * d + v + 1) * L.toNat ≤ 8192 * L.toNat := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this
  show _ < 128 * L.toNat * 64
  omega

theorem inhabited {e : Entry} {L : BitVec 32} (he : e = kernel L) (h0 : 0 < L.toNat) (hL : L.toNat ≤ 10) {p coef : List (BitVec 32)}
    {y : List (Option (BitVec 32))} (h : Ready L.toNat coef y) (n : Nat) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (e.dispatch (128 * L.toNat) n (mapMem p coef y)) R ex := by
  subst he
  exact (wordMap h0 hL h).inhabited n pol

#leanspv_verify_axioms wordMap
#leanspv_verify_axioms verified
#leanspv_verify_axioms inhabited
#leanspv_verify_axioms out_entry

end LeanSpv.Verify.KeccakGkrLut
