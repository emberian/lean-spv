"""Jobs for `leanspv-inspect --run` with results computed here, independently of the shaders.

`reedsol_turbine`: parity is the evaluation of the polynomial through the data shreds, by Lagrange
interpolation over GF(2^8); the shader uses an additive FFT. `blake3_lthash`: BLAKE3 with extended
output, from its specification, and lane-wise sums modulo 2^16.
"""
import functools, operator, struct

# ---------------------------------------------------------------- GF(2^8), x^8 + x^4 + x^3 + x^2 + 1


def gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = a << 1 ^ (0x11D if a & 0x80 else 0)
        b >>= 1
    return r


def ginv(a):
    r = 1
    for _ in range(254):
        r = gmul(r, a)
    return r


def interpolate(points, x):
    """Coefficients c with P(x) = sum c[i] * P(points[i]) for deg P < len(points)."""
    out = []
    for i in points:
        num = den = 1
        for m in points:
            if m != i:
                num, den = gmul(num, x ^ m), gmul(den, i ^ m)
        out.append(gmul(num, ginv(den)))
    return out


def evaluate(points, shreds, x):
    out = bytearray(len(shreds[0]))
    for c, s in zip(interpolate(points, x), shreds):
        table = [gmul(c, b) for b in range(256)]
        for j, b in enumerate(s):
            out[j] ^= table[b]
    return bytes(out)


def cantor_tables():
    """Contents of binding 0 as the host program prepares them."""
    s = [list(range(256))]
    for j in range(1, 8):
        s.append([gmul(s[j - 1][x], s[j - 1][x ^ 1 << j - 1]) for x in range(256)])
    sbar = b""
    for j in range(8):
        n = ginv(s[j][1 << j])
        sbar += bytes(gmul(v, n) for v in s[j])
    prime = [1]
    for l in range(1, 8):
        p = 1
        for k in range(1, 1 << l):
            p = gmul(p, k)
        prime.append(gmul(p, ginv(s[l][1 << l])))
    b = []
    for i in range(256):
        p = 1
        for j in range(8):
            if i >> j & 1:
                p = gmul(p, prime[j])
        b.append(p)
    return sbar + bytes(b) + bytes(map(ginv, b))


def erasure_weights(gone, n):
    """prod (i - e) over the erased e != i, inverted at the erased positions."""
    out = []
    for i in range(n):
        p = 1
        for e in range(n):
            if gone[e] and e != i:
                p = gmul(p, i ^ e)
        out.append(ginv(p) if gone[i] else p)
    return bytes(out)


def noise(n, seed):
    x, out = seed * 2654435761 % 2**32 or 1, bytearray()
    for _ in range(n):
        x ^= x << 13 & 0xFFFFFFFF
        x ^= x >> 17
        x ^= x << 5 & 0xFFFFFFFF
        out.append(x >> 11 & 0xFF)
    return bytes(out)


def reedsol(k, m, size, erased=None, corrupt=None):
    """Encode (`erased is None`) or recover one set of shreds of `size` bytes."""
    total, stride = k + m, (size + 3) // 4 + 1
    data = [noise(size, 7 * i + 1) for i in range(k)]
    full = data + [evaluate(range(k), data, k + j) for j in range(m)]
    pad = lambda s: s + b"\xEE" * (4 * stride - size)
    if erased is None:
        lg = k.bit_length() - 1
        assert 1 << lg == k
        desc = [0, k, m, k, size, stride, 0, lg] + [0] * 80
        arena = b"".join(map(pad, data)) + b"\xEE" * (4 * stride * m)
        want, status = b"".join(map(pad, full)), 0
    else:
        n = 16
        while n <= total - 1:
            n *= 2
        gone, left = [True] * n, k
        for i in range(min(n, total)):
            if i not in erased and left:
                gone[i], left = False, left - 1
        assert left == 0
        bits = lambda f: [sum(1 << b for b in range(32) if f(32 * w + b)) for w in range(8)]
        desc = [1, k, m, n, size, stride, 0, n.bit_length() - 1]
        desc += bits(lambda i: i in erased) + bits(lambda i: i < n and gone[i])
        desc += list(struct.unpack("<64I", erasure_weights(gone, n).ljust(256, b"\0")))
        held = [bytearray(s) for s in full]
        if corrupt is not None:
            held[corrupt][3] ^= 0x40
        arena = b"".join(b"\xEE" * (4 * stride) if i in erased else pad(bytes(s)) for i, s in enumerate(held))
        want = b"".join(pad(full[i]) if i in erased else pad(bytes(held[i])) for i in range(total))
        status = int(corrupt is not None)
    # the last word of a shred is written through a mask, so padding survives where the kernel stores
    job = {"groups": [((size + 3) // 4 + 31) // 32, 1, 1], "subgroupSize": 128,
           "push": struct.pack("<4I", 1, 0, 0, 0).hex(),
           "buffers": {"0": cantor_tables().hex(), "1": struct.pack("<88I", *desc).hex(),
                       "2": arena.hex(), "3": bytes(4).hex()}}
    return job, {"2": want.hex(), "3": struct.pack("<I", status).hex()}


# ---------------------------------------------------------------- BLAKE3

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
START, END, PARENT, ROOT = 1, 2, 4, 8


def compress(cv, m, counter, length, flags):
    s = cv + IV[:4] + [counter & 0xFFFFFFFF, counter >> 32, length, flags]
    rot = lambda x, n: (x >> n | x << 32 - n) & 0xFFFFFFFF

    def g(a, b, c, d, x, y):
        s[a] = s[a] + s[b] + x & 0xFFFFFFFF
        s[d] = rot(s[d] ^ s[a], 16)
        s[c] = s[c] + s[d] & 0xFFFFFFFF
        s[b] = rot(s[b] ^ s[c], 12)
        s[a] = s[a] + s[b] + y & 0xFFFFFFFF
        s[d] = rot(s[d] ^ s[a], 8)
        s[c] = s[c] + s[d] & 0xFFFFFFFF
        s[b] = rot(s[b] ^ s[c], 7)

    for _ in range(7):
        for i, q in enumerate([(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                               (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]):
            g(*q, m[2 * i], m[2 * i + 1])
        m = [m[p] for p in PERM]
    return [s[i] ^ s[i + 8] for i in range(8)] + [s[i + 8] ^ cv[i] for i in range(8)]


def blake3(msg, out_len):
    words = lambda b: list(struct.unpack("<16I", b.ljust(64, b"\0")))

    def node(chunk_index, part):
        """The last compression of a subtree, not yet applied: (cv, block, counter, length, flags)."""
        if len(part) <= 1024:
            cv, blocks = IV, [part[i:i + 64] for i in range(0, max(len(part), 1), 64)]
            for i, b in enumerate(blocks[:-1]):
                cv = compress(cv, words(b), chunk_index, 64, START * (i == 0))[:8]
            return cv, words(blocks[-1]), chunk_index, len(blocks[-1]), START * (len(blocks) == 1) | END
        left = 1024
        while 2 * left < len(part):
            left *= 2
        kids = [node(chunk_index, part[:left]), node(chunk_index + left // 1024, part[left:])]
        return IV, sum((compress(*k)[:8] for k in kids), []), 0, 64, PARENT

    cv, block, _, length, flags = node(0, msg)
    out = b"".join(struct.pack("<16I", *compress(cv, block, i, length, flags | ROOT))
                   for i in range((out_len + 63) // 64))
    return out[:out_len]


assert blake3(b"", 32).hex() == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"


def lthash(accounts):
    """Kernel mode 0 on (post, prev) pairs of `(lamports, data, executable, owner)` or None."""
    arena, items, total = b"", b"", [0] * 1024
    for n, sides in enumerate(accounts):
        key, off = noise(32, 1000 + n), []
        for sign, side in zip((1, -1), sides):
            lamports, data, executable, owner = side or (0, b"", 0, bytes(32))
            off += [len(arena), len(data)]
            arena += data
            if side and lamports:
                msg = struct.pack("<Q", lamports) + data + bytes([executable]) + owner + key
                for i, v in enumerate(struct.unpack("<1024H", blake3(msg, 2048))):
                    total[i] = (total[i] + sign * v) % 65536
        post, prev = (s or (0, b"", 0, bytes(32)) for s in sides)
        flags = (sides[0] is not None) | (sides[1] is not None) << 1
        items += key + post[3] + prev[3] + struct.pack("<QQ", post[0], prev[0]) + struct.pack("<4I", *off)
        items += struct.pack("<4I", flags, post[2] | prev[2] << 8, 0, 0)
    arena += bytes(8 + -len(arena) % 4)
    job = {"groups": [1, 1, 1], "subgroupSize": 32, "push": struct.pack("<4I", len(accounts), 0, 0, 0).hex(),
           "buffers": {"0": items.hex(), "1": arena.hex(), "2": bytes(2048).hex()}}
    return job, {"2": struct.pack("<1024H", *total).hex()}


def lthash_reduce(parts):
    """Kernel mode 1: lane-wise sum of partial results."""
    rows = [struct.unpack("<1024H", noise(2048, 50 + i)) for i in range(parts)]
    total = [sum(c) % 65536 for c in zip(*rows)]
    buf = b"".join(struct.pack("<1024H", *r) for r in rows)
    job = {"groups": [4, 1, 1], "subgroupSize": 32, "push": struct.pack("<4I", parts, 1, 0, 0).hex(),
           "buffers": {"0": bytes(4).hex(), "1": bytes(4).hex(), "2": buf.hex()}}
    return job, {"2": (struct.pack("<1024H", *total) + buf[2048:]).hex()}


def all_reduce(values):
    """Eight invocations in two subgroups of four; every one ends up with the sum."""
    job = {"groups": [1, 1, 1], "subgroupSize": 4,
           "buffers": {"0": struct.pack("<8I", *values).hex(), "1": bytes(32).hex()}}
    return job, {"0": struct.pack("<8I", *values).hex(), "1": struct.pack("<I", sum(values) % 2**32).hex() * 8}


def subgroup_reduce(values):
    """64 invocations in two subgroups of 32 add up 64 words."""
    data = struct.pack("<64I", *values).hex()
    job = {"groups": [1, 1, 1], "subgroupSize": 32, "buffers": {"0": data, "1": bytes(4).hex()}}
    return job, {"0": data, "1": struct.pack("<I", sum(values) % 2**32).hex()}


def lthash_waves():
    """Four partial hashes of 256 16-bit integers, one per subgroup of 32."""
    data = noise(4 * 512, 77)
    rows = [struct.unpack("<256H", data[512 * g:512 * (g + 1)]) for g in range(4)]
    job = {"groups": [1, 1, 1], "subgroupSize": 32, "buffers": {"0": data.hex(), "1": bytes(512).hex()}}
    return job, {"0": data.hex(), "1": struct.pack("<256H", *(sum(c) % 65536 for c in zip(*rows))).hex()}


def mixed_widths(hdr, total, regs, hash_):
    """See `tests/shaders/mixed_widths.spvasm`: 32- and 64-bit members in one binding, and a 64-bit switch."""
    def pack(t, r, h):
        return struct.pack("<IIQ4Q4I", hdr, 0, t, *r, *h).hex()
    new = [{0x1_0000_0005: 1000, 5: 2000}.get(r, (r + (hdr << 32)) % 2**64) for r in regs]
    job = {"groups": [1, 1, 1], "subgroupSize": 4, "buffers": {"0": pack(total, regs, hash_)}}
    return job, {"0": pack((total + sum(new)) % 2**64, new, [h ^ r >> 32 for h, r in zip(hash_, new)])}


ACCOUNTS = [((5_000_000_000, noise(83, 3), 0, noise(32, 4)), (7, noise(83, 5), 1, noise(32, 6))),
            ((0, noise(10, 7), 0, noise(32, 8)), (2**40 + 9, noise(0, 9), 0, noise(32, 10)))]

# name -> (module, job and expected final buffers)
def fission_scan(start, cap, fees):
    """Transactions one after another; the accumulator stops at the cap."""
    acc, before = min(start, cap), []
    for f in fees:
        before.append(acc)
        acc = min(acc + f, cap)
    data = struct.pack("<130I", start, cap, *fees).hex()
    return (dict(subgroupSize=32, buffers={"0": data, "1": "00" * 512}), {"1": struct.pack("<128I", *before).hex()})


def gf64_mul(a, b):
    """X^64 = X^4 + X^3 + X + 1."""
    r = 0
    for i in range(64):
        r ^= a if b >> i & 1 else 0
        a = (a << 1 ^ (0x1B if a >> 63 else 0)) & (1 << 64) - 1
    return r


def gf64_butterfly(twiddles, data):
    want = []
    for w, e, o in zip(twiddles, data[::2], data[1::2]):
        want += [e ^ gf64_mul(w, o), e ^ gf64_mul(w, o) ^ o]
    return (dict(subgroupSize=32, buffers={"0": struct.pack("<32Q", *twiddles).hex(), "1": struct.pack("<64Q", *data).hex()}),
            {"1": struct.pack("<64Q", *want).hex()})


def blake3_blocks(x):
    """32 compressions of 28 words each: chaining value, block, counter, block length, flags."""
    want = []
    for t in range(32):
        w = list(x[28 * t:28 * t + 28])
        want += compress(w[:8], w[8:24], w[24] | w[25] << 32, w[26], w[27])
    return (dict(subgroupSize=32, buffers={"0": struct.pack("<896I", *x).hex(), "1": "00" * 2048}),
            {"1": struct.pack("<512I", *want).hex()})


# ---------------------------------------------------------------- shipped shaders of dsig-vulkan


def words32(n, seed):
    return struct.unpack(f"<{n}I", noise(4 * n, seed))


def gkr_byte_tables(limbs, groups):
    """Entry (d, v) is the sum of the field elements 8 d + t over the bits t of v; here the entries below 64 `groups` words."""
    coef, want = words32(256 * limbs, 90), []
    for i in range(64 * groups):
        d, v, w = i // limbs // 256, i // limbs % 256, i % limbs
        x = 0
        for t in range(8):
            x ^= coef[(8 * d + t) * limbs + w] if v >> t & 1 else 0
        want.append(x)
    return (dict(groups=[groups, 1, 1], subgroupSize=32, buffers={"0": struct.pack(f"<{len(coef)}I", *coef).hex(), "1": "00" * 256 * groups}),
            {"1": struct.pack(f"<{len(want)}I", *want).hex()})


def gkr_reduce(n, ranges):
    rows, want = words32(n * ranges, 91), [0] * n
    for r in range(ranges):
        want = [a ^ b for a, b in zip(want, rows[r * n:])]
    return (dict(groups=[(n + 63) // 64, 1, 1], subgroupSize=64, push=struct.pack("<2I", n, ranges).hex(),
                 buffers={"0": struct.pack(f"<{n * ranges}I", *rows).hex(), "1": "00" * 4 * n}), {"1": struct.pack(f"<{n}I", *want).hex()})


def keccak256(msg):
    """The original Keccak padding, from the specification of Keccak-f[1600]."""
    mask, rot = 2**64 - 1, lambda v, r: (v << r | v >> 64 - r) & 2**64 - 1
    constants, lfsr = [], 1
    for _ in range(24):
        c = 0
        for j in range(7):
            c |= (lfsr & 1) << (1 << j) - 1
            lfsr = lfsr << 1 ^ (0x171 if lfsr >> 7 else 0)
        constants.append(c)
    msg += b"\x01" + bytes(-(len(msg) + 1) % 136)
    msg = msg[:-1] + bytes([msg[-1] | 0x80])
    a = [[0] * 5 for _ in range(5)]
    for at in range(0, len(msg), 136):
        for i, v in enumerate(struct.unpack("<17Q", msg[at:at + 136])):
            a[i % 5][i // 5] ^= v
        for rc in constants:
            c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
            a = [[a[x][y] ^ c[x - 1] ^ rot(c[(x + 1) % 5], 1) for y in range(5)] for x in range(5)]
            x, y, cur = 1, 0, a[1][0]
            for t in range(24):
                x, y = y, (2 * x + 3 * y) % 5
                cur, a[x][y] = a[x][y], rot(cur, (t + 1) * (t + 2) // 2 % 64)
            a = [[a[x][y] ^ ~a[(x + 1) % 5][y] & mask & a[(x + 2) % 5][y] for y in range(5)] for x in range(5)]
            a[0][0] ^= rc
    return struct.pack("<4Q", *(a[i][0] for i in range(4)))


def tree_hash(domain, tree, level, index, data, width):
    """Digest of `width` bytes in a slot of 48: one Keccak-256 call for 32 bytes, two joined above that."""
    call = lambda branch: keccak256(struct.pack(">BQQQB", domain, tree, level, index, branch) + data)
    return (call(0) + (call(1) if width > 32 else b""))[:width].ljust(48, b"\0")


def merkle_node(first, width, tree, level, digest_words):
    size = 8 * digest_words
    nodes = [noise(size, 100 + i).ljust(48, b"\0") for i in range(2 * (first + width))]
    want = list(nodes)
    for k in range(width):
        p = first + k
        want[p] = tree_hash(0x1B, tree, level, k, nodes[2 * p][:size] + nodes[2 * p + 1][:size], size)
    return (dict(groups=[1, 1, 1], subgroupSize=32, push=struct.pack("<5I", first, width, tree, level, digest_words).hex(),
                 buffers={"0": b"".join(nodes).hex()}), {"0": b"".join(want).hex()})


def merkle_leaf(leaves, leaf_words, tree, digest_words, by_column=False):
    rows = noise(8 * leaves * leaf_words, 92)
    want = b"".join(tree_hash(0x1A, tree, 0, j, rows[8 * leaf_words * j:8 * leaf_words * (j + 1)], 8 * digest_words) for j in range(leaves))
    if by_column:
        rows = b"".join(rows[8 * (leaf_words * j + k):][:8] for k in range(leaf_words) for j in range(leaves))
    return (dict(groups=[(leaves + 63) // 64, 1, 1], subgroupSize=32,
                 push=struct.pack("<7I", leaves, leaf_words, tree, leaves if by_column else 0, digest_words, 0, 1).hex(),
                 buffers={"0": rows.hex(), "1": bytes(48 * leaves).hex()}), {"1": want.hex()})


def mobius(rows, m):
    """Every word becomes the sum over the subsets of its index."""
    data = list(struct.unpack(f"<{rows << m}Q", noise(8 * rows << m, 93)))
    want = []
    for r in range(rows):
        row = data[r << m:(r + 1) << m]
        want += [functools.reduce(operator.xor, (row[j] for j in range(1 << m) if j & i == j)) for i in range(1 << m)]
    return (dict(groups=[2, 1, 1], subgroupSize=32, push=struct.pack("<8I", 0, rows, m, 0, 0, 0, 0, 0).hex(),
                 buffers={"0": struct.pack(f"<{rows << m}Q", *data).hex(), "1": bytes(8).hex(), "2": bytes(8).hex()}),
            {"0": struct.pack(f"<{rows << m}Q", *want).hex()})


KERNELS = {
    "GKR byte tables over GF(2^192)": ("dsig_keccak_gkr_lut_192", lambda: gkr_byte_tables(6, 26)),
    "GKR byte tables over GF(2^320)": ("dsig_keccak_gkr_lut", lambda: gkr_byte_tables(10, 5)),
    "partial sums of a round": ("dsig_keccak_gkr_reduce", lambda: gkr_reduce(282, 5)),
    "Merkle nodes of 32 bytes": ("dsig_bin_merkle_node_keccak", lambda: merkle_node(2, 2, 7, 2, 4)),
    "Merkle nodes of 48 bytes": ("dsig_bin_merkle_node_keccak", lambda: merkle_node(1, 1, 1, 1, 6)),
    "Merkle leaves through shared memory": ("dsig_bin_merkle_leaf_keccak", lambda: merkle_leaf(2, 5, 3, 4)),
    "Merkle leaves of two blocks, by column": ("dsig_bin_merkle_leaf_keccak", lambda: merkle_leaf(2, 20, 3, 4, by_column=True)),
    "subset sums": ("dsig_binpcs_mobius_192", lambda: mobius(2, 8)),
    "encode 32:32, 70-byte shreds": ("emb_reedsol_turbine", lambda: reedsol(32, 32, 70)),
    "recover 10:6 with 5 erasures": ("emb_reedsol_turbine", lambda: reedsol(10, 6, 41, erased={0, 3, 7, 11, 15})),
    "recover 6:5 and flag a corrupt shred": ("emb_reedsol_turbine", lambda: reedsol(6, 5, 32, erased={2, 9}, corrupt=8)),
    "LtHash of two account changes": ("emb_blake3_lthash", lambda: lthash(ACCOUNTS)),
    "sum across subgroups": ("all_reduce", lambda: all_reduce([3, 1 << 31, 4, 1, 5, (1 << 31) + 9, 2, 6])),
    "sum of two Wave32 reductions": ("subgroup_reduce", lambda: subgroup_reduce(struct.unpack("<64I", noise(256, 78)))),
    "LtHash across four waves": ("lthash_reduce", lthash_waves),
    "fee accumulator that reaches its cap": ("fission_scan", lambda: fission_scan(
        1000, 1 << 20, [f & 0x3FFF for f in struct.unpack("<128I", noise(512, 79))])),
    "butterflies over GF(2^64)": ("gf2_64_butterfly", lambda: gf64_butterfly(
        struct.unpack("<32Q", noise(256, 80)), struct.unpack("<64Q", noise(512, 81)))),
    "BLAKE3 compressions": ("blake3_compress", lambda: blake3_blocks(struct.unpack("<896I", noise(3584, 82)))),
    "mixed widths in one buffer": ("mixed_widths", lambda: mixed_widths(
        7, 10, [0x1_0000_0005, 5, 0x2_0000_0005, 0xFFFF_FFFF_0000_0001], [1, 2, 3, 4])),
    "LtHash partial sums": ("emb_blake3_lthash", lambda: lthash_reduce(3)),
}
