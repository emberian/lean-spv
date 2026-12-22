import LeanSpv

def main (args : List String) : IO UInt32 := do
  IO.println s!"leanspv-inspect bootstrap ready (args={args})"
  return 0
