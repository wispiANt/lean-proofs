module

@[expose] public section

namespace UI4.Small.Cert.Fast

/-- Decoding small hexadecimal limbs avoids expensive conversion of one
very long numeral. This affects only the format of the claimed output. -/
def gatherLimbs : List Nat → Nat
  | [] => 0
  | x :: xs => x + (gatherLimbs xs <<< 4032)

end UI4.Small.Cert.Fast
