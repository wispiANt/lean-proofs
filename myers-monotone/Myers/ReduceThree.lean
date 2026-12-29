module

public import Myers.Three
public import Myers.Middle
public import Myers.Boundary
public import Myers.Triangle
public import Myers.Certify
public import Myers.SamplingEdges

@[expose] public section

namespace Myers.Three
open Sampling

def Verified (c : Row) : Prop :=
  ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), Allowed c (colour π) →
    0 ≤ ∑ v, scalarAt c (colour π) v

theorem from_certificates
    (r1 : Verified Row1.row)
    (r2 : Verified Row2.row)
    (r3 : Verified Row3.row)
    (r4 : Verified Row4.row)
    (r5 : Verified Row5.row)
    (r6 : Verified Row6.row)
    (r7 : Verified Row7.row)
    (r8 : Verified Row8.row) :
    Lower 3 := by
  apply lower
  · intro n π hn hf; exact triangles π hn hf (boundary π hn hf (middle_bound π (n/3)))
  · intro n π hn
    apply certify ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ π hn
    · intro m σ hm hl hu; exact r1 σ (Row1.allowed σ hm hl hu)
    · intro m σ hm hl hu; exact r2 σ (Row2.allowed σ hm hl hu)
    · intro m σ hm hl hu; exact r3 σ (Row3.allowed σ hm hl hu)
    · intro m σ hm hl hu; exact r4 σ (Row4.allowed σ hm hl hu)
    · intro m σ hm hl hu; exact r5 σ (Row5.allowed σ hm hl hu)
    · intro m σ hm hl hu; exact r6 σ (Row6.allowed σ hm hl hu)
    · intro m σ hm hl hu; exact r7 σ (Row7.allowed σ hm hl hu)
    · intro m σ hm hl hu; exact r8 σ (Row8.allowed σ hm hl hu)

end Myers.Three
