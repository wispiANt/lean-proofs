module

public import FixedProof.NormalizedOffset
public import FixedProof.CutLongWindow

@[expose] public section

open Finset
open scoped Pointwise

namespace Last

/-- The direction decomposition applies on every layer of the long
clip, with the same affine constant on the entire chain. -/
theorem long_clip_offset {r n m t u d K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L)
    {a : Fin n → ℝ} (total : ∑ i, a i = 0)
    (pos : 0 < lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ))
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m)
    (j : ℤ) (hj : j ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ)) :
    let Δ := lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)
    lin a (chain m d σ (rank K j)) / Δ =
      lin (normalizedScore m a) (chain m d σ (rank K j)) - (j : ℝ) + ((d : ℝ) * (m / n : ℝ) - K) := by
  let B := (r - 1) * L
  have hK : (r + 2) * (B + r) ≤ K := frame.hK
  have hE : (r + 2) * (B + r) + (u + t - 1) + K ≤ d := frame.he
  have hk := Nat.mul_le_mul_right (B + r) (show 1 ≤ r + 2 by omega)
  have rk : (rank K j : ℤ) = (K : ℤ) + j := by
    have lo : -(B : ℤ) < j := (mem_Ioc.mp hj).1
    unfold rank
    omega
  have Lb : L ≤ B := by
    have := cut.hr
    simpa [B] using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
  have upper := (mem_Ioc.mp hj).2
  have a : rank K j ≤ m := by
    have h := Nat.mul_le_mul_right K (show 2 ≤ r by have := cut.hr; omega)
    have := frame.hm
    omega
  have b : rank K j ≤ d := by omega
  have start := start_mem_slice (d := d) cut.mn a b (by have := cut.hdm; omega)
  obtain ⟨hc, hi⟩ := mem_slice.mp (smul_slice hσ start)
  change (σ • Last.start n m d (rank K j)).card = d at hc
  change (σ • Last.start n m d (rank K j) ∩ inside n m).card = rank K j at hi
  rw [← chain_eq] at hc hi
  have hi' : ((chain m d σ (rank K j) ∩ inside n m).card : ℤ) = K + j := by rw [hi, rk]
  exact normalized_offset cut.m0 (by have := cut.N0; omega) total hc hi' pos

end Last
