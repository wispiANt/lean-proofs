module

public import FixedProof.Last.Proj

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- A bound for pairings against centred vectors is enough for the
projection comparison in Lemma 61. The two slice variance factors may
differ, as at finite cut widths. -/
theorem projection_from_pairings {n m : ℕ} (hm : 1 < m) (hn : 1 < n - m)
    (A : Finset (Fin n)) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (vi : ρ ≤ vfac m (A ∩ inside n m).card)
    (vo : ρ ≤ vfac (n - m) (A \ inside n m).card)
    (T : Equiv.Perm (Fin n) → ℝ) {c : Fin n → ℝ} (hc : Centred m c)
    (estimate : ∀ v : Fin n → ℝ, Centred m v →
      |avg n m (fun σ => (T σ - lin c (σ • A)) * lin v (σ • A))| ≤ ε * √(normSq v)) :
    ρ * √(normSq (fun x => proj m T A x - c x)) ≤ ε := by
  let p := proj m T A
  let v := fun x => p x - c x
  have hpc : Centred m p := proj_centred (by omega) (by omega)
  have ld (X : Finset (Fin n)) : lin v X = lin p X - lin c X := by
    simp only [v, lin, sum_sub_distrib]
  have hv : Centred m v := ⟨by rw [ld, hpc.1, hc.1, sub_self],
    by rw [ld, hpc.2, hc.2, sub_self]⟩
  have pair : avg n m (fun σ => (T σ - lin c (σ • A)) * lin v (σ • A)) =
      avg n m (fun σ => lin v (σ • A) * lin v (σ • A)) := by
    calc
      _ = avg n m (fun σ => T σ * lin v (σ • A)) -
          avg n m (fun σ => lin c (σ • A) * lin v (σ • A)) := by
        simp only [sub_mul, avg_sub]
      _ = _ := by
        rw [proj_inner hm hn (hρ.trans_le vi).ne' (hρ.trans_le vo).ne' hv, ← avg_sub]
        apply avg_congr
        intro σ _
        rw [← sub_mul, ld]
  have levar : ρ * normSq v ≤ avg n m (fun σ => lin v (σ • A) * lin v (σ • A)) := by
    rw [cov_all hm hn A v hv]
    unfold normSq
    rw [split_sides (m := m), mul_add]
    simp only [sq]
    exact add_le_add
      (mul_le_mul_of_nonneg_right vi (sum_nonneg fun _ _ => mul_self_nonneg _))
      (mul_le_mul_of_nonneg_right vo (sum_nonneg fun _ _ => mul_self_nonneg _))
  have main := levar.trans ((le_abs_self _).trans ((by rw [← pair]; exact estimate v hv) :
    |avg n m (fun σ => lin v (σ • A) * lin v (σ • A))| ≤ ε * √(normSq v)))
  have norm0 : 0 ≤ normSq v := sum_nonneg fun _ _ => sq_nonneg _
  change ρ * √(normSq v) ≤ ε
  obtain hnz | hz := norm0.eq_or_lt
  · rw [← hnz, Real.sqrt_zero, mul_zero]
    exact hε
  · exact le_of_mul_le_mul_right
      (by rw [mul_assoc, ← sq, Real.sq_sqrt norm0]; exact main) (Real.sqrt_pos.mpr hz)

end Last
