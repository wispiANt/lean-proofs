module

public import FixedProof.Greedy.Lemma33

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {n m d K L r t u : ℕ}

noncomputable def tiltVariance (r : ℕ) (κ ε₀ : ℝ) {n : ℕ} (φ : Fin n → ℝ) : ℝ :=
  ((5 : ℕ) : ℝ) * (((10 : ℕ) : ℝ) * r * κ / ε₀) ^ 2 * normSq φ

/-- A row moment under the tilt is controlled by the corresponding doubled moment
on the uniform chain. -/
theorem tilted_moment (s : Frame r n t u d m K L)
    {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) (v : (Clip r L → Finset (Fin n)) → ℝ)
    {E : ℝ} (hE : avg n m (fun σ => v (chainSets n m d K L r σ) ^ 2) ≤ E) :
    dmean n m t u (tilt n m t u φ) (fun σ => v (rowSets n m d K L r D σ)) ≤
      √(1 + tiltVariance r κ ε₀ φ) * √E := by
  obtain ⟨ρ, _, hr₁, hr₂, h⟩ := row_ratio s g hD
  let X := chainSets n m d K L r
  have sq : avg n m (fun σ => ρ (X σ) ^ 2) =
      avg n m (fun σ => (ρ (X σ) - 1) ^ 2) + 1 := by
    have eq : avg n m (fun σ => ρ (X σ) ^ 2) =
        avg n m (fun σ => (ρ (X σ) - 1) ^ 2) + 2 * avg n m (fun σ => ρ (X σ)) -
          avg n m (fun _ => 1) := by
      rw [← avg_mul, ← avg_add, ← avg_sub]
      exact avg_congr fun σ _ => by ring
    rw [eq, hr₁, avg_const]
    ring
  rw [h v]
  apply (le_abs_self _).trans
  refine (avg_cs _ _).trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt hE)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq, tiltVariance]
  linarith

theorem tilted_cut_second (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {φ : Fin n → ℝ} {ε₀ κ β : ℝ}
    (g : Mildly r n t u m φ ε₀ κ β) {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {U : ℝ} (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U) :
    dmean n m t u (tilt n m t u φ) (fun σ => (f.rowCut D σ : ℝ) ^ 2) ≤
      √(1 + tiltVariance r κ ε₀ φ) * √U := by
  obtain ⟨Tf, ht, ht'⟩ := f.cut_fun
  have h := tilted_moment s g hD (fun V => Tf V ^ 2) (E := U)
  simp only [← ht', ← ht, ← pow_mul] at h
  exact h hU

theorem tilted_score_four (s : Frame r n t u d m K L)
    {φ c : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) {V : ℝ}
    (hV : avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 8) ≤ V) :
    dmean n m t u (tilt n m t u φ) (fun σ => (lin c (σ • rowPos n m d D K) / √m) ^ 4) ≤
      √(1 + tiltVariance r κ ε₀ φ) * √V := by
  have hL := s.hL
  have hB : 1 ≤ (r - 1) * L := hL.trans s.LB
  let zero : Clip r L := ⟨0, by rw [mem_Ioc]; omega⟩
  have rk : rank K 0 = K := by unfold rank; simp
  have ch (σ : Equiv.Perm (Fin n)) : chainSets n m d K L r σ zero = chain m d σ K := by
    change chain m d σ (rank K 0) = _
    rw [rk]
  have ro (σ : Equiv.Perm (Fin n)) : rowSets n m d K L r D σ zero = σ • rowPos n m d D K := by
    change σ • rowPos n m d D (rank K 0) = _
    rw [rk]
  have h := tilted_moment s g hD (fun X => (lin c (X zero) / √m) ^ 4) (E := V)
  simp only [ch, ro, ← pow_mul] at h
  exact h hV

end Last
