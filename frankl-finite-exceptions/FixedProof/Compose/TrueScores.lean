module

public import FixedProof.Greedy.Lemma33

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {n m d K L r t u : ℕ}

/-- Apply the row likelihood ratio to the residual after subtracting the linear score. -/
theorem tilted_true_test (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L)
    {φ c : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) (p : ℝ → ℝ) {M : ℝ}
    (hM : avg n m (fun σ =>
      ((f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m) -
        p 0 * lin c (chain m d σ K)) ^ 2) ≤ M) :
    |dmean n m t u (tilt n m t u φ) (fun σ =>
        (f.rowCut D σ : ℝ) * p (lin c (σ • rowPos n m d D K) / √m)) -
      avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m)) -
      p 0 * (dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d D K)) -
        avg n m (fun σ => lin c (chain m d σ K)))| ≤
      √(5 * (10 * r * κ / ε₀) ^ 2 * normSq φ) * √M := by
  obtain ⟨Tf, hcut, hrow⟩ := f.cut_fun
  have hL := s.hL
  have hB : 1 ≤ (r - 1) * L := hL.trans s.LB
  let zero : Clip r L := ⟨0, by rw [mem_Ioc]; omega⟩
  have rk : rank K 0 = K := by unfold rank; simp
  have ch (σ : Equiv.Perm (Fin n)) :
      chainSets n m d K L r σ zero = chain m d σ K := by
    change chain m d σ (rank K 0) = _
    rw [rk]
  have ro (σ : Equiv.Perm (Fin n)) :
      rowSets n m d K L r D σ zero = σ • rowPos n m d D K := by
    change σ • rowPos n m d D (rank K 0) = _
    rw [rk]
  obtain ⟨ρ, _, _, hρ, law⟩ := row_ratio s g hD
  let X := chainSets n m d K L r
  let Ψ := fun V : Clip r L → Finset (Fin n) => Tf V * p (lin c (V zero) / √m)
  let Z := fun V : Clip r L → Finset (Fin n) => lin c (V zero)
  have eΨ := law Ψ
  have eZ := law Z
  change dmean n m t u (tilt n m t u φ) (fun σ =>
      Tf (rowSets n m d K L r D σ) * p (lin c (rowSets n m d K L r D σ zero) / √m)) = _ at eΨ
  simp only [ro, ← hrow] at eΨ
  change dmean n m t u (tilt n m t u φ) (fun σ =>
      lin c (rowSets n m d K L r D σ zero)) = _ at eZ
  simp only [ro] at eZ
  rw [eΨ, eZ]
  have e : avg n m (fun σ => ρ (X σ) * Ψ (X σ)) -
      avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m)) -
      p 0 * (avg n m (fun σ => ρ (X σ) * Z (X σ)) -
        avg n m (fun σ => lin c (chain m d σ K))) =
      avg n m (fun σ => (ρ (X σ) - 1) *
        ((f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m) -
          p 0 * lin c (chain m d σ K))) := by
    simp only [← avg_sub, ← avg_mul]
    exact avg_congr fun σ _ => by
      simp only [Ψ, Z, X, ch, ← hcut]
      ring
  rw [e]
  refine (avg_cs _ _).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt hρ) (Real.sqrt_le_sqrt hM)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Last
