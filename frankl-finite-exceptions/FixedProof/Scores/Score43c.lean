module

public import FixedProof.Scores.DriftF
public import FixedProof.Scores.Score43b

@[expose] public section

/-! Lemma 43 (b) for a `Cut`: `P E ψ(T/P) = M(φ) + O(P⁻¹ E (T - Z₀)² + A S²/m)`. -/
open Finset
open scoped Pointwise

namespace Last.Sc
variable {n m d K r t u : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the constant of Lemma 43 (b) -/
noncomputable def C43 (r : ℕ) (C₀ C₁ : ℝ) : ℝ := 40 * r * (2 * C₀ + 16) * (2 * (1 + 6 * r) * (1 + C₁) + 144 * r * C₁) + 4320 * r * C₁

/-- **Lemma 43 (b)**: `|P E ψ(T/P) - M(φ)| ≤ (1 + 6 r) P⁻¹ E (T - Z₀)² + C A S²/m`, `M(φ) = Σ_j E (f_j - s_j) φ(Y_j)`, `P = √m`, `λ` as in Lemma 44. -/
theorem lemma43b (c : Cut r n t u d m K h η F) {A L : ℕ} (hL : L ≤ A) (hA : (A : ℝ) ≤ m / (64 * r)) {T : Equiv.Perm (Fin n) → ℤ}
    (hT : ∀ σ ∈ sides n m, -(A : ℤ) ≤ T σ ∧ T σ ≤ L) {f : ℤ → Finset (Fin n) → ℝ} (f0 : ∀ j X, 0 ≤ f j X) (f1 : ∀ j X, f j X ≤ 1)
    (hf : ∀ σ ∈ sides n m, ∀ j ∈ Ioc (-(A : ℤ)) (L : ℤ), (if j ≤ T σ then (1 : ℝ) else 0) = f j (chain m d σ (rank K j)))
    {S C₀ C₁ : ℝ} (hS : 1 ≤ S) (hSP : S ≤ √(m : ℝ)) (hC : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h2 : avg n m (fun σ => |(T σ : ℝ)| ^ 2) ≤ C₀ * S ^ 2) (h5 : avg n m (fun σ => |(T σ : ℝ)| ^ 5) ≤ C₀ * S ^ 5)
    {e : Fin n → ℝ} (he : Centred m e) (hn : normSq e ≤ C₁ * S ^ 2) {a : ℝ} (ha : 1 ≤ a) (hb : ∀ x, |e x| ≤ a) :
    |avg n m (fun σ => √(m : ℝ) * psi (lam r n m) (T σ / √(m : ℝ))) - ∑ j ∈ Ioc (-(A : ℤ)) (L : ℤ), avg n m (fun σ =>
        (f j (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * phi (lam r n m) (lin e (chain m d σ (rank K j)) / √(m : ℝ)))| ≤
      (1 + 6 * r) / √(m : ℝ) * avg n m (fun σ => ((T σ : ℝ) - lin e (chain m d σ K)) ^ 2) + C43 r C₀ C₁ * (a * S ^ 2 / m) := by
  have m0 := c.m0'
  have r3 := c.r3
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr m0
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have l0 := c.lam_pos
  have l1 := c.lam_le
  have N0 := normSq_nonneg e
  have a1 := lemma43b_third c.mn l0.le P0 (by linarith) he hb (start n m d K) fun σ => (T σ : ℝ)
  have a2 := lemma43b_first c hL hA hT f0 f1 hf hS hC h2 h5 he (G := fun z => phi (lam r n m) (z / √(m : ℝ)))
    (G' := fun z => -(lam r n m * (z / √(m : ℝ))) * phi (lam r n m) (z / √(m : ℝ)) / √(m : ℝ)) (G₁ := (1 + lam r n m) / √(m : ℝ))
    (G₂ := 3 * lam r n m / √(m : ℝ) ^ 2) (by positivity) (by positivity)
    (fun x => by rw [abs_div, abs_of_pos P0]; gcongr; exact phi_d1_le l0.le _)
    (fun x y => taylor_quad (phi_scaled P0) (phi_scaled2 P0) (phi_scaled2_le l0.le) x y)
  have s1 : √(normSq e) / √(m : ℝ) ≤ 1 + C₁ := by
    rw [div_le_iff₀ P0, Real.sqrt_le_left (by positivity)]
    calc _ ≤ C₁ * S ^ 2 := hn
      _ ≤ (1 + C₁) ^ 2 * √(m : ℝ) ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  have s2 : normSq e / m ≤ C₁ := by
    rw [div_le_iff₀ m0]
    calc _ ≤ C₁ * S ^ 2 := hn
      _ ≤ C₁ * √(m : ℝ) ^ 2 := by gcongr
      _ = _ := by rw [P2]
  have b2 : 40 * r * (2 * C₀ + 16) * (S ^ 2 / m) * (2 * ((1 + lam r n m) / √(m : ℝ)) * √(normSq e) + 8 * (3 * lam r n m / √(m : ℝ) ^ 2) * normSq e) ≤
      40 * r * (2 * C₀ + 16) * (2 * (1 + 6 * r) * (1 + C₁) + 144 * r * C₁) * (a * S ^ 2 / m) := by
    have e1 : 2 * ((1 + lam r n m) / √(m : ℝ)) * √(normSq e) + 8 * (3 * lam r n m / √(m : ℝ) ^ 2) * normSq e =
        2 * (1 + lam r n m) * (√(normSq e) / √(m : ℝ)) + 24 * lam r n m * (normSq e / m) := by rw [P2]; ring
    have e2 : 2 * (1 + lam r n m) * (√(normSq e) / √(m : ℝ)) + 24 * lam r n m * (normSq e / m) ≤ 2 * (1 + 6 * r) * (1 + C₁) + 144 * r * C₁ := by
      calc _ ≤ 2 * (1 + 6 * r) * (1 + C₁) + 24 * (6 * r) * C₁ := by gcongr
        _ = _ := by ring
    have e3 : S ^ 2 / m ≤ a * S ^ 2 / m := by gcongr; exact le_mul_of_one_le_left (by positivity) ha
    rw [e1]
    calc _ ≤ 40 * r * (2 * C₀ + 16) * (a * S ^ 2 / m) * (2 * (1 + 6 * r) * (1 + C₁) + 144 * r * C₁) := by gcongr
      _ = _ := by ring
  have b1 : 720 * lam r n m * a * normSq e / √(m : ℝ) ^ 2 ≤ 4320 * r * C₁ * (a * S ^ 2 / m) := by
    rw [P2]
    calc _ ≤ 720 * (6 * r) * a * (C₁ * S ^ 2) / m := by gcongr
      _ = _ := by ring
  have b3 : (1 + lam r n m) / √(m : ℝ) * avg n m (fun σ => ((T σ : ℝ) - lin e (σ • start n m d K)) ^ 2) ≤
      (1 + 6 * r) / √(m : ℝ) * avg n m (fun σ => ((T σ : ℝ) - lin e (σ • start n m d K)) ^ 2) := by
    refine mul_le_mul_of_nonneg_right (by gcongr) (avg_nonneg fun _ _ => sq_nonneg _)
  rw [abs_sub_comm] at a2
  have a3 := (abs_add_le _ _).trans (add_le_add a1 (a2.trans b2))
  simp only [chain_eq] at a3 ⊢
  rw [sub_add_sub_cancel] at a3
  unfold C43
  refine a3.trans ?_
  rw [add_mul]; linarith

end Last.Sc
