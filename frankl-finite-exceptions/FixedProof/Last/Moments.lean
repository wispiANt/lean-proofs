module

public import FixedProof.Last.Cutoff

@[expose] public section

/-! (8.3): `E|T|^k ≤ C_k S^k` and `E T² ≥ c S²`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

namespace Cut

/-- `E|T|^k` from a bound for the tails -/
theorem moment_le (c : Cut r n t u d m K h η F) {S C : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C) (k L : ℕ)
    (hf : ∀ y < (r - 1) * L, (acc m d F (K + (y + 1)) + (1 - acc m d F (K - y))) * (1 + y / S) ^ (k + 2) ≤ C) :
    avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ (k + 1)) ≤ 2 * (k + 1) * C * S ^ (k + 1) := by
  have hr := c.hr
  have h1 : ∀ σ, |(cutoff r m d K L F σ : ℝ)| ^ (k + 1) = ∑ y ∈ range ((r - 1) * L),
      (((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1)) * (if y < (cutoff r m d K L F σ).natAbs then 1 else 0) := fun σ => by
    rw [← pow_layers (by omega), Nat.cast_natAbs, Int.cast_abs]
    have g1 := cutoff_ge (r := r) (m := m) (d := d) (K := K) (F := F) L σ
    have g2 := cutoff_le (r := r) (m := m) (d := d) (K := K) (F := F) L σ
    have g3 : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by omega)
    zify at g3 ⊢
    rw [abs_le]; constructor <;> omega
  rw [avg_congr fun σ _ => h1 σ, avg_sum]
  refine le_trans (sum_le_sum fun y _ => ?_) (sum_tail hS hC k ((r - 1) * L) _ hf)
  rw [avg_mul]
  refine mul_le_mul_of_nonneg_left (cutoff_tail c.sized c.shifted c.hdm c.hd0 L y) ?_
  have : (y : ℝ) ^ (k + 1) ≤ ((y : ℝ) + 1) ^ (k + 1) := by gcongr; linarith
  linarith

/-- lower bound for `E T²` -/
theorem second_ge (c : Cut r n t u d m K h η F) {δ₀ δ : ℝ} (hδ : 0 ≤ δ₀) (hδ' : 0 ≤ δ) {S L : ℕ} (hS : 1 ≤ S) (hSL : S ≤ L)
    (h1 : ∀ s, 1 ≤ s → s < S → δ₀ < acc m d F (K + ((r - 1) * s + 1))) (h2 : δ ≤ 1 - acc m d F K) :
    min δ₀ δ / 4 * (S : ℝ) ^ 2 ≤ avg n m fun σ => (cutoff r m d K L F σ : ℝ) ^ 2 := by
  have hr := c.hr
  have hL : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by omega)
  have hL' : (L : ℤ) ≤ ((r - 1 : ℕ) * L : ℤ) := by exact_mod_cast hL
  have mn : 0 ≤ min δ₀ δ := le_min hδ hδ'
  rcases hS.eq_or_lt with rfl | hS2
  · have h3 : δ ≤ avg n m fun σ => (cutoff r m d K L F σ : ℝ) ^ 2 := by
      calc δ ≤ 1 - acc m d F K := h2
        _ = avg n m fun σ => 1 - ind F (chain m d σ K) := by rw [avg_sub, avg_const, acc_avg]
        _ ≤ _ := avg_mono fun σ hσ => by
          unfold ind; split
          · rw [sub_self]; positivity
          · next h =>
            have h3 := (le_cutoff (r := r) (K := K) (L := L) c.sized c.shifted c.hdm c.hd0 hσ (j := 0) (by omega) (by omega)).not.mpr
              (by rw [show rank K 0 = K by unfold rank; omega]; exact h)
            have h4 : (cutoff r m d K L F σ : ℝ) ≤ -1 := by exact_mod_cast (by omega : cutoff r m d K L F σ ≤ -1)
            nlinarith
    have := min_le_right δ₀ δ
    push_cast; linarith
  · obtain ⟨j, hj⟩ : ∃ j, j = min L ((r - 1) * (S - 1) + 1) := ⟨_, rfl⟩
    have j1 : S ≤ j := by
      have : S - 1 ≤ (r - 1) * (S - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h3 : δ₀ ≤ acc m d F (K + j) := (h1 (S - 1) (by omega) (by omega)).le.trans (c.acc_anti (by omega))
    have h4 : δ₀ * (S : ℝ) ^ 2 ≤ avg n m fun σ => (cutoff r m d K L F σ : ℝ) ^ 2 := by
      calc _ ≤ acc m d F (K + j) * (S : ℝ) ^ 2 := by gcongr
        _ = avg n m fun σ => (S : ℝ) ^ 2 * ind F (chain m d σ (K + j)) := by rw [avg_mul, acc_avg, mul_comm]
        _ ≤ _ := avg_mono fun σ hσ => by
          unfold ind; split
          · next h =>
            have h3 := (le_cutoff (r := r) (K := K) (L := L) c.sized c.shifted c.hdm c.hd0 hσ (j := (j : ℤ)) (by omega) (by omega)).mpr
              (by rw [rank_nat]; exact h)
            have h4 : (S : ℝ) ≤ cutoff r m d K L F σ := by exact_mod_cast (by omega : (S : ℤ) ≤ cutoff r m d K L F σ)
            rw [mul_one]; gcongr
          · rw [mul_zero]; positivity
    have := min_le_left δ₀ δ
    have h5 : min δ₀ δ * (S : ℝ) ^ 2 ≤ δ₀ * (S : ℝ) ^ 2 := by gcongr
    have : 0 ≤ min δ₀ δ * (S : ℝ) ^ 2 := by positivity
    linarith

/-- (8.3): moments of the clipped cutoff, for `b L ≤ A / H` with any constant `A`. -/
theorem moments (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ A : ℝ, 1 ≤ A → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∃ c₀ η₀ : ℝ, 0 < c₀ ∧ 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ → ∀ L : ℕ, transition r m d K F δ₀ ≤ L → (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ A →
        avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ (k + 1)) ≤ C * (transition r m d K F δ₀ : ℝ) ^ (k + 1) ∧
        (F ≠ block n d m K → c₀ * (transition r m d K F δ₀ : ℝ) ^ 2 ≤ avg n m fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) := by
  obtain ⟨δ₁, h1, H⟩ := tails_poly hr
  obtain ⟨δ, η₂, d0, h2, D⟩ := charge_d hr
  refine ⟨δ₁, h1, fun A hA k => ?_⟩
  obtain ⟨C, C0, G⟩ := H A hA (k + 2)
  refine ⟨2 * (k + 1) * C, by positivity, fun δ₀ δ0 hδ => ?_⟩
  obtain ⟨η₀, h0, T⟩ := G δ₀ 1 δ0 hδ one_pos le_rfl
  refine ⟨min δ₀ δ / 4, min η₀ η₂, by positivity, by positivity, fun {n t u d m K h η F} c hle L hSL hLH => ?_⟩
  obtain ⟨a1, t1, t2, t3, t4, base⟩ := T c (hle.trans (min_le_left _ _))
  have H0 := c.HH0
  refine ⟨c.moment_le (by exact_mod_cast t1) C0.le k L fun y hy => (base y (le_trans (by gcongr) hLH)).1, fun hne => ?_⟩
  exact c.second_ge δ0.le d0.le t1 hSL t4 (D c (hle.trans (min_le_right _ _)) hne)

end Cut
end Last
