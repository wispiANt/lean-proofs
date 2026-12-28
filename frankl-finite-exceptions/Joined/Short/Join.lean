module

public import Joined.CutoffCoefficients
public import Joined.RoundingTheorems
public import Joined.Short.CurvatureMean
public import Joined.Short.FirstCase
public import Joined.Short.Projection
public import Joined.Short.Summary
public import Joined.SplitProjectionBounds

@[expose] public section

/-! Summary 27.2 from the estimates of §27, by 24.1, 24.3 and 24.5. -/

open Finset Filter Window WindowRanks LastTools
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

theorem cutoffSequence_valid (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hM : ∀ i, 1 ≤ M i) (hLM : ∀ᶠ i in atTop, L i ≤ M i)
    (hMP : LittleO (fun i => (M i : ℝ)) fun i => (Split.pure (s.params i) (K i)).P)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    (cutoffSequence s K M L μ c).Valid c₁ := by
  refine ⟨hs, hP, hA, hMP, ?_⟩
  filter_upwards [hP, hLM, slab_scales hs hc₁ hP hA (S := fun i => (M i : ℝ))
    (Eventually.of_forall fun i => by exact_mod_cast hM i) hMH (τ := 1) (B := 1) (G := 1)
    one_pos one_pos le_rfl] with i hPi hLM hsc
  let b := Split.pure (s.params i) (K i)
  obtain ⟨_, _, hK, hg, hKm, hgN, _⟩ := hsc
  change 1 * (M i : ℝ)^2 ≤ b.K at hK
  change 1 * (M i : ℝ)^2 ≤ b.g at hg
  change 2 * (b.K : ℝ) ≤ b.m at hKm
  change 4 * (b.g : ℝ) ≤ b.N at hgN
  have h₁ : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
  have h₂ : (M i : ℝ) ≤ (M i : ℝ)^2 := by nlinarith
  refine familyTests_valid hPi.2.le hPi.1 (hs.1 i).2.2.2.2.1 hLM ?_ ?_ ?_ ?_
  · exact_mod_cast (show (M i : ℝ) ≤ b.K by linarith)
  · exact_mod_cast (show (b.K : ℝ) + M i ≤ b.m by linarith)
  · exact_mod_cast (show (M i : ℝ) ≤ b.g by linarith)
  · exact_mod_cast (show (b.g : ℝ) + M i ≤ b.N by linarith)

section finite
variable {a : Parameters} {b : Split a} {D : Family a.n} {M L : ℕ} {μ : ℝ} {c : Fin a.n → ℝ}

/-- For one private value the mean cutoff of 24.1 is the cutoff. -/
theorem meanCutoff_family (hf : (familyTests b D M L).Valid) (o : ChainOrders b) :
    meanCutoff M (fun j X => if (familyTests b D M L).test (0 : Fin 1) j X then (1 : ℝ) else 0)
      (chainOfOrders o) = familyCutoff b D M L o := by
  have h := private_cutoff_centered_rank_sum (familyTests b D M L) hf o (0 : Fin 1)
  have h₀ := cutoff_as_survival_sum (-(M : ℤ)) (M : ℤ) 0 (by omega) (by omega)
  have h' : ((familyTests b D M L).cutoff o (0 : Fin 1) : ℝ) = familyCutoff b D M L o :=
    congrArg _ (familyTests_cutoff o _)
  rw [h', sum_sub_distrib] at h
  unfold meanCutoff
  have e : ∑ i ∈ range (M + M), (if (familyTests b D M L).test (0 : Fin 1) ((i : ℤ) + 1 - M)
      ((chainOfOrders o).row ((i : ℤ) + 1 - M)) then (1 : ℝ) else 0) =
      ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ), if (familyTests b D M L).test (0 : Fin 1) j
        ((chainOfOrders o).row j) then (1 : ℝ) else 0 := by
    refine sum_nbij (fun i : ℕ => (i : ℤ) + 1 - M) (fun i hi => ?_) (fun i _ j _ h => ?_)
      (fun j hj => ?_) fun _ _ => rfl
    · have := mem_range.mp hi; rw [mem_Ioc]; omega
    · dsimp only at h; omega
    · have := mem_Ioc.mp hj
      refine ⟨(j + M - 1).toNat, ?_, ?_⟩
      · rw [mem_coe, mem_range]; omega
      · dsimp only; omega
  rw [e, h]
  push_cast at h₀
  linarith

/-- 24.1 for the cutoff of the family. -/
theorem projected_coefficients (hf : (familyTests b D M L).Valid)
    (hp : (familyTests b D M L).Projected μ c)
    (h₁ : 0 < b.K) (h₂ : b.K < b.m) (h₃ : 0 < b.g) (h₄ : b.g < b.N) :
    (∀ x y, x ≤ y → (x.val < b.m ↔ y.val < b.m) → c x ≤ c y) ∧
      ∀ x, signedCoeff b.m c x ≤ 1 := by
  have hproj : CutoffProjection b M (fun j X =>
      if (familyTests b D M L).test (0 : Fin 1) j X then (1 : ℝ) else 0) μ c := by
    refine ⟨hp.1, ?_, fun d hd => ?_⟩
    · have h := hp.2.1
      rw [familyTests_average_cutoff (D := D) (M := M) (L := L)
        fun o t => (t : ℝ) - μ - score c ((chainOfOrders o).row 0)] at h
      simp only [meanCutoff_family hf]
      exact h
    · have h := hp.2.2 d hd
      rw [familyTests_average_cutoff (D := D) (M := M) (L := L)
        fun o t => ((t : ℝ) - μ - score c ((chainOfOrders o).row 0)) *
          score d ((chainOfOrders o).row 0)] at h
      simp only [meanCutoff_family hf]
      exact h
  obtain ⟨g₁, g₂, g₃, _⟩ := cutoff_coefficients a b M L _ (hf.2.2 (0 : Fin 1)) h₁ h₂ h₃ h₄ μ c hproj
  refine ⟨g₁, fun x => ?_⟩
  unfold signedCoeff
  split_ifs with h
  · exact g₂ x h
  · linarith [g₃ x (not_lt.mp h)]

/-- The bit formula: `∑ c² ≤ 4 r E T²`. -/
theorem projected_square (hf : (familyTests b D M L).Valid)
    (hp : (familyTests b D M L).Projected μ c) (hm : b.m ≤ a.n) {r : ℝ} (hr : 0 < r)
    (h₁ : 2 ≤ b.K) (h₂ : 2 ≤ b.g) (h₃ : b.K ≤ b.m) (h₄ : b.g ≤ b.N)
    (h₅ : 1 / (4 * r) ≤ (b.K : ℝ) * (b.m - b.K) / (b.m * (b.m - 1)))
    (h₆ : 1 / (4 * r) ≤ (b.g : ℝ) * (b.N - b.g) / (b.N * (b.N - 1))) :
    ∑ x, (c x)^2 ≤ 4 * r *
      expectation (univ : Finset (ChainOrders b)) (fun o => (familyCutoff b D M L o : ℝ)^2) := by
  obtain ⟨m₁, m₂⟩ := private_central_score_moments _ hf hm h₁ h₂ h₃ h₄ c hp.1
  have h := private_projected_score_square_le _ hf μ c hp m₁
  rw [m₂, familyTests_average_cutoff (D := D) (M := M) (L := L) fun _ t => (t : ℝ)^2] at h
  have ht {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
      ((k : ℝ) / n) * (1 - ((k : ℝ) - 1) / ((n : ℝ) - 1)) = k * (n - k) / (n * (n - 1)) := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp; ring
  beta_reduce at h
  rw [ht h₁ h₃, ht h₂ h₄] at h
  have p₁ : 0 ≤ ∑ x ∈ initialSegment a.n b.m, (c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have p₂ : 0 ≤ ∑ x ∈ (initialSegment a.n b.m)ᶜ, (c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have q₁ := mul_le_mul_of_nonneg_right h₅ p₁
  have q₂ := mul_le_mul_of_nonneg_right h₆ p₂
  have e := sum_add_sum_compl (initialSegment a.n b.m) fun x => (c x)^2
  have h' : 1 / (4 * r) * ∑ x, (c x)^2 ≤ expectation (univ : Finset (ChainOrders b))
      (fun o => (familyCutoff b D M L o : ℝ)^2) := by
    rw [← e, mul_add]; linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at h'
  exact h'

end finite

end WindowShort
