module

public import Joined.Bernstein
public import Joined.Short.Modified
public import Joined.Short.StripAsym

@[expose] public section

/-! Exponential moments (2.2) of the scores along a uniform chain. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

/-- Exponential moment of the score of a prefix of a uniform order. -/
theorem prefix_mgf {n k : ℕ} (hk : k ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0)
    {B s : ℝ} (hB : ∀ x, |c x| ≤ B) (hs : |s| * B ≤ 1) :
    (𝔼 e : Equiv.Perm (Fin n), Real.exp (s * score c (orderedPrefix e k))) ≤
      Real.exp (s^2 * ((k : ℝ) / n * ∑ x, (c x)^2)) := by
  rw [uniform_order_prefix hk (fun X => Real.exp (s * score c X))]
  have h := WindowSlices.score_bernstein_mgf (M := (univ : Finset (Fin n))) (k := k)
    (by simpa using hk) hc (fun x _ => hB x) hs
  simpa [LastTools.smean, slice, score] using h

/-- A block of consecutive positions has the law of a prefix. -/
theorem segment_law {n k l : ℕ} (h : k + l ≤ n) (c : Fin n → ℝ) (F : ℝ → ℝ) :
    (𝔼 e : Equiv.Perm (Fin n),
      F (score c (orderedPrefix e (k + l)) - score c (orderedPrefix e k))) =
    𝔼 e : Equiv.Perm (Fin n), F (score c (orderedPrefix e l)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    refine expect_congr rfl fun e _ => ?_
    have (X : Row 0) : score c X = 0 := by
      unfold score; exact sum_eq_zero fun x _ => x.elim0
    simp [this]
  haveI : NeZero n := ⟨hn.ne'⟩
  let π : Equiv.Perm (Fin n) := Equiv.addRight (Fin.ofNat n k)
  symm
  refine Fintype.expect_equiv (Equiv.mulRight π⁻¹) _ _ fun e => ?_
  congr 1
  have hsub : orderedPrefix (e * π⁻¹) k ⊆ orderedPrefix (e * π⁻¹) (k + l) := by
    intro x hx
    simp only [orderedPrefix, mem_filter, mem_univ, true_and] at hx ⊢
    omega
  have hdiff : orderedPrefix (e * π⁻¹) (k + l) \ orderedPrefix (e * π⁻¹) k = orderedPrefix e l := by
    ext x
    simp only [orderedPrefix, mem_sdiff, mem_filter, mem_univ, true_and]
    have he : (e * π⁻¹).symm x = e.symm x + Fin.ofNat n k := by
      change (e * π⁻¹)⁻¹ x = _
      rw [mul_inv_rev, inv_inv]
      rfl
    rw [he, Fin.val_add]
    have hv := (e.symm x).isLt
    rcases Nat.lt_or_ge k n with hkn | hkn
    · have hk' : (Fin.ofNat n k).val = k := Nat.mod_eq_of_lt hkn
      rw [hk']
      rcases Nat.lt_or_ge ((e.symm x).val + k) n with hh | hh
      · rw [Nat.mod_eq_of_lt hh]; omega
      · rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega)]; omega
    · have hk' : k = n := by omega
      have hl : l = 0 := by omega
      subst hl
      simp
  change score c (orderedPrefix e l) =
    score c (orderedPrefix (e * π⁻¹) (k + l)) - score c (orderedPrefix (e * π⁻¹) k)
  rw [← hdiff]
  unfold score
  rw [← sum_sdiff hsub, add_sub_cancel_right]

theorem segment_mgf {n k l : ℕ} (h : k + l ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0)
    {B s : ℝ} (hB : ∀ x, |c x| ≤ B) (hs : |s| * B ≤ 1) :
    (𝔼 e : Equiv.Perm (Fin n), Real.exp (s *
      (score c (orderedPrefix e (k + l)) - score c (orderedPrefix e k)))) ≤
      Real.exp (s^2 * (l * B^2)) := by
  rw [segment_law h c (fun x => Real.exp (s * x))]
  refine (prefix_mgf (by omega) hc hB hs).trans (Real.exp_le_exp.mpr ?_)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ x, (c x)^2 ≤ n * B^2 := by
    calc
      _ ≤ ∑ _x : Fin n, B^2 := sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
      _ = _ := by simp
  calc
    _ ≤ (l : ℝ) / n * (n * B^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

variable {a : Parameters} {b : Split a}

/-- Coefficients read on the two parts. -/
def insideCoeff (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (x : Fin b.m) : ℝ := c (insideLabel hm x)
def outsideCoeff (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (x : Fin b.N) : ℝ := c (outsideLabel hm x)

theorem sum_insideCoeff (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) :
    ∑ x, insideCoeff hm c x = ∑ x ∈ initialSegment a.n b.m, c x := by
  rw [← map_insideLabel_univ hm, sum_map]; rfl

theorem sum_outsideCoeff (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) :
    ∑ x, outsideCoeff hm c x = ∑ x ∈ univ \ initialSegment a.n b.m, c x := by
  rw [← compl_eq_univ_sdiff, ← map_outsideLabel_univ hm, sum_map]; rfl

/-- Expectations over the two independent orders factor. -/
theorem chain_expectation_mul (F : Equiv.Perm (Fin b.m) → ℝ) (G : Equiv.Perm (Fin b.N) → ℝ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => F o.1 * G o.2) =
      (𝔼 e, F e) * 𝔼 e, G e := by
  unfold expectation
  rw [← expect_eq_sum_div_card, ← univ_product_univ, expect_product, expect_mul_expect]

/-- Exponential moment of the central score. -/
theorem central_mgf (hm : b.m ≤ a.n) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N)
    {q : PrecisionScore a.n} {C : ℝ} (hq : ScoreFacts b q C) {ρ : ℝ} (hρ₁ : (b.K : ℝ) / b.m ≤ ρ)
    (hρ₂ : (b.g : ℝ) / b.N ≤ ρ) {s : ℝ} (hs : |s| * C ≤ 1) :
    expectation (univ : Finset (ChainOrders b)) (fun o => Real.exp (s * centralScore q o)) ≤
      Real.exp (s^2 * (ρ * ∑ x, (q.coeff x)^2)) := by
  have hI := hq.inside
  have hO := hq.outside
  rw [← sum_insideCoeff hm] at hI
  rw [← sum_outsideCoeff hm] at hO
  have h₁ := prefix_mgf hK hI (fun x => hq.step.1 _) hs
  have h₂ := prefix_mgf hg hO (fun x => hq.step.1 _) hs
  have he : (fun o : ChainOrders b => Real.exp (s * centralScore q o)) = fun o =>
      Real.exp (s * score (insideCoeff hm q.coeff) (orderedPrefix o.1 b.K)) *
      Real.exp (s * score (outsideCoeff hm q.coeff) (orderedPrefix o.2 b.g)) := by
    funext o
    rw [← Real.exp_add, ← mul_add]
    congr 2
    unfold centralScore
    rw [chain_score hm]
    simp [score, insideCoeff, outsideCoeff]
  rw [he, chain_expectation_mul
    (fun e => Real.exp (s * score (insideCoeff hm q.coeff) (orderedPrefix e b.K)))
    (fun e => Real.exp (s * score (outsideCoeff hm q.coeff) (orderedPrefix e b.g)))]
  refine (mul_le_mul h₁ h₂ (expect_nonneg fun _ _ => (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hs₁ : 0 ≤ ∑ x, (insideCoeff hm q.coeff x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs₂ : 0 ≤ ∑ x, (outsideCoeff hm q.coeff x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∑ x, (q.coeff x)^2 =
      ∑ x, (insideCoeff hm q.coeff x)^2 + ∑ x, (outsideCoeff hm q.coeff x)^2 := by
    have e₁ := sum_insideCoeff hm (fun x => (q.coeff x)^2)
    have e₂ := sum_outsideCoeff hm (fun x => (q.coeff x)^2)
    simp only [insideCoeff, outsideCoeff] at e₁ e₂ ⊢
    rw [e₁, e₂, add_comm, sum_sdiff (subset_univ _)]
  rw [hsum, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hρ₁ hs₁) (mul_le_mul_of_nonneg_right hρ₂ hs₂)

/-- Exponential moment of the change of the score between two ranks. -/
theorem change_mgf (hm : b.m ≤ a.n) {q : PrecisionScore a.n} {C : ℝ} (hq : ScoreFacts b q C)
    {i : ℤ} {l : ℕ} (hi : Feasible b i) (hl : Feasible b (i + l)) {s : ℝ} (hs : |s| * C ≤ 1) :
    expectation (univ : Finset (ChainOrders b)) (fun o => Real.exp (s *
      (score q.coeff ((chainOfOrders o).row (i + l)) - score q.coeff ((chainOfOrders o).row i)))) ≤
      Real.exp (s^2 * (2 * l * C^2)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hi
  obtain ⟨h₅, h₆, h₇, h₈⟩ := hl
  have hI := hq.inside
  have hO := hq.outside
  rw [← sum_insideCoeff hm] at hI
  rw [← sum_outsideCoeff hm] at hO
  let k := ((b.K : ℤ) + i).toNat
  let k' := ((b.g : ℤ) - (i + l)).toNat
  have e₁ : ((b.K : ℤ) + (i + l)).toNat = k + l := by omega
  have e₂ : ((b.g : ℤ) - i).toNat = k' + l := by omega
  have g₁ := segment_mgf (k := k) (l := l) (by omega) hI (fun x => hq.step.1 _) hs
  have g₂ := segment_mgf (k := k') (l := l) (by omega) hO (fun x => hq.step.1 _)
    (s := -s) (by rwa [abs_neg])
  have he : (fun o : ChainOrders b => Real.exp (s *
      (score q.coeff ((chainOfOrders o).row (i + l)) -
        score q.coeff ((chainOfOrders o).row i)))) = fun o =>
      Real.exp (s * (score (insideCoeff hm q.coeff) (orderedPrefix o.1 (k + l)) -
        score (insideCoeff hm q.coeff) (orderedPrefix o.1 k))) *
      Real.exp (-s * (score (outsideCoeff hm q.coeff) (orderedPrefix o.2 (k' + l)) -
        score (outsideCoeff hm q.coeff) (orderedPrefix o.2 k'))) := by
    funext o
    rw [← Real.exp_add]
    congr 1
    rw [chain_score hm, chain_score hm, e₁, e₂]
    simp only [score, insideCoeff, outsideCoeff]
    ring
  rw [he, chain_expectation_mul
    (fun e => Real.exp (s * (score (insideCoeff hm q.coeff) (orderedPrefix e (k + l)) -
        score (insideCoeff hm q.coeff) (orderedPrefix e k))))
    (fun e => Real.exp (-s * (score (outsideCoeff hm q.coeff) (orderedPrefix e (k' + l)) -
        score (outsideCoeff hm q.coeff) (orderedPrefix e k'))))]
  refine (mul_le_mul g₁ g₂ (expect_nonneg fun _ _ => (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

end WindowShort
