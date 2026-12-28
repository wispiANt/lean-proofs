module

public import FixedProof.Scores.SizeA
public import FixedProof.LastTools.Smooth

@[expose] public section

/-! Lemma 43 (b), second claim: the mean of an odd smooth function of a centred linear statistic of a random set, two sides in turn. -/
open Finset MeasureTheory ProbabilityTheory LastTools

namespace Last.Sc
variable {α : Type*} [DecidableEq α]

/-- the error of `slice_smooth` in terms of the largest score -/
theorem slice_err {M : Finset α} {c : α → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ x ∈ M, |c x| ≤ A) :
    √(∑ x ∈ M, c x ^ 4) + (∑ x ∈ M, c x ^ 2) / M.card ≤ 2 * A * √(∑ x ∈ M, c x ^ 2) ∧ ∑ x ∈ M, |c x| ^ 3 ≤ A * ∑ x ∈ M, c x ^ 2 := by
  set N := ∑ x ∈ M, c x ^ 2 with hN
  have N0 : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ x ∈ M, c x ^ 4 ≤ A ^ 2 * N := by
    rw [hN, mul_sum]
    refine sum_le_sum fun x hx => ?_
    have : c x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
    nlinarith [sq_nonneg (c x)]
  have h2 : √(∑ x ∈ M, c x ^ 4) ≤ A * √N := by
    calc _ ≤ √(A ^ 2 * N) := Real.sqrt_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]
  have h3 : N / M.card ≤ A * √N := by
    rcases M.eq_empty_or_nonempty with rfl | hM
    · simp [hN]
    have m0 : (0 : ℝ) < M.card := by exact_mod_cast hM.card_pos
    have h4 : N ≤ M.card * A ^ 2 := by
      rw [hN]
      refine (sum_le_sum fun x hx => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
    have m1 : (1 : ℝ) ≤ M.card := by exact_mod_cast hM.card_pos
    rw [div_le_iff₀ m0]
    have h5 : √N ≤ A * M.card := by
      rw [Real.sqrt_le_left (by positivity)]
      calc N ≤ M.card * A ^ 2 := h4
        _ ≤ (M.card * M.card) * A ^ 2 := by gcongr; nlinarith
        _ = _ := by ring
    calc N = √N * √N := (Real.mul_self_sqrt N0).symm
      _ ≤ √N * (A * M.card) := by gcongr
      _ = _ := by ring
  refine ⟨by linarith, ?_⟩
  rw [hN, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [pow_succ', sq_abs]; exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

/-- one side, with a shift -/
theorem slice_shift {M : Finset α} {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ x ∈ M, |c x| ≤ A) {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hL : ∀ x y, |g2 x - g2 y| ≤ B * |x - y|) (h0 : ∀ x, |g2 x| ≤ B * |x|) (a : ℝ) :
    |smean M k (fun X => g (a + ∑ x ∈ X, c x)) - ∫ z, g (a + √(vfac M k * ∑ x ∈ M, c x ^ 2) * z) ∂gau| ≤
      B * A * (8 * a ^ 2 + 28 * ∑ x ∈ M, c x ^ 2) := by
  have key := slice_smooth (g := fun x => g (a + x)) (g1 := fun x => g1 (a + x)) (g2 := fun x => g2 (a + x)) hk hc
    (fun x => (hg (a + x)).comp_const_add a x) (fun x => (hg1 (a + x)).comp_const_add a x) (A₀ := B) (A₁ := B * |a|) hB (by positivity) hB
    (fun x y => by have := hL (a + x) (a + y); rwa [add_sub_add_left_eq_sub] at this)
    (fun x => (h0 _).trans (by rw [← mul_add]; gcongr; exact abs_add_le a x))
  obtain ⟨e1, e2⟩ := slice_err hA h
  set N := ∑ x ∈ M, c x ^ 2
  have N0 : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have s0 := Real.sqrt_nonneg N
  have s2 := Real.sq_sqrt N0
  refine key.trans ?_
  calc _ ≤ 8 * (B * |a| + B * √N) * (2 * A * √N) + 4 * B * (A * N) := by gcongr
    _ = B * A * (8 * (2 * |a| * √N) + 16 * √N ^ 2 + 4 * N) := by ring
    _ ≤ B * A * (8 * (|a| ^ 2 + √N ^ 2) + 16 * √N ^ 2 + 4 * N) := by gcongr; exact two_mul_le_add_sq _ _
    _ = _ := by rw [s2, sq_abs]; ring

theorem gau_sq : ∫ z, z ^ 2 ∂gau = 1 := by
  have h := gau_ibp (h := fun z => z) (h' := fun _ => 1) (fun x => hasDerivAt_id x) continuous_const zero_le_one (n := 0) (by simp)
  simpa [← sq] using h

theorem gau_neg (f : ℝ → ℝ) : ∫ z, f (-z) ∂gau = ∫ z, f z ∂gau := by
  rw [integral_gau, integral_gau, ← integral_neg_eq_self]
  congr 1; ext z; simp [LastTools.phi]

theorem integrable_smean (M : Finset α) (k : ℕ) {f : Finset α → ℝ → ℝ} (h : ∀ X, Integrable (f X) gau) :
    Integrable (fun z => smean M k (fun X => f X z)) gau := by
  have e : (fun z => smean M k (fun X => f X z)) = fun z => (∑ X ∈ powersetCard k M, f X z) / ((powersetCard k M).card : ℝ) := by
    ext z; exact expect_eq_sum_div_card _ _
  rw [e]
  exact (integrable_finsetSum _ fun X _ => h X).div_const _

theorem integral_smean (M : Finset α) (k : ℕ) {f : Finset α → ℝ → ℝ} (h : ∀ X, Integrable (f X) gau) :
    ∫ z, smean M k (fun X => f X z) ∂gau = smean M k fun X => ∫ z, f X z ∂gau := by
  have e : (fun z => smean M k (fun X => f X z)) = fun z => (∑ X ∈ powersetCard k M, f X z) / ((powersetCard k M).card : ℝ) := by
    ext z; exact expect_eq_sum_div_card _ _
  rw [e, integral_div, integral_finsetSum _ fun X _ => h X]
  exact (expect_eq_sum_div_card _ _).symm

/-- an odd function of the sum of two independent centred linear statistics -/
theorem two_sides {M M' : Finset α} {k k' : ℕ} (hk : k ≤ M.card) (hk' : k' ≤ M'.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0)
    (hc' : ∑ x ∈ M', c x = 0) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ x ∈ M, |c x| ≤ A) (h' : ∀ x ∈ M', |c x| ≤ A) {g g1 g2 : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hL : ∀ x y, |g2 x - g2 y| ≤ B * |x - y|) (h0 : ∀ x, |g2 x| ≤ B * |x|) (odd : ∀ x, g (-x) = -g x) :
    |smean M k fun X => smean M' k' fun Y => g (∑ x ∈ X, c x + ∑ y ∈ Y, c y)| ≤
      B * A * (36 * (∑ x ∈ M, c x ^ 2 + ∑ x ∈ M', c x ^ 2)) := by
  set N := ∑ x ∈ M, c x ^ 2 with hN
  set N' := ∑ x ∈ M', c x ^ 2 with hN'
  have N0 : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have N0' : 0 ≤ N' := sum_nonneg fun _ _ => sq_nonneg _
  have vb : ∀ {M : Finset α} {k : ℕ}, k ≤ M.card → 0 ≤ vfac M k ∧ vfac M k ≤ 1 := by
    intro M k hk
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · simp [vfac]
    rcases hk.eq_or_lt with rfl | h2
    · simp [vfac]
    exact ⟨(vfac_pos h1 h2).le, (vfac_le h1 h2).trans (by norm_num)⟩
  obtain ⟨v0, v1⟩ := vb hk
  obtain ⟨v0', v1'⟩ := vb hk'
  set s := √(vfac M k * N)
  set s' := √(vfac M' k' * N')
  have s2' : s' ^ 2 ≤ N' := by rw [Real.sq_sqrt (by positivity)]; exact mul_le_of_le_one_left N0' v1'
  have gc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have g1c : Continuous g1 := continuous_iff_continuousAt.2 fun x => (hg1 x).continuousAt
  have gr1 := growth_of_deriv hg1 hB (n := 1) fun x => (h0 x).trans (by rw [pow_one]; gcongr; linarith)
  have gr := growth_of_deriv hg (by positivity) gr1
  have ig : ∀ a b : ℝ, Integrable (fun z => g (a + b * z)) gau := fun a b => by
    refine integrable_growth (by fun_prop) (K := (|g 0| + (|g1 0| + B)) * (1 + |a| + |b|) ^ 3) (n := 3) fun z => (gr _).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    calc 1 + |a + b * z| ≤ 1 + (|a| + |b| * |z|) := by gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ _ := by nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg z, mul_nonneg (abs_nonneg a) (abs_nonneg z)]
  -- the second side
  have st1 : |(smean M k fun X => smean M' k' fun Y => g (∑ x ∈ X, c x + ∑ y ∈ Y, c y)) - smean M k fun X => ∫ z, g (∑ x ∈ X, c x + s' * z) ∂gau| ≤
      B * A * (8 * N + 28 * N') := by
    rw [← smean_sub]
    have b := fun X : Finset α => slice_shift hk' hc' hA hB h' hg hg1 hL h0 (∑ x ∈ X, c x)
    have m2 : smean M k (fun X => B * A * (8 * (∑ x ∈ X, c x) ^ 2 + 28 * N')) ≤ B * A * (8 * N + 28 * N') := by
      rw [smean_mul_left, smean_add, smean_mul_left, smean_const hk, smean_sq' hk hc]
      gcongr; exact mul_le_of_le_one_left N0 v1
    rw [abs_le]; constructor
    · have := smean_mono (M := M) (k := k) fun X _ _ => (abs_le.mp (b X)).1
      have e : smean M k (fun X => -(B * A * (8 * (∑ x ∈ X, c x) ^ 2 + 28 * N'))) = -smean M k (fun X => B * A * (8 * (∑ x ∈ X, c x) ^ 2 + 28 * N')) := by
        rw [← neg_one_mul, ← smean_mul_left]; simp
      rw [e] at this; linarith
    · exact (smean_mono fun X _ _ => (abs_le.mp (b X)).2).trans m2
  -- the first side
  have ig' : ∀ X : Finset α, Integrable (fun z => g (s' * z + ∑ x ∈ X, c x)) gau := fun X => by
    simpa only [add_comm] using ig (∑ x ∈ X, c x) s'
  have sw : (smean M k fun X => ∫ z, g (∑ x ∈ X, c x + s' * z) ∂gau) = ∫ z, smean M k (fun X => g (s' * z + ∑ x ∈ X, c x)) ∂gau := by
    rw [integral_smean M k ig']
    simp only [add_comm]
  have io : ∫ z, (∫ w, g (s' * z + s * w) ∂gau) ∂gau = 0 := by
    have e1 := gau_neg fun z => ∫ w, g (s' * z + s * w) ∂gau
    have e2 : ∀ z : ℝ, ∫ w, g (s' * -z + s * w) ∂gau = -∫ w, g (s' * z + s * w) ∂gau := fun z => by
      rw [← gau_neg, ← integral_neg]
      congr 1; ext w; rw [← odd]; congr 1; ring
    simp only [e2, integral_neg] at e1
    linarith
  have i1 := integrable_smean M k ig'
  have i3 : Integrable (fun z : ℝ => B * A * (8 * (s' * z) ^ 2 + 28 * N)) gau := by
    refine integrable_growth (by fun_prop) (K := B * A * (8 * s' ^ 2 + 28 * N)) (n := 2) fun z => ?_
    rw [abs_of_nonneg (by positivity), mul_assoc _ _ ((1 + |z|) ^ 2)]
    gcongr
    have : z ^ 2 ≤ (1 + |z|) ^ 2 := by rw [← sq_abs]; gcongr; linarith
    have h1 : 1 ≤ (1 + |z|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg z])
    calc _ = 8 * s' ^ 2 * z ^ 2 + 28 * N * 1 := by ring
      _ ≤ 8 * s' ^ 2 * (1 + |z|) ^ 2 + 28 * N * (1 + |z|) ^ 2 := by gcongr
      _ = _ := by ring
  have st2 : |∫ z, smean M k (fun X => g (s' * z + ∑ x ∈ X, c x)) ∂gau| ≤ B * A * (8 * N' + 28 * N) := by
    have b := fun z : ℝ => slice_shift hk hc hA hB h hg hg1 hL h0 (s' * z)
    have i4 : Integrable (fun z => ∫ w, g (s' * z + s * w) ∂gau) gau := by
      have mc : AEStronglyMeasurable (fun z => ∫ w, g (s' * z + s * w) ∂gau) gau := by
        refine (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => g (s' * p.1 + s * p.2)) ?_).aestronglyMeasurable
        exact Continuous.stronglyMeasurable (by fun_prop)
      refine (i1.norm.add i3).mono' mc (Filter.Eventually.of_forall fun z => ?_)
      have := b z
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      rw [abs_sub_comm] at this
      have t := abs_add_le (smean M k (fun X => g (s' * z + ∑ x ∈ X, c x))) (∫ w, g (s' * z + s * w) ∂gau - smean M k (fun X => g (s' * z + ∑ x ∈ X, c x)))
      rw [add_sub_cancel] at t
      linarith
    rw [← sub_zero (∫ z, smean M k (fun X => g (s' * z + ∑ x ∈ X, c x)) ∂gau), ← io, ← integral_sub i1 i4]
    refine (norm_integral_le_of_norm_le i3 (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact b z)).trans ?_
    have i5 : Integrable (fun z : ℝ => z ^ 2) gau := integrable_growth (by fun_prop) (K := 1) (n := 2) fun z => by
      rw [abs_of_nonneg (sq_nonneg z), one_mul, ← sq_abs]; gcongr; linarith
    have : ∫ z, B * A * (8 * (s' * z) ^ 2 + 28 * N) ∂gau = B * A * (8 * s' ^ 2 + 28 * N) := by
      rw [integral_const_mul]
      have e : (fun z : ℝ => 8 * (s' * z) ^ 2 + 28 * N) = fun z => 8 * s' ^ 2 * z ^ 2 + 28 * N := by ext z; ring
      rw [e, integral_add (i5.const_mul _) (integrable_const _), integral_const_mul, gau_sq]; simp
    rw [this]; gcongr
  rw [sw] at st1
  have t := abs_add_le ((smean M k fun X => smean M' k' fun Y => g (∑ x ∈ X, c x + ∑ y ∈ Y, c y)) - ∫ z, smean M k (fun X => g (s' * z + ∑ x ∈ X, c x)) ∂gau)
    (∫ z, smean M k (fun X => g (s' * z + ∑ x ∈ X, c x)) ∂gau)
  rw [sub_add_cancel] at t
  calc _ ≤ _ := t
    _ ≤ B * A * (8 * N + 28 * N') + B * A * (8 * N' + 28 * N) := add_le_add st1 st2
    _ = _ := by ring

end Last.Sc
