module

public import Joined.LastTools.SliceNormal
public import Joined.Location.ReflectedMean
public import Joined.Location.SteinBranches

@[expose] public section

namespace Location

open Filter Finset LastTools
open scoped Topology

variable {α : Type*} [DecidableEq α]

noncomputable section

/-- A uniform CDF error against a continuous function also controls the
strict inequality at each threshold. -/
theorem slice_strict_cdf_bound (M : Finset α) (k : ℕ) (S : Finset α → ℝ)
    (F : ℝ → ℝ) (hF : Continuous F) (E x : ℝ)
    (h : ∀ y, |sprob M k (fun X => S X ≤ y)-F y| ≤ E) :
    |sprob M k (fun X => S X < x)-F x| ≤ E := by
  classical
  let A := ((M.powersetCard k).image S).filter (· < x)
  have hleft : ∀ᶠ y in 𝓝[<] x, sprob M k (fun X => S X ≤ y) =
      sprob M k (fun X => S X < x) := by
    by_cases hA : A.Nonempty
    · let u := A.max' hA
      have hu : u < x := (mem_filter.mp (max'_mem A hA)).2
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu), self_mem_nhdsWithin]
        with y hy hy'
      unfold sprob
      apply smean_congr
      intro X hX hXk
      have h := show S X ≤ y ↔ S X < x from ⟨fun hv => hv.trans_lt hy', fun hv =>
        (le_max' A _ (mem_filter.mpr ⟨mem_image.mpr ⟨X,mem_powersetCard.mpr ⟨hX,hXk⟩,rfl⟩,hv⟩)).trans hy.out.le⟩
      simp only [h]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      unfold sprob
      refine smean_congr fun X hX hXk => ?_
      have hx : ¬ S X < x := fun h => hA ⟨_,mem_filter.mpr
        ⟨mem_image.mpr ⟨X,mem_powersetCard.mpr ⟨hX,hXk⟩,rfl⟩,h⟩⟩
      simp [hx,show ¬ S X ≤ y from fun h => hx (h.trans_lt hy)]
  have hlF : Tendsto F (𝓝[<] x) (𝓝 (F x)) := hF.continuousAt.continuousWithinAt
  have hlim := ((tendsto_const_nhds (x := sprob M k (fun X => S X < x))).sub hlF).abs
  have : NeBot (𝓝[<] x) := by infer_instance
  exact le_of_tendsto hlim (hleft.mono fun y hy => by simpa only [hy] using h y)

private theorem slice_interval_partition (M : Finset α) (k : ℕ) (S : Finset α → ℝ) (a b : ℝ)
    (hab : a ≤ b) :
    (sprob M k (fun X => a < S X ∧ S X ≤ b) =
        sprob M k (fun X => S X ≤ b)-sprob M k (fun X => S X ≤ a)) ∧
    (sprob M k (fun X => a ≤ S X ∧ S X < b) =
        sprob M k (fun X => S X < b)-sprob M k (fun X => S X < a)) := by
  unfold sprob
  rw [← smean_sub, ← smean_sub]
  constructor <;> apply smean_congr <;> intro X _ _ <;> dsimp only <;>
    split_ifs <;> norm_num <;> grind

/-- Normal CDF control bounds the imbalance in each pair of intervals
reflected about zero. An atom at zero contributes to neither interval. -/
theorem slice_reflected_interval_bound (M : Finset α) (k : ℕ) (S : Finset α → ℝ)
    (σ E a : ℝ) (ha : 0 ≤ a)
    (h : ∀ y, |sprob M k (fun X => S X ≤ y)-Phi (y/σ)| ≤ E) :
    |sprob M k (fun X => 0 < S X ∧ S X ≤ a) -
      sprob M k (fun X => -a ≤ S X ∧ S X < 0)| ≤ 4*E := by
  have hF : Continuous (fun y : ℝ => Phi (y/σ)) :=
    continuous_Phi.comp (continuous_id.div_const σ)
  have ht := slice_strict_cdf_bound M k S _ hF E
  have hA := (slice_interval_partition M k S 0 a ha).1
  have hB := (slice_interval_partition M k S (-a) 0 (neg_nonpos.mpr ha)).2
  rw [hA,hB]
  have h₁ := abs_le.mp (h a)
  have h₂ := abs_le.mp (h 0)
  have h₃ := abs_le.mp (ht 0 h)
  have h₄ := abs_le.mp (ht (-a) h)
  rw [zero_div, Phi_zero] at h₂ h₃
  rw [neg_div, Phi_neg] at h₄
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2,h₃.2,h₄.1],
    by linarith only [h₁.2,h₂.1,h₃.1,h₄.2]⟩

/-- Quantitative cancellation of the odd Stein term under a slice law
uniformly close to a centered normal. -/
theorem slice_odd_stein_bound (M : Finset α) (k : ℕ) (S : Finset α → ℝ)
    (σ E : ℝ) (hE : 0 ≤ E)
    (h : ∀ y, |sprob M k (fun X => S X ≤ y)-Phi (y/σ)| ≤ E) :
    |smean M k (fun X => posSteinSecond (S X))| ≤ 2*E := by
  classical
  let U := M.powersetCard k
  let p : Finset α → ℝ := fun _ => (U.card : ℝ)⁻¹
  have hmean (f : Finset α → ℝ) : (∑ z ∈ U, p z*f z) = smean M k f := by
    unfold p smean
    rw [← mul_sum, expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]
  have htest (a : ℝ) (ha : 0 ≤ a) :
      |∑ z ∈ U, p z*(if 0 < |S z| ∧ |S z| ≤ a then
        if 0 < S z then 1 else -1 else 0)| ≤ 4*E := by
    rw [hmean]
    refine (le_of_eq ?_).trans (slice_reflected_interval_bound M k S σ E a ha h)
    congr 1
    unfold sprob
    rw [← smean_sub]
    apply smean_congr
    intro X _ _
    rcases lt_trichotomy (S X) 0 with hx | hx | hx
    · rw [abs_of_neg hx]
      simp only [neg_pos.mpr hx,true_and,hx.not_gt,ite_false]
      simp only [show -S X ≤ a ↔ -a ≤ S X by constructor <;> intro h <;> linarith only [h],
        hx,false_and,and_true,ite_false,zero_sub]
      split_ifs <;> norm_num
    · simp [hx]
    · rw [abs_of_pos hx]
      simp only [hx,true_and,ite_true,hx.not_gt,and_false,ite_false,sub_zero]
  have hup (x : ℝ) (hx : 0 < x) : 0 ≤ posSteinSecond x ∧ posSteinSecond x ≤ 1/2 :=
    ⟨posSteinSecond_positive x hx,(le_abs_self _).trans (posSteinSecond_bound x)⟩
  have hfin := odd_mean_of_reflected_intervals U p S posSteinSecond (1/2) (4*E)
    (by norm_num) (by positivity) hup posSteinSecond_odd posSteinSecond_antitone htest
  rw [hmean] at hfin
  convert hfin using 1 <;> ring


theorem normal_phi_cdf_lipschitz (x y : ℝ) : |Phi x-Phi y| ≤ |x-y| := by
  have hφ (z : ℝ) : ‖phi z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (phi_pos z).le]
    have h := phi_zero_lt
    have h₀ := phi_pos 0
    have he : phi z ≤ phi 0 := by
      unfold phi
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simp only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    linarith only [he,h]
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_Phi z).hasDerivWithinAt) (fun z _ => hφ z)
      (Set.mem_univ y) (Set.mem_univ x)

/-- The finite normal approximation in the actual standard deviation scale,
allowing a constant shift with an explicit cost. -/
theorem slice_cdf_natural_variance (M : Finset α) (k : ℕ) (hk₀ : 0 < k) (hk : k < M.card)
    (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0) (h₂ : 0 < ∑ x ∈ M, c x^2)
    (B a : ℝ) (hB₀ : 0 ≤ B) (hB : ∀ x ∈ M, |c x| ≤ B) :
    let σ := √(vfac M k * ∑ x ∈ M, c x^2)
    ∀ u, |sprob M k (fun X => (∑ x ∈ X, c x)+a ≤ u) - Phi (u/σ)| ≤
      (20*B+|a|)/σ := by
  intro σ u
  let T := √(∑ x ∈ M, c x^2)
  let p := (k : ℝ)/M.card
  let P := p*(1-p)
  have hv := vfac_pos hk₀ hk
  have hT : 0 < T := Real.sqrt_pos.mpr h₂
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hv h₂)
  have hσ' : σ = √(vfac M k) * T := Real.sqrt_mul hv.le _
  have hN : (1:ℝ) < M.card := by exact_mod_cast (show 1 < M.card by omega)
  have hN₀ : 0 < (M.card:ℝ) := by linarith
  have hp : 0 < p := div_pos (by exact_mod_cast hk₀) hN₀
  have hp' : p < 1 := (div_lt_one hN₀).mpr (by exact_mod_cast hk)
  have hP : 0 < P := mul_pos hp (sub_pos.mpr hp')
  have hvP : vfac M k ≤ 2*P := by
    have he : vfac M k = P*((M.card:ℝ)/(M.card-1)) := by unfold vfac P p; field_simp
    rw [he]
    have hN₂ : (2:ℝ) ≤ M.card := by exact_mod_cast (show 2 ≤ M.card by omega)
    have hN' : (M.card:ℝ)/(M.card-1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < (M.card:ℝ)-1)]
      linarith
    linarith only [mul_le_mul_of_nonneg_left hN' hP.le]
  have hvRoot : √(vfac M k) ≤ 2*√P := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hv.le, mul_pow, Real.sq_sqrt hP.le]
    linarith only [hvP,hP]
  let b : α → ℝ := fun x => c x/T
  have hb : ∑ x ∈ M, b x = 0 := by simp only [b,← sum_div,hc,zero_div]
  have hb₂ : ∑ x ∈ M, b x^2 = 1 := by
    simp only [b,div_pow,← sum_div,show T^2 = ∑ x ∈ M, c x^2 from Real.sq_sqrt h₂.le,
      div_self h₂.ne']
  have hbB (x) (hx : x ∈ M) : |b x| ≤ B/T := by
    dsimp only [b]
    rw [abs_div,abs_of_pos hT]
    exact div_le_div_of_nonneg_right (hB x hx) hT.le
  have h := slice_kolmogorov hk₀ hk hb hb₂ hbB ((u-a)/σ)
  change |sprob M k (fun X => (∑ x ∈ X, b x) ≤ √(vfac M k)*((u-a)/σ)) -
    Phi ((u-a)/σ)| ≤ 10*(B/T)/√P at h
  have heq : sprob M k (fun X => (∑ x ∈ X, b x) ≤ √(vfac M k)*((u-a)/σ)) =
      sprob M k (fun X => (∑ x ∈ X, c x)+a ≤ u) := by
    unfold sprob
    apply smean_congr
    intro X _ _
    have he : √(vfac M k)*((u-a)/σ) = (u-a)/T := by
      rw [hσ']
      field_simp [Real.sqrt_pos.mpr hv |>.ne']
    simp only [b, ← sum_div, he, div_le_div_iff_of_pos_right hT, le_sub_iff_add_le]
  rw [heq] at h
  have herr : 10*(B/T)/√P ≤ 20*B/σ := by
    rw [hσ', ← mul_div_assoc, div_div, div_le_div_iff₀ (mul_pos hT (Real.sqrt_pos.mpr hP)) (mul_pos (Real.sqrt_pos.mpr hv) hT)]
    nlinarith only [mul_le_mul_of_nonneg_right hvRoot (mul_nonneg hB₀ hT.le)]
  have hshift := normal_phi_cdf_lipschitz ((u-a)/σ) (u/σ)
  rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_of_pos hσ] at hshift
  calc
    _ ≤ _ := abs_sub_le _ (Phi ((u-a)/σ)) _
    _ ≤ 20*B/σ+|a|/σ := add_le_add (h.trans herr) hshift
    _ = _ := (add_div _ _ _).symm


theorem slice_cdf_small_interval (M : Finset α) (k : ℕ) (S : Finset α → ℝ)
    (σ E a : ℝ) (hσ : 0 < σ) (ha : 0 ≤ a)
    (h : ∀ y, |sprob M k (fun X => S X ≤ y)-Phi (y/σ)| ≤ E) :
    sprob M k (fun X => |S X| ≤ a) ≤ 2*E+2*a/σ := by
  have hF : Continuous (fun y : ℝ => Phi (y/σ)) :=
    continuous_Phi.comp (continuous_id.div_const σ)
  have hB := abs_le.mp (slice_strict_cdf_bound M k S _ hF E (-a) h)
  have hA := abs_le.mp (h a)
  have hrep : sprob M k (fun X => |S X| ≤ a) =
      sprob M k (fun X => S X ≤ a)-sprob M k (fun X => S X < -a) := by
    unfold sprob
    rw [← smean_sub]
    apply smean_congr
    intro X _ _
    dsimp only
    simp only [abs_le]
    split_ifs <;> norm_num <;> grind
  rw [hrep]
  have hL := le_trans (le_abs_self _) (normal_phi_cdf_lipschitz (a/σ) (-a/σ))
  rw [← sub_div, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)] at hL
  linarith only [hA.2,hB.1,hL]

end
end Location
