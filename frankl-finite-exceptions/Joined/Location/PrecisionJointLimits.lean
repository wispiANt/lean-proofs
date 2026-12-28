module

public import Joined.Location.LocationSubpower
public import Joined.Location.PrecisionTransferSupport

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

theorem precision_small_from_inv {f g P : ℕ → ℝ} (hP : ∀ᶠ i in atTop, 0 < P i)
    (hG : ∀ᶠ i in atTop, (P i)⁻¹ ≤ g i)
    (hF : ∀ᶠ i in atTop, 0 ≤ f i) (hLim : Tendsto (fun i => P i*f i) atTop (𝓝 0)) :
    LittleO f g := by
  intro ε hε
  filter_upwards [hP,hG,hF,hLim.eventually_lt_const hε] with i hp hg hf h
  have hPg := mul_le_mul_of_nonneg_left hg hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hPg
  have h₁ : 0 < g i := (inv_pos.mpr hp).trans_le hg
  rw [abs_of_nonneg hf,abs_of_pos h₁]
  have h₂ := mul_le_mul_of_nonneg_left hPg hε.le
  have h₃ : P i*f i ≤ P i*(ε*g i) := by
    change P i*f i < ε at h
    calc
      _ ≤ ε := h.le
      _ = ε*1 := by ring
      _ ≤ ε*(P i*g i) := h₂
      _ = _ := by ring
  exact le_of_mul_le_mul_left h₃ hp

theorem precision_small_from_inv_sq {f g P : ℕ → ℝ} (hP : ∀ᶠ i in atTop, 0 < P i)
    (hG : ∀ᶠ i in atTop, (P i)⁻¹ ≤ g i)
    (hF : ∀ᶠ i in atTop, 0 ≤ f i) (hLim : Tendsto (fun i => (P i)^2*f i) atTop (𝓝 0)) :
    LittleO f (fun i => (g i)^2) := by
  apply precision_small_from_inv (P := fun i => (P i)^2) (hP.mono fun _ hp => sq_pos_of_pos hp) ?_ hF hLim
  filter_upwards [hP,hG] with i hp hg
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hg _

set_option maxHeartbeats 1200000 in
/-- The finite coupling only needs a second moment, an ordinary sign
fit and small-ball control to transfer the estimates at precision scale. -/
theorem location_precision_joint_limits {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {Ω : ℕ → Type*} [∀ i, DecidableEq (Ω i)]
    (S : (i : ℕ) → Finset (Ω i)) (p : (i : ℕ) → Ω i → ℝ)
    (f : (i : ℕ) → Ω i → Bool) (x y : (i : ℕ) → Ω i → ℝ) (b : ℕ → ℝ)
    (C : ℝ) (hC : 0 < C)
    (hP₀ : ∀ᶠ i in atTop, ((Split.pure (s.params i) (K i)).P)⁻¹ ≤ b i)
    (hp : ∀ᶠ i in atTop, ∀ a ∈ S i, 0 ≤ p i a)
    (hMoment : ∀ᶠ i in atTop,
      (∑ a ∈ S i, p i a*(x i a-y i a)^2) ≤ C*(s.params i).lam/(K i:ℝ))
    (hOldSign : ∀ᶠ i in atTop,
      (∑ a ∈ S i,p i a*|(if f i a then (1:ℝ) else 0)-(if 0 ≤ x i a then 1 else 0)|) ≤
        C*√((s.params i).lam/(Split.pure (s.params i) (K i)).P))
    (hSmall : ∀ᶠ i in atTop, ∀ t : ℝ, 0 < t →
      (∑ a ∈ S i,p i a*(if |x i a| ≤ t then 1 else 0)) ≤
        C*(t+((Split.pure (s.params i) (K i)).P)⁻¹))
    (hTail : ∀ δ > 0, LittleO
      (fun i => ∑ a ∈ S i, p i a*(if x i a < -δ then if f i a then 1 else 0 else 0)) b) :
    LittleO (fun i => ∑ a ∈ S i, p i a*
      (_root_.Location.clippedLoss (f i a) (x i a)-_root_.Location.clippedLoss (f i a) (y i a))) b ∧
    ∀ δ > 0, LittleO
      (fun i => ∑ a ∈ S i, p i a*(if y i a < -δ then if f i a then 1 else 0 else 0)) b := by
  classical
  let P i := (Split.pure (s.params i) (K i)).P
  let Λ i := (s.params i).lam
  let U i := (S i).filter (fun a => (f i a = true ↔ 0 ≤ x i a) = False ∨ (0 ≤ x i a ↔ 0 ≤ y i a) = False)
  let V i := ∑ a ∈ S i,p i a*(x i a-y i a)^2
  let M i := ∑ a ∈ S i ∩ U i,p i a
  let t i := (√(P i))⁻¹
  have hPt : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hP := hPt.eventually_gt_atTop 0
  have hΛ i : 0 ≤ Λ i := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
  have hPk i : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hV : ∀ᶠ i in atTop, 0 ≤ V i := hp.mono fun i h =>
    sum_nonneg fun a ha => mul_nonneg (h a ha) (sq_nonneg _)
  have hM : ∀ᶠ i in atTop, 0 ≤ M i := hp.mono fun _ h =>
    sum_nonneg fun a ha => h a (mem_inter.mp ha).1
  have hU : ∀ᶠ i in atTop, ∀ a ∈ S i, a ∉ U i →
      (if f i a then 0 ≤ x i a else x i a ≤ 0) ∧ (if f i a then 0 ≤ y i a else y i a ≤ 0) := by
    filter_upwards [hP,hp] with i hPi hi
    exact (precision_transfer_support (S i) (p i) (f i) (x i) (y i) (t i)
      (inv_pos.mpr (Real.sqrt_pos.mpr hPi)) hi).1
  have hLam := location_lambda_div_root_rank hs hCase hLoc
  have hL0 : Tendsto (fun i => P i*V i) atTop (𝓝 0) := by
    refine squeeze_zero' ((hP.and hV).mono fun _ hi => mul_nonneg hi.1.le hi.2) ?_
      (by simpa only [mul_zero] using hLam.const_mul C)
    filter_upwards [hP,hMoment] with i hPi hV
    refine (mul_le_mul_of_nonneg_left hV hPi.le).trans_eq ?_
    change P i*(C*Λ i/(K i:ℝ)) = C*(Λ i/P i)
    rw [← hPk]
    have he : P i ≠ 0 := hPi.ne'
    field_simp
  have hMbd : ∀ᶠ i in atTop, M i ≤ C*(√(Λ i/P i)+(t i+(P i)⁻¹)+Λ i/P i) := by
    filter_upwards [hP,hp,hMoment,hOldSign,hSmall] with i hP hp hMoment hSign hSmall
    have ht : 0 < t i := inv_pos.mpr (Real.sqrt_pos.mpr hP)
    have h := (precision_transfer_support (S i) (p i) (f i) (x i) (y i) (t i) ht hp).2
    have hts : (t i)^2 = (P i)⁻¹ := by unfold t; rw [inv_pow,Real.sq_sqrt hP.le]
    have h₁ : V i/(t i)^2 ≤ C*(Λ i/P i) := by
      refine (div_le_div_of_nonneg_right hMoment (sq_nonneg _)).trans_eq ?_
      change (C*Λ i/(K i:ℝ))/(t i)^2 = C*(Λ i/P i)
      rw [hts,← hPk,div_inv_eq_mul]
      have hPi : P i ≠ 0 := hP.ne'
      field_simp
    exact h.trans ((add_le_add (add_le_add hSign (hSmall (t i) ht)) h₁).trans_eq (by ring))
  have hSqrtZ : Tendsto (fun i => Λ i*√(Λ i/P i)) atTop (𝓝 0) := by
    apply (location_lambda_power_div_rank_power hs hCase hLoc (3/2) (1/2) (by norm_num) (by norm_num)).congr'
    filter_upwards [hP] with i hP
    change (Λ i)^(3/2:ℝ)/(P i)^(1/2:ℝ) = Λ i*√(Λ i/P i)
    rw [Real.sqrt_eq_rpow,Real.div_rpow (hΛ i) hP.le,← mul_div_assoc]
    have hPos : 0 < Λ i := (by norm_num : (0:ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)
    have he : Λ i * (Λ i)^(1/2:ℝ) = (Λ i)^(3/2:ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Λ i)]
      rw [← Real.rpow_add hPos]
      norm_num
    rw [he]
  have hT : Tendsto (fun i => Λ i*t i) atTop (𝓝 0) := by
    apply (location_lambda_power_div_rank_power hs hCase hLoc 1 (1/2) (by norm_num) (by norm_num)).congr'
    exact .of_forall fun i => by change (Λ i)^(1:ℝ)/(P i)^(1/2:ℝ) = _; rw [Real.rpow_one,← Real.sqrt_eq_rpow]; rfl
  have hLamSq : Tendsto (fun i => Λ i*(Λ i/P i)) atTop (𝓝 0) := by
    apply (location_lambda_power_div_rank_power hs hCase hLoc 2 1 (by norm_num) (by norm_num)).congr'
    exact .of_forall fun i => by change (Λ i)^(2:ℝ)/(P i)^(1:ℝ) = _; rw [Real.rpow_one,Real.rpow_two]; ring
  have hMV := ((hSqrtZ.add (hT.add hLam)).add hLamSq).const_mul C
  simp only [add_zero,mul_zero] at hMV
  have hL1 : Tendsto (fun i => Λ i*M i) atTop (𝓝 0) := by
    refine squeeze_zero' (hM.mono fun i hm => mul_nonneg (hΛ i) hm) ?_ hMV
    filter_upwards [hMbd] with i hm
    exact (mul_le_mul_of_nonneg_left hm (hΛ i)).trans_eq (by ring)
  have hProduct : Tendsto (fun i => (P i)^2*(M i*V i)) atTop (𝓝 0) := by
    refine squeeze_zero' (((hP.and hM).and hV).mono fun _ hi => mul_nonneg (sq_nonneg _)
      (mul_nonneg hi.1.2 hi.2)) ?_ (by simpa only [mul_zero] using hL1.const_mul C)
    filter_upwards [hMoment,hM,hP] with i he hm hP
    rw [hPk]
    have hk : (0:ℝ) < K i := by rw [← hPk]; exact sq_pos_of_pos hP
    calc
      _ ≤ (K i:ℝ)*(M i*(C*Λ i/(K i:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hm) hk.le
      _ = C*(Λ i*M i) := by field_simp
  exact precision_transfer_limits S U p f x y b hp hU
    (precision_small_from_inv hP hP₀ hV hL0)
    (precision_small_from_inv_sq hP hP₀ ((hM.and hV).mono fun _ hi => mul_nonneg hi.1 hi.2) hProduct) hTail

end Window.Location
