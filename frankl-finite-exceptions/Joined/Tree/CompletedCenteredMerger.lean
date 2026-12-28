module

public import Joined.Tree.CompletedCapStatistics
public import Joined.Tree.CompletedRawMerger
public import Joined.Tree.MergerRecentering
public import Joined.Tree.MergerSecondMoment
public import Joined.WindowMerge.IndependentSplitPower

@[expose] public section

open Finset Window WindowMerge WindowRanks
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

noncomputable def completedMergerPowerError (C R h : ℝ) : ℝ :=
  (Nat.cast 24 : ℝ)*C*
    (((Nat.cast 2 : ℝ)*(Nat.cast 3 : ℝ)^(h-1))*
      ((Nat.cast 2 : ℝ)/(1-(h-1)*((Nat.cast 127 : ℝ)/(Nat.cast 129 : ℝ))))^
        ((Nat.cast 129 : ℝ)/(Nat.cast 256 : ℝ))*R)

noncomputable def completedMergerMeanError (C h : ℝ) : ℝ :=
  C*((Nat.cast 4 : ℝ)*(1+1/(h/(Nat.cast 2 : ℝ)-1)))^2

private theorem capped_mean_range {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℤ)
    (lo hi : ℤ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hb : ∀ x, lo ≤ X x ∧ X x ≤ hi) :
    (lo : ℝ) ≤ ∑ x, w x*(X x : ℝ) ∧ (∑ x, w x*(X x : ℝ)) ≤ hi := by
  constructor
  · conv_lhs => rw [← one_mul (lo : ℝ),← hn,sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (hb x).1) (hw x)
  · conv_rhs => rw [← one_mul (hi : ℝ),← hn,sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (hb x).2) (hw x)

private theorem capped_power_scale {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℤ)
    (lo hi : ℤ) (μ h R : ℝ) (hlo : (lo : ℝ) ≤ μ) (hhi : μ ≤ hi) (hR : (hi : ℝ)-lo ≤ R)
    (hh : 0 < h) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hb : ∀ x, lo ≤ X x ∧ X x ≤ hi) :
    (∑ x, w x*|(X x : ℝ)-μ|^h)^(1/h : ℝ) ≤ R := by
  have hRn : 0 ≤ R := by linarith
  have hM : 0 ≤ ∑ x, w x*|(X x : ℝ)-μ|^h := sum_nonneg fun x _ =>
    mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hB (x : Ω) : |(X x : ℝ)-μ| ≤ R := by
    have hx₁ : (lo : ℝ) ≤ (X x : ℝ) := by exact_mod_cast (hb x).1
    have hx₂ : (X x : ℝ) ≤ hi := by exact_mod_cast (hb x).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hpow : (∑ x, w x*|(X x : ℝ)-μ|^h) ≤ R^h := by
    conv_rhs => rw [← one_mul (R^h),← hn,sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hB x) hh.le) (hw x)
  calc
    _ ≤ (R^h)^(1/h : ℝ) := Real.rpow_le_rpow hM hpow (by positivity)
    _ = R := by rw [← Real.rpow_mul hRn,mul_one_div_cancel hh.ne',Real.rpow_one]

set_option maxHeartbeats 800000 in
/-- Center the actual greedy cutoff and retain the separate variance
and higher-power bounds. Both error budgets depend only on the part
sizes and clip width, and the cap values are arbitrary. -/
theorem completed_centered_merger {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (cap₁ cap₂ : AdjacentRankCap) (h R η : ℝ)
    (hRa : 2+(A.hi a : ℝ)-A.lo a ≤ R) (hRb : 2+(A.hi b : ℝ)-A.lo b ≤ R)
    (hh : 2 < h) (hhp : h < 256/127) (hη : 0 < η) :
    let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
    let W := pairedCapWeight cap₁.weight cap₂.weight
    let g (x : GreedyOrderPair m N) := (A.greedy a b cap₁ cap₂ x : ℝ)
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let α := completedMergerPowerError C R h
    let β := completedMergerPowerError C R 2
    let D := completedMergerMeanError C h
    let V := A.cappedVariance a cap₁ 2+A.cappedVariance b cap₂ 2
    let M := A.cappedVariance a cap₁ h
    let T := A.cappedVariance b cap₂ h
    |(∑ x ∈ S, W x*g x)-(A.signedMean a cap₁+A.signedMean b cap₂)| ≤
      D*M^(1/h : ℝ)*T^(1/h : ℝ) ∧
    (centeredPowerNorm S W 2 g)^2 ≤ (1+β)*V ∧
    (D*R ≤ η → (centeredPowerNorm S W h g)^2 ≤
      (1+η)*(1+α+η)*(M^(2/h : ℝ)+T^(2/h : ℝ))+(1+η)*24^(2/h : ℝ)*V) := by
  intro S W g C α β D V M T
  let Ω := GreedyOrderPair m N
  let X (x : Ω) := A.cappedBlock a cap₁ x.1.1 x.2 0 0
  let Z (x : Ω) := A.cappedBlock b cap₂ x.1.2 x.2 0 0
  let μ := A.signedMean a cap₁
  let ν := A.signedMean b cap₂
  have hS : S = univ := univ_product_univ
  have hw (x : Ω) : 0 ≤ W x :=
    (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).1 x (by simp)
  have hn : ∑ x, W x = 1 := by
    simpa only [W,pairedCapWeight,univ_product_univ,card_univ] using
      (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).2
  have hX (x : Ω) : A.lo a ≤ X x ∧ X x ≤ A.hi a := completed_capped_block_bounds A a cap₁ _ _ _ _
  have hZ (x : Ω) : A.lo b ≤ Z x ∧ Z x ≤ A.hi b := completed_capped_block_bounds A b cap₂ _ _ _ _
  have hμ : (∑ x, W x*(X x : ℝ)) = μ :=
    (completed_capped_statistics A a b cap₁ cap₂ (fun x => (x : ℝ))).1.trans
      (completed_capped_statistics_encoded A a cap₁ h).1
  have hν : (∑ x, W x*(Z x : ℝ)) = ν :=
    (completed_capped_statistics A a b cap₁ cap₂ (fun x => (x : ℝ))).2.trans
      (completed_capped_statistics_encoded A b cap₂ h).1
  have hμ' := capped_mean_range W X (A.lo a) (A.hi a) hw hn hX
  have hν' := capped_mean_range W Z (A.lo b) (A.hi b) hw hn hZ
  rw [hμ] at hμ'
  rw [hν] at hν'
  have hM (p : ℝ) : (∑ x, W x*|(X x : ℝ)-μ|^p) = A.cappedVariance a cap₁ p :=
    (completed_capped_statistics A a b cap₁ cap₂ (fun x => |(x : ℝ)-μ|^p)).1.trans
      (completed_capped_statistics_encoded A a cap₁ p).2
  have hT (p : ℝ) : (∑ x, W x*|(Z x : ℝ)-ν|^p) = A.cappedVariance b cap₂ p :=
    (completed_capped_statistics A a b cap₁ cap₂ (fun x => |(x : ℝ)-ν|^p)).2.trans
      (completed_capped_statistics_encoded A b cap₂ p).2
  have hraw (p : ℝ) (hp : 2 ≤ p) (hp' : p < 256/127) :=
    completed_raw_merger A hd hsep hD hσ hτ ha hb hK hab hba hrows hLM hMK hMg hI hO hlarge
      cap₁ cap₂ μ ν p R hμ'.1 hμ'.2 hν'.1 hν'.2 hRa hRb hp hp'
  let f₁ (x : Ω) := (X x : ℝ)-μ
  let f₂ (x : Ω) := (Z x : ℝ)-ν
  have hf₁ : ∑ x, W x*f₁ x = 0 := by dsimp only [f₁]; simp [mul_sub,sum_sub_distrib,← sum_mul,hμ,hn]
  have hf₂ : ∑ x, W x*f₂ x = 0 := by dsimp only [f₂]; simp [mul_sub,sum_sub_distrib,← sum_mul,hν,hn]
  have hV : (∑ x, W x*(f₁ x)^2)+(∑ x, W x*(f₂ x)^2) = V := by
    simpa only [V,f₁,Real.rpow_two,sq_abs] using congrArg₂ (·+·) (hM 2) (hT 2)
  have hv : 0 ≤ V := hV ▸ add_nonneg
    (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg (f₁ x)))
    (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg (f₂ x)))
  have hm₀ : 0 ≤ M := by
    change 0 ≤ A.cappedVariance a cap₁ h
    rw [← hM h]
    exact sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg (f₁ x)) h)
  have ht₀ : 0 ≤ T := by
    change 0 ≤ A.cappedVariance b cap₂ h
    rw [← hT h]
    exact sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg (f₂ x)) h)
  have he (x y : Ω) : (((X x+Z y : ℤ) : ℝ)-(μ+ν)) = f₁ x+f₂ y := by
    dsimp only [f₁,f₂]
    push_cast
    ring
  have hm := (hraw h hh.le hhp).2 hh
  change |(∑ x, W x*g x)-((∑ x, W x*(X x : ℝ))+(∑ x, W x*(Z x : ℝ)))| ≤ _ at hm
  rw [hμ,hν,hM,hT] at hm
  change |(∑ x, W x*g x)-(μ+ν)| ≤ D*M^(1/h : ℝ)*T^(1/h : ℝ) at hm
  rw [hS]
  refine ⟨hm,?_,?_⟩
  · have hb₂ : (∑ x, W x*|g x-(μ+ν)|^(2 : ℝ)) ≤
      (∑ x, ∑ y, W x*W y*|((X x+Z y : ℤ) : ℝ)-(μ+ν)|^(2 : ℝ))+
      β*((∑ x, W x*|(X x : ℝ)-μ|^(2 : ℝ))+(∑ x, W x*|(Z x : ℝ)-ν|^(2 : ℝ))) := by
      simpa only [β,completedMergerPowerError,Nat.cast_ofNat,mul_assoc] using (hraw 2 le_rfl (by norm_num)).1
    rw [hM,hT] at hb₂
    simp_rw [he] at hb₂
    rw [independent_centered_second W f₁ f₂ hn hf₁ hf₂,hV] at hb₂
    change _ ≤ V+β*V at hb₂
    exact (centered_second_le_raw W g (μ+ν) hw hn).trans (hb₂.trans_eq (by ring))
  · intro hsmall
    have hbₕ : (∑ x, W x*|g x-(μ+ν)|^h) ≤
      (∑ x, ∑ y, W x*W y*|((X x+Z y : ℤ) : ℝ)-(μ+ν)|^h)+
      α*((∑ x, W x*|(X x : ℝ)-μ|^h)+(∑ x, W x*|(Z x : ℝ)-ν|^h)) := by
      simpa only [α,completedMergerPowerError,Nat.cast_ofNat,mul_assoc] using (hraw h hh.le hhp).1
    rw [hM,hT] at hbₕ
    simp_rw [he] at hbₕ
    change _ ≤ (∑ x, ∑ y, W x*W y*|f₁ x+f₂ y|^h)+α*(M+T) at hbₕ
    have hs := independent_split_power W f₁ W f₂ hw hw hn hn h hh.le (by linarith)
    change _ ≤ (∑ x, W x*|(X x : ℝ)-μ|^h)+(∑ x, W x*|(Z x : ℝ)-ν|^h)+_ at hs
    rw [hM,hT,hV] at hs
    have hraw' := hbₕ.trans (add_le_add hs le_rfl)
    have ha₀ : 0 ≤ α := by
      have h' : 0 < 1-(h-1)*(127/129) := by linarith
      have hR₀ : 0 ≤ R := by linarith only [hRa,hμ'.1,hμ'.2]
      dsimp only [α,completedMergerPowerError,C]
      simp only [Nat.cast_ofNat]
      positivity
    have hD₀ : 0 ≤ D := by
      dsimp only [D,completedMergerMeanError,C]
      positivity
    have hT' := capped_power_scale W Z (A.lo b) (A.hi b) ν h R hν'.1 hν'.2
      (by linarith only [hRb]) (by linarith) hw hn hZ
    rw [hT] at hT'
    have hM' : M^(1/h : ℝ) ≤ Real.sqrt (M^(2/h : ℝ)+T^(2/h : ℝ)) := by
      rw [Real.le_sqrt (Real.rpow_nonneg hm₀ _) (by positivity),← Real.rpow_natCast,← Real.rpow_mul hm₀]
      have he' : (1/h)*((2:ℕ):ℝ) = 2/h := by push_cast; ring
      rw [he']
      exact le_add_of_nonneg_right (Real.rpow_nonneg ht₀ _)
    have hmean' : |(∑ x, W x*g x)-(μ+ν)| ≤ η*Real.sqrt (M^(2/h : ℝ)+T^(2/h : ℝ)) :=
      hm.trans (calc
        _ ≤ D*M^(1/h : ℝ)*R := mul_le_mul_of_nonneg_left hT' (by positivity)
        _ = (D*R)*M^(1/h : ℝ) := by ring
        _ ≤ _ := mul_le_mul hsmall hM' (by positivity) hη.le)
    exact merger_recentered_power W g h (μ+ν) α η M T V hh.le ha₀ hη hm₀ ht₀ hv hw hn
      (hraw'.trans_eq (by ring)) hmean'

/-- The actual merger meets the 1.3 energy bound under explicit
finite room and small-width conditions. -/
theorem completed_capped_merger_energy {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (cap₁ cap₂ : AdjacentRankCap) (h R : ℝ)
    (hRa : 2+(A.hi a : ℝ)-A.lo a ≤ R) (hRb : 2+(A.hi b : ℝ)-A.lo b ≤ R)
    (hh : 2 < h) (hhp : h < 256/127)
    (hsmall : let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
      completedMergerPowerError C R h ≤ 1/100 ∧
      completedMergerPowerError C R 2 ≤ 1/10 ∧ completedMergerMeanError C h*R ≤ 1/100) :
    let c : ℝ := 1/260
    let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
    let W := pairedCapWeight cap₁.weight cap₂.weight
    let g (x : GreedyOrderPair m N) := (A.greedy a b cap₁ cap₂ x : ℝ)
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let s := (A.cappedVariance a cap₁ h)^(1/h : ℝ)
    let t := (A.cappedVariance b cap₂ h)^(1/h : ℝ)
    A.signedMean a cap₁+A.signedMean b cap₂ ≤ (∑ x ∈ S, W x*g x)+
      completedMergerMeanError C h*s*t ∧
    (centeredPowerNorm S W 2 g)^2+c*(centeredPowerNorm S W h g)^2 ≤
      (13/10)*(A.risk a cap₁ c h+A.risk b cap₂ c h) := by
  intro c S W g C s t
  obtain ⟨hm,hv,hhigher⟩ := completed_centered_merger A hd hsep hD hσ hτ ha hb hK hab hba
    hrows hLM hMK hMg hI hO hlarge cap₁ cap₂ h R (1/100) hRa hRb hh hhp (by norm_num)
  refine ⟨?_,?_⟩
  · have h := (abs_le.mp hm).1
    change -(completedMergerMeanError C _*s*t) ≤
      (∑ x ∈ S, W x*g x)-(A.signedMean a cap₁+A.signedMean b cap₂) at h
    linarith only [h]
  let V := A.cappedVariance a cap₁ 2+A.cappedVariance b cap₂ 2
  let H := s^2+t^2
  have hn (b : ℕ) (cap : AdjacentRankCap) (p : ℝ) : 0 ≤ A.cappedVariance b cap p := by
    unfold CompletedOrderData.cappedVariance
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap.normalized.2)
      (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg cap.normalized.1 (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hV : 0 ≤ V := add_nonneg (hn a cap₁ 2) (hn b cap₂ 2)
  have hH : 0 ≤ H := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp (x : ℝ) (hx : 0 ≤ x) : (x^(1/h : ℝ))^2 = x^(2/h : ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  have hH' : H = (A.cappedVariance a cap₁ h)^(2/h : ℝ)+(A.cappedVariance b cap₂ h)^(2/h : ℝ) := by
    dsimp only [H,s,t]
    rw [hp _ (hn a cap₁ h),hp _ (hn b cap₂ h)]
  have hv' : (centeredPowerNorm S W 2 g)^2 ≤ (11/10)*V := by
    change _ ≤ (1+completedMergerPowerError C R 2)*V at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall.2.1]) hV)
  have hh' := hhigher hsmall.2.2
  change (centeredPowerNorm S W h g)^2 ≤
    (1+1/100)*(1+completedMergerPowerError C R h+1/100)*
    ((A.cappedVariance a cap₁ h)^(2/h : ℝ)+(A.cappedVariance b cap₂ h)^(2/h : ℝ))+
    (1+1/100)*24^(2/h : ℝ)*V at hh'
  rw [← hH'] at hh'
  have h24 : (24 : ℝ)^(2/h : ℝ) ≤ 24 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by linarith : 0 < h)).mpr hh.le)).trans_eq
      (Real.rpow_one _)
  have hh'' : (centeredPowerNorm S W h g)^2 ≤ (11/10)*H+25*V :=
    hh'.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hsmall.1]) hH)
      (mul_le_mul_of_nonneg_right (by linarith only [h24]) hV))
  have hRisk : A.risk a cap₁ c h+A.risk b cap₂ c h = V+c*H := by
    change A.cappedVariance a cap₁ 2+c*s^2+(A.cappedVariance b cap₂ 2+c*t^2) =
      A.cappedVariance a cap₁ 2+A.cappedVariance b cap₂ 2+c*(s^2+t^2)
    ring
  rw [hRisk]
  dsimp only [c]
  linarith only [hv',hh'',hV,hH]

end WindowTree
