module

public import Joined.Tree.MergerRecentering
public import Joined.Tree.MergerSecondMoment
public import Joined.WideRawMerger

@[expose] public section

open WindowRanks WindowTree WindowMerge
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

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

noncomputable def completedMergerPowerError (C R h : ℝ) : ℝ :=
  (Nat.cast 24 : ℝ)*C*
    (((Nat.cast 2 : ℝ)*(Nat.cast 3 : ℝ)^(h-1))*
      ((Nat.cast 2 : ℝ)/(1-(h-1)*((Nat.cast 127 : ℝ)/(Nat.cast 129 : ℝ))))^
        ((Nat.cast 129 : ℝ)/(Nat.cast 256 : ℝ))*R)

noncomputable def completedMergerMeanError (C h : ℝ) : ℝ :=
  C*((Nat.cast 4 : ℝ)*(1+1/(h/(Nat.cast 2 : ℝ)-1)))^2

theorem wide_centered_merger {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (X Z : Ω → ℤ) (Y : ℤ → Ω → ℤ)
    (l₁ u₁ l₂ u₂ : ℤ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ W x) (hn : ∑ x, W x = 1)
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂)
    (hX : ∀ x, l₁ ≤ X x ∧ X x ≤ u₁) (hZ : ∀ x, l₂ ≤ Z x ∧ Z x ≤ u₂)
    (hY : ∀ i x, l₂ ≤ Y i x ∧ Y i x ≤ u₂)
    (href : WideReference W X Z Y l₁ u₁ l₂ u₂ C) (h R η : ℝ)
    (hRa : 2+(u₁ : ℝ)-l₁ ≤ R) (hRb : 2+(u₂ : ℝ)-l₂ ≤ R)
    (hh : 2 < h) (hhp : h < 256/127) (hη : 0 < η) :
    let S := (univ : Finset Ω)
    let μ := ∑ x, W x*(X x : ℝ)
    let ν := ∑ x, W x*(Z x : ℝ)
    let v₁ (p : ℝ) := ∑ x, W x*|(X x : ℝ)-μ|^p
    let v₂ (p : ℝ) := ∑ x, W x*|(Z x : ℝ)-ν|^p
    let g (x : Ω) := ((X x+Y (X x) x : ℤ) : ℝ)
    let α := completedMergerPowerError C R h
    let β := completedMergerPowerError C R 2
    let D := completedMergerMeanError C h
    let V := v₁ 2+v₂ 2
    let M := v₁ h
    let T := v₂ h
    |(∑ x ∈ S, W x*g x)-(μ+ν)| ≤
      D*M^(1/h : ℝ)*T^(1/h : ℝ) ∧
    (centeredPowerNorm S W 2 g)^2 ≤ (1+β)*V ∧
    (D*R ≤ η → (centeredPowerNorm S W h g)^2 ≤
      (1+η)*(1+α+η)*(M^(2/h : ℝ)+T^(2/h : ℝ))+(1+η)*24^(2/h : ℝ)*V) := by
  intro S μ ν v₁ v₂ g α β D V M T
  have hμ : (∑ x, W x*(X x : ℝ)) = μ := rfl
  have hν : (∑ x, W x*(Z x : ℝ)) = ν := rfl
  have hμ' := capped_mean_range W X (l₁) (u₁) hw hn hX
  have hν' := capped_mean_range W Z (l₂) (u₂) hw hn hZ
  have hM (p : ℝ) : (∑ x, W x*|(X x : ℝ)-μ|^p) = v₁ p := rfl
  have hT (p : ℝ) : (∑ x, W x*|(Z x : ℝ)-ν|^p) = v₂ p := rfl
  have hraw (p : ℝ) (hp : 2 ≤ p) (hp' : p < 256/127) :=
    wide_raw_merger W X Z Y l₁ u₁ l₂ u₂ C hC hw hn hl₁ hl₂ hX hZ hY href μ ν p R hμ'.1 hμ'.2 hν'.1 hν'.2 hRa hRb hp hp'
  let f₁ (x : Ω) := (X x : ℝ)-μ
  let f₂ (x : Ω) := (Z x : ℝ)-ν
  have hf₁ : ∑ x, W x*f₁ x = 0 := by dsimp only [f₁]; rw [show (∑ x, W x*((X x : ℝ)-μ)) = (∑ x, W x*(X x : ℝ))-(∑ x, W x)*μ by
      simp only [mul_sub,sum_sub_distrib,← sum_mul],hμ,hn,one_mul,sub_self]
  have hf₂ : ∑ x, W x*f₂ x = 0 := by dsimp only [f₂]; rw [show (∑ x, W x*((Z x : ℝ)-ν)) = (∑ x, W x*(Z x : ℝ))-(∑ x, W x)*ν by
      simp only [mul_sub,sum_sub_distrib,← sum_mul],hν,hn,one_mul,sub_self]
  have hV : (∑ x, W x*(f₁ x)^2)+(∑ x, W x*(f₂ x)^2) = V := by
    simpa only [V,f₁,Real.rpow_two,sq_abs] using congrArg₂ (·+·) (hM 2) (hT 2)
  have hv : 0 ≤ V := hV ▸ add_nonneg
    (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg (f₁ x)))
    (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg (f₂ x)))
  have hm₀ : 0 ≤ M := by
    change 0 ≤ v₁ h
    rw [← hM h]
    exact sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg (f₁ x)) h)
  have ht₀ : 0 ≤ T := by
    change 0 ≤ v₂ h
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
  unfold S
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
      dsimp only [α,completedMergerPowerError]
      simp only [Nat.cast_ofNat]
      positivity
    have hD₀ : 0 ≤ D := by
      dsimp only [D,completedMergerMeanError]
      positivity
    have hT' := capped_power_scale W Z (l₂) (u₂) ν h R hν'.1 hν'.2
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


end Window.Pairs
