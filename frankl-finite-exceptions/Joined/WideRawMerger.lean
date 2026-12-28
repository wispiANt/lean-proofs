module

public import Joined.Tree.DiscreteGreedyMean
public import Joined.WindowMerge.IndependentSplitPower

@[expose] public section

open WindowRanks WindowTree WindowMerge
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000


noncomputable def wideVariance {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℤ) (j : ℤ) : ℝ :=
  let p := ∑ x, if j ≤ X x then w x else 0
  p*(1-p)

def WideReference {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (X Z : Ω → ℤ) (Y : ℤ → Ω → ℤ)
    (l₁ u₁ l₂ u₂ : ℤ) (C : ℝ) : Prop :=
  let W' (x : Ω×Ω) := W x.1*W x.2
  let F := wideVariance W X
  let G := wideVariance W' (fun x => Z x.2)
  let D (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y i x then W x else 0
  let H (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y (max l₁ (i-1)) x then W x else 0
  let Q (i j : ℤ) := ∑ x : Ω×Ω, if i ≤ X x.1 ∧ j ≤ Z x.2 then W' x else 0
  (∀ j ∈ Icc l₂ u₂, (∑ x, if j ≤ Y l₁ x then W x else 0) =
    ∑ x : Ω×Ω, if j ≤ Z x.2 then W' x else 0) ∧
  ∀ i ∈ Icc l₁ u₁, ∀ j ∈ Icc l₂ u₂,
    D i j ≤ Q i j ∧
    |D i j-H i j| ≤ C*Real.sqrt (F i)*Real.sqrt (G j) ∧
    |D i j-H i j| ≤ C*(F i)^((↑(129:ℕ):ℝ)/↑(256:ℕ))*(G j)^((↑(127:ℕ):ℝ)/↑(256:ℕ)) ∧
    |D i j-H i j| ≤ C*(G j)^((↑(129:ℕ):ℝ)/↑(256:ℕ))*(F i)^((↑(127:ℕ):ℝ)/↑(256:ℕ))

theorem wide_raw_merger {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (X Z : Ω → ℤ) (Y : ℤ → Ω → ℤ)
    (l₁ u₁ l₂ u₂ : ℤ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ W x) (hn : ∑ x, W x = 1)
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂)
    (hX : ∀ x, l₁ ≤ X x ∧ X x ≤ u₁) (hZ : ∀ x, l₂ ≤ Z x ∧ Z x ≤ u₂)
    (hY : ∀ i x, l₂ ≤ Y i x ∧ Y i x ≤ u₂)
    (href : WideReference W X Z Y l₁ u₁ l₂ u₂ C) (μ ν h R : ℝ)
    (hμ₀ : (l₁ : ℝ) ≤ μ) (hμ₁ : μ ≤ u₁)
    (hν₀ : (l₂ : ℝ) ≤ ν) (hν₁ : ν ≤ u₂)
    (hRa : 2+(u₁ : ℝ)-l₁ ≤ R) (hRb : 2+(u₂ : ℝ)-l₂ ≤ R)
    (hh : 2 ≤ h) (hhp : h < 256/127) :
    let g (x : Ω) := X x+Y (X x) x
    let M := ∑ x, W x*|(X x : ℝ)-μ|^h
    let T := ∑ x, W x*|(Z x : ℝ)-ν|^h
    let v := (h-1)*(127/129)
    ((∑ x, W x*|(g x : ℝ)-(μ+ν)|^h) ≤
      (∑ x, ∑ y, W x*W y*|((X x+Z y : ℤ) : ℝ)-(μ+ν)|^h)+
        24*C*((2*3^(h-1))*(2/(1-v))^(129/256 : ℝ)*R*(M+T))) ∧
    (2 < h → |(∑ x, W x*(g x : ℝ))-
      ((∑ x, W x*(X x : ℝ))+(∑ x, W x*(Z x : ℝ)))| ≤
      C*(4*(1+1/(h/2-1)))^2*M^(1/h : ℝ)*T^(1/h : ℝ)) := by
  intro g M T v
  let W' (x : Ω×Ω) := W x.1*W x.2
  let X' (x : Ω×Ω) := X x.1
  let Z' (x : Ω×Ω) := Z x.2
  obtain ⟨hbase,hrank⟩ := href
  have hw' (x : Ω×Ω) : 0 ≤ W' x := mul_nonneg (hw x.1) (hw x.2)
  have hl (f : Ω → ℝ) : (∑ x : Ω×Ω, W' x*f x.1) = ∑ x, W x*f x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    change (∑ y, W x*W y*f x) = _
    simp_rw [mul_right_comm (W x) _ (f x)]
    rw [← mul_sum,hn,mul_one]
  have hr' (f : Ω → ℝ) : (∑ x : Ω×Ω, W' x*f x.2) = ∑ x, W x*f x := by
    rw [Fintype.sum_prod_type]
    simp only [W',mul_assoc]
    simp_rw [← mul_sum]
    rw [← sum_mul,hn,one_mul]
  have hn' : ∑ x, W' x = 1 := by
    simpa only [mul_one,hn] using hl (fun _ => 1)
  have hsame (f : ℤ → ℝ) : (∑ x, W x*f (X x)) = ∑ x, W' x*f (X' x) :=
    (hl (fun x => f (X x))).symm
  have hgg (x : Ω) : g x = X x+Y (X x) x := rfl
  have hpq : (256/127 : ℝ).HolderConjugate (256/129) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1 : ℝ) < 256/127)]
    norm_num
  have hM : 0 ≤ M := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hN : 0 ≤ T := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hN' : (∑ x : Ω×Ω, W' x*|(Z' x : ℝ)-ν|^h) = T := hr' (fun x => |(Z x : ℝ)-ν|^h)
  have he : (∑ x : Ω×Ω, W' x*|((X' x+Z' x : ℤ) : ℝ)-(μ+ν)|^h) =
      ∑ x, ∑ y, W x*W y*|((X x+Z y : ℤ) : ℝ)-(μ+ν)|^h := by rw [Fintype.sum_prod_type]
  constructor
  · have he' := discrete_greedy_raw_power W W' X Y X' Z' (l₁) (u₁) (l₂) (u₂)
      μ ν h (256/127) (256/129) R C hμ₀ hμ₁ hν₀ hν₁ hRa hRb hh (by linarith)
      hhp hpq hw hw' hn hn' hX (fun i x => hY i x)
      (fun x => hX x.1) (fun x => hZ x.2) hsame hbase hC
      (fun i hi j hj => (hrank i hi j hj).1)
      (fun i hi j hj => by
        have H := (hrank i hi j hj).2.2
        have e₁ : 1/(256/129 : ℝ) = 129/256 := by norm_num
        have e₂ : 1/(256/127 : ℝ) = 127/256 := by norm_num
        rw [e₁,e₂]
        exact H)
    rw [he,hN'] at he'
    simp only [hgg]
    norm_num [v] at he' ⊢
    exact he'
  · intro hh'
    have hm := discrete_greedy_mean_from_spreads W W' X Y X' Z' (l₁) (u₁) (l₂) (u₂)
      hl₁ hl₂
      hX (fun i x => hY i x)
      (fun x => hX x.1) (fun x => hZ x.2) hsame hbase μ ν h
      (M^(1/h : ℝ)) (T^(1/h : ℝ)) C hh' (by positivity) (by positivity) hC hw hw' hn hn'
      (by change M ≤ _; rw [← Real.rpow_mul hM,one_div_mul_cancel (by linarith),Real.rpow_one])
      (by rw [hN',← Real.rpow_mul hN,one_div_mul_cancel (by linarith),Real.rpow_one])
      (fun i hi j hj => (hrank i hi j hj).2.1)
    have hm' : (∑ x : Ω×Ω, W' x*((X' x+Z' x : ℤ) : ℝ)) =
        (∑ x, W x*(X x : ℝ))+(∑ x, W x*(Z x : ℝ)) := by
      simp only [Int.cast_add,mul_add,sum_add_distrib]
      exact congrArg₂ (·+·) (hl (fun x => (X x : ℝ))) (hr' (fun x => (Z x : ℝ)))
    rw [hm'] at hm
    simpa only [hgg,mul_assoc] using hm

end Window.Pairs
