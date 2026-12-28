module

public import Joined.Tree.DesignatedCappedReference

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

set_option maxHeartbeats 700000 in
/-- Raw moments of the conditional capped merger, with separately
prescribed outside recipients and the exact independent-reference law. -/
theorem designated_raw_merger {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (R₁ R₂ : Row n) (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R₁∪R₂))
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (hrg : 8 ≤ r*A.g) (hR₁ : 4*R₁.card ≤ a*A.g) (hR₂ : 4*R₂.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap) (μ ν h R : ℝ)
    (hμ₀ : (A.lo a : ℝ) ≤ μ) (hμ₁ : μ ≤ A.hi a)
    (hν₀ : (A.lo b : ℝ) ≤ ν) (hν₁ : ν ≤ A.hi b)
    (hRa : 2+(A.hi a : ℝ)-A.lo a ≤ R) (hRb : 2+(A.hi b : ℝ)-A.lo b ≤ R)
    (hh : 2 ≤ h) (hhp : h < 256/127) :
    let Ω := GreedyOrderPair m N
    let W := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
    let X (x : Ω) := designatedCappedBlock A R₁ a cap₁ x.1.1 x.2 0 0
    let Z (x : Ω) := designatedCappedBlock A R₂ b cap₂ x.1.2 x.2 0 0
    let g (x : Ω) := X x+designatedCappedBlock A R₂ b cap₂ x.1.2 x.2
      (((a*A.K : ℕ) : ℤ)+X x).toNat (((a*A.g-R₁.card : ℕ) : ℤ)-X x).toNat
    let M := ∑ x, W x*|(X x : ℝ)-μ|^h
    let T := ∑ x, W x*|(Z x : ℝ)-ν|^h
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let v := (h-1)*(127/129)
    ((∑ x, W x*|(g x : ℝ)-(μ+ν)|^h) ≤
      (∑ x, ∑ y, W x*W y*|((X x+Z y : ℤ) : ℝ)-(μ+ν)|^h)+
        24*C*((2*3^(h-1))*(2/(1-v))^(129/256 : ℝ)*R*(M+T))) ∧
    (2 < h → |(∑ x, W x*(g x : ℝ))-
      ((∑ x, W x*(X x : ℝ))+(∑ x, W x*(Z x : ℝ)))| ≤
      C*(4*(1+1/(h/2-1)))^2*M^(1/h : ℝ)*T^(1/h : ℝ)) := by
  intro Ω W X Z g M T C v
  let bnd := designated_capped_block_bounds A
  let Y (t : ℤ) (x : Ω) := designatedCappedBlock A R₂ b cap₂ x.1.2 x.2
    (((a*A.K : ℕ) : ℤ)+t).toNat (((a*A.g-R₁.card : ℕ) : ℤ)-t).toNat
  let W' (x : Ω×Ω) := W x.1*W x.2
  let X' (x : Ω×Ω) := X x.1
  let Z' (x : Ω×Ω) := Z x.2
  obtain ⟨hbase,hrank⟩ := designated_capped_reference A hd hsep hD hσ hτ R₁ R₂ hfree ha hb hK hab hba
    hrows hLM hMK hMg hI hO hlarge hrg hR₁ hR₂ cap₁ cap₂
  have hw : ∀ x, 0 ≤ W x := by
    intro x
    exact (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).1
      x (by simp)
  have hn : ∑ x, W x = 1 := by
    simpa only [W,pairedCapWeight,univ_product_univ,card_univ] using
      (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).2
  have hw' (x : Ω×Ω) : 0 ≤ W' x := mul_nonneg (hw x.1) (hw x.2)
  have hl (f : Ω → ℝ) : (∑ x : Ω×Ω, W' x*f x.1) = ∑ x, W x*f x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    change (∑ y, W x*W y*f x) = _
    simp only [mul_right_comm (W x)]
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
  have hC : 0 ≤ C := by dsimp only [C]; positivity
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
  · have he' := discrete_greedy_raw_power W W' X Y X' Z' (A.lo a) (A.hi a) (A.lo b) (A.hi b)
      μ ν h (256/127) (256/129) R C hμ₀ hμ₁ hν₀ hν₁ hRa hRb hh (by linarith)
      hhp hpq hw hw' hn hn' (fun x => bnd R₁ a cap₁ _ _ 0 0) (fun _ _ => bnd R₂ b cap₂ _ _ _ _)
      (fun x => bnd R₁ a cap₁ _ _ 0 0) (fun x => bnd R₂ b cap₂ _ _ 0 0) hsame hbase hC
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
    have hm := discrete_greedy_mean_from_spreads W W' X Y X' Z' (A.lo a) (A.hi a) (A.lo b) (A.hi b)
      (completed_clip_ordered A a) (completed_clip_ordered A b)
      (fun x => bnd R₁ a cap₁ _ _ 0 0) (fun _ _ => bnd R₂ b cap₂ _ _ _ _)
      (fun x => bnd R₁ a cap₁ _ _ 0 0) (fun x => bnd R₂ b cap₂ _ _ 0 0) hsame hbase μ ν h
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

end WindowTree
