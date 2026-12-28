module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.MatchingPhaseMoment
public import Joined.Window.Defs

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem slice_containing_count {n k : ℕ} (A : Row n) (hA : A.card ≤ k) :
    (𝔼 X ∈ slice n k, if A ⊆ X then (1 : ℝ) else 0) =
      ((n-A.card).choose (k-A.card) : ℝ)/(n.choose k : ℝ) := by
  rw [expect_eq_sum_div_card,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,slice,card_powersetCard,card_univ,Fintype.card_fin]
  rw [card_filter_powersetCard_subset A univ k (subset_univ _) hA,card_univ,Fintype.card_fin]

private theorem slice_one_hit_fraction {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (x : Fin n) :
    (𝔼 X ∈ slice n k, if x ∈ X then (1 : ℝ) else 0) = (k : ℝ)/n := by
  simpa only [singleton_subset_iff,card_singleton] using
    (slice_containing_count (k := k) {x} (by simp; omega)).trans (by
      rw [card_singleton]
      have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
      have h' : (n : ℝ)*((n-1).choose (k-1) : ℝ) = (n.choose k : ℝ)*k := by exact_mod_cast h
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hp : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
      apply (div_eq_div_iff hp.ne' hn₀.ne').mpr
      linarith)

private theorem slice_two_hit_fraction {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (x y : Fin n) (hxy : x ≠ y) :
    (𝔼 X ∈ slice n k, if x ∈ X ∧ y ∈ X then (1 : ℝ) else 0) ≤ ((k : ℝ)/n)^2 := by
  have hcard : ({x,y} : Row n).card = 2 := card_pair hxy
  have hSub (X : Row n) : {x,y} ⊆ X ↔ x ∈ X ∧ y ∈ X := by simp [insert_subset_iff]
  have hp : (𝔼 X ∈ slice n k, if x ∈ X ∧ y ∈ X then (1 : ℝ) else 0) =
      (𝔼 X ∈ slice n k, if ({x,y} : Row n) ⊆ X then (1 : ℝ) else 0) :=
    expect_congr rfl (fun X _ => by simp only [hSub])
  rw [hp, slice_containing_count {x,y} (hcard.trans_le hk), hcard]
  have h₁ := Nat.add_one_mul_choose_eq (n-1) (k-1)
  have h₂ := Nat.add_one_mul_choose_eq (n-2) (k-2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ k)] at h₁
  rw [show n-2+1 = n-1 by omega, show k-2+1 = k-1 by omega] at h₂
  have h₁' : (n : ℝ)*((n-1).choose (k-1) : ℝ) = (n.choose k : ℝ)*k := by exact_mod_cast h₁
  have h₂' : ((n : ℝ)-1)*((n-2).choose (k-2) : ℝ) =
      ((n-1).choose (k-1) : ℝ)*((k : ℝ)-1) := by
    have h' : ((n-1 : ℕ) : ℝ)*((n-2).choose (k-2) : ℝ) =
        ((n-1).choose (k-1) : ℝ)*((k-1 : ℕ) : ℝ) := by exact_mod_cast h₂
    push_cast [show 1 ≤ n by omega, show 1 ≤ k by omega] at h'
    exact h' 
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₁ : 0 < (n : ℝ)-1 := by
    have H : (2 : ℝ) ≤ n := by exact_mod_cast (hk.trans hn)
    linarith
  have hnk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
  have hq₁ : ((n-1).choose (k-1) : ℝ) / (n.choose k : ℝ) = (k : ℝ)/n :=
    (div_eq_div_iff hnk.ne' hn₀.ne').mpr (by linarith)
  have hq₂ : ((n-2).choose (k-2) : ℝ) / (n.choose k : ℝ) =
      (((n-1).choose (k-1) : ℝ)/(n.choose k : ℝ))*(((k : ℝ)-1)/((n : ℝ)-1)) := by
    rw [div_mul_div_comm]
    apply (div_eq_div_iff hnk.ne' (mul_pos hnk hn₁).ne').mpr
    linear_combination (n.choose k : ℝ)*h₂'
  rw [hq₂,hq₁,sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_div_iff₀ hn₁ hn₀).mpr
  have H : (k : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [H]

private abbrev Straddles {n : ℕ} (X : Row n) (x y : Fin n) : Prop :=
  (x ∈ X ∧ y ∉ X) ∨ (x ∉ X ∧ y ∈ X)

/-- A fixed pair is straddled with probability at most twice
the sampling fraction of its part. -/
theorem matching_slice_single_active {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (x y : Fin n) :
    (𝔼 X ∈ slice n k, if (x ∈ X ∧ y ∉ X) ∨ (x ∉ X ∧ y ∈ X) then (1 : ℝ) else 0) ≤
      2*((k : ℝ)/n) := by
  have h (X : Row n) : (if Straddles X x y then (1 : ℝ) else 0) ≤
      (if x ∈ X then 1 else 0) + (if y ∈ X then 1 else 0) := by
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> norm_num [Straddles,hx,hy]
  change (𝔼 X ∈ slice n k, if Straddles X x y then (1 : ℝ) else 0) ≤ _
  refine (expect_le_expect fun X _ => h X).trans_eq ?_
  rw [expect_add_distrib,slice_one_hit_fraction hk hn x,slice_one_hit_fraction hk hn y]
  ring

/-- For two disjoint matched pairs, active membership of both
costs at most four times the squared sampling fraction. -/
theorem matching_slice_double_active {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (x y z w : Fin n) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    (𝔼 X ∈ slice n k, if ((x ∈ X ∧ y ∉ X) ∨ (x ∉ X ∧ y ∈ X)) ∧
      ((z ∈ X ∧ w ∉ X) ∨ (z ∉ X ∧ w ∈ X)) then (1 : ℝ) else 0) ≤
      4*((k : ℝ)/n)^2 := by
  have h (X : Row n) : (if Straddles X x y ∧ Straddles X z w then (1 : ℝ) else 0) ≤
      (if x ∈ X ∧ z ∈ X then 1 else 0) + (if x ∈ X ∧ w ∈ X then 1 else 0) +
      (if y ∈ X ∧ z ∈ X then 1 else 0) + (if y ∈ X ∧ w ∈ X then 1 else 0) := by
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;>
      by_cases hz : z ∈ X <;> by_cases hw : w ∈ X <;> norm_num [Straddles,hx,hy,hz,hw]
  change (𝔼 X ∈ slice n k, if Straddles X x y ∧ Straddles X z w then (1 : ℝ) else 0) ≤ _
  refine (expect_le_expect fun X _ => h X).trans ?_
  simp only [expect_add_distrib]
  linarith only [slice_two_hit_fraction hk hn x z hxz,slice_two_hit_fraction hk hn x w hxw,
    slice_two_hit_fraction hk hn y z hyz,slice_two_hit_fraction hk hn y w hyw]

/-- The active phase mass in §24.4 has bounded second moment on
the actual central slice, uniformly over any fixed matching. -/
theorem matching_slice_phase_second_moment {n k : ℕ} {I : Type*} [Fintype I]
    (hk : 2 ≤ k) (hn : k ≤ n) (x y : I → Fin n)
    (hMatching : ∀ i j, i ≠ j → Disjoint ({x i,y i} : Row n) {x j,y j})
    (q : I → ℝ) (r C D : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
    (hSparse : (k : ℝ)/n ≤ D/r) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hEnergy : ∑ i, q i ≤ C*r) :
    (𝔼 X ∈ slice n k, (∑ i, if (x i ∈ X ∧ y i ∉ X) ∨ (x i ∉ X ∧ y i ∈ X)
      then q i else 0)^2) ≤ (2*D)*C + (4*D^2)*C^2 := by
  classical
  let F := slice n k
  let w (X : Row n) := if X ∈ F then (1 : ℝ)/F.card else 0
  have hW (f : Row n → ℝ) : (∑ X, w X*f X) = 𝔼 X ∈ F, f X := by
    simp only [w,ite_mul,zero_mul]
    rw [← sum_filter, filter_mem_eq_inter,univ_inter,← mul_sum,one_div_mul_eq_div,expect_eq_sum_div_card]
  have hp (P : Row n → Prop) [DecidablePred P] :
      (∑ X, if P X then w X else 0) = 𝔼 X ∈ F, if P X then (1 : ℝ) else 0 := by
    rw [← hW]
    exact sum_congr rfl fun X _ => by split_ifs <;> simp
  have hRatio : 0 ≤ (k : ℝ)/n := by positivity
  rw [← hW]
  have hite (X : Row n) (i : I) :
      (if (x i ∈ X ∧ y i ∉ X) ∨ (x i ∉ X ∧ y i ∈ X) then q i else 0) =
        @ite ℝ (Straddles X (x i) (y i)) (Classical.propDecidable _) (q i) 0 :=
    congrArg (fun d => @ite ℝ _ d (q i) 0) (Subsingleton.elim _ _)
  simp_rw [hite]
  apply matching_phase_mass_second_moment w (fun X i => Straddles X (x i) (y i))
    q r (2*D) (4*D^2) C hr (by positivity) (by positivity) hq hEnergy
  · intro i
    rw [@hp (fun X => Straddles X (x i) (y i)) (fun _ => Classical.propDecidable _)]
    have h := matching_slice_single_active hk hn (x i) (y i)
    refine le_trans (le_of_eq (expect_congr rfl fun X _ => ?_)) (h.trans ?_)
    · exact congrArg (fun d => @ite ℝ _ d 1 0) (Subsingleton.elim _ _)
    calc
      _ ≤ 2*(D/r) := mul_le_mul_of_nonneg_left hSparse (by norm_num)
      _ = _ := by ring
  · intro i j hij
    rw [@hp (fun X => Straddles X (x i) (y i) ∧ Straddles X (x j) (y j))
      (fun X => @instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))]
    have H := Finset.disjoint_left.mp (hMatching i j hij)
    have hn' (u v : Fin n) (hu : u ∈ ({x i,y i} : Row n)) (hv : v ∈ ({x j,y j} : Row n)) : u ≠ v :=
      fun he => H hu (he.symm ▸ hv)
    have hxz := hn' (x i) (x j) (by simp) (by simp)
    have hxw := hn' (x i) (y j) (by simp) (by simp)
    have hyz := hn' (y i) (x j) (by simp) (by simp)
    have hyw := hn' (y i) (y j) (by simp) (by simp)
    have h := matching_slice_double_active hk hn (x i) (y i) (x j) (y j) hxz hxw hyz hyw
    refine le_trans (le_of_eq (expect_congr rfl fun X _ => ?_)) (h.trans ?_)
    · exact congrArg (fun d => @ite ℝ _ d 1 0) (Subsingleton.elim _ _)
    calc
      _ ≤ 4*(D/r)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRatio hSparse 2) (by norm_num)
      _ = _ := by ring

end WindowRanks
