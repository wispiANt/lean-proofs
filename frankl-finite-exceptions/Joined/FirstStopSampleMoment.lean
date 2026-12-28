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

theorem slice_one_hit_fraction {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (x : Fin n) :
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

theorem slice_two_hit_exact {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (x y : Fin n) (hxy : x ≠ y) :
    (𝔼 X ∈ slice n k, if x ∈ X ∧ y ∈ X then (1 : ℝ) else 0) = ((k : ℝ)/n)*(((k : ℝ)-1)/((n : ℝ)-1)) := by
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
  rw [hq₂,hq₁]

/-- A centered list read on a uniform k-subset has the exact
finite-population second moment of its sum. -/
theorem slice_centered_sum_square_mean {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x, c x = 0) :
    (𝔼 X ∈ slice n k, (∑ x ∈ X, c x)^2) =
      ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1)) * ∑ x, (c x)^2 := by
  classical
  let p := (k : ℝ)/n
  let q := p*(((k : ℝ)-1)/((n : ℝ)-1))
  let T := slice n k
  let S := (univ : Finset (Fin n))
  have hExpand (X : Row n) : (∑ x ∈ X, c x)^2 =
      ∑ i, ∑ j, if i ∈ X ∧ j ∈ X then c i*c j else 0 := by
    have hs : (univ.filter (· ∈ X) : Row n) = X := by ext x; simp
    rw [← hs, sum_filter,pow_two,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by
      by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi,hj,mul_comm]
  have hJoint (i j : Fin n) :
      (𝔼 X ∈ T, if i ∈ X ∧ j ∈ X then c i*c j else 0) =
        c i*c j*(if i = j then p else q) := by
    have h₁ (X : Row n) : (if i ∈ X ∧ j ∈ X then c i*c j else 0) =
        (c i*c j)*(if i ∈ X ∧ j ∈ X then 1 else 0) := by split_ifs <;> simp
    simp only [h₁,← mul_expect]
    congr 1
    by_cases he : i = j
    · subst j
      simp only [and_self,ite_true,T,p]
      exact slice_one_hit_fraction hk hn i
    · simp only [he,ite_false,T,q,p]
      exact slice_two_hit_exact hk hn i j he
  have hRow (i : Fin n) :
      (∑ j, c i*c j*(if i = j then p else q)) = (p-q)*(c i)^2 := by
    have hSum : (∑ j, c i*c j*q) = 0 := by
      simp only [← sum_mul,← mul_sum,hc,mul_zero,zero_mul]
    calc
      _ = ∑ j, ((if i = j then (p-q)*(c i)^2 else 0)+c i*c j*q) := by
        apply sum_congr rfl
        intro j _
        by_cases he : i = j
        · subst j
          simp only [ite_true]
          ring
        · simp only [he,ite_false,zero_add]
      _ = _ := by
        rw [sum_add_distrib,hSum,add_zero,sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · simp
  calc
    _ = ∑ i, ∑ j, 𝔼 X ∈ T, if i ∈ X ∧ j ∈ X then c i*c j else 0 := by
      simp_rw [hExpand,expect_sum_comm]
      rfl
    _ = (p-q)*∑ i, (c i)^2 := by
      simp only [hJoint,hRow,← mul_sum]
    _ = _ := by dsimp only [p,q]; ring

/-- A uniform inside sample used for the replacement next-label
law has mean-square error at most its population mean divided by
the number of sampled labels, for bounded first-stop probabilities. -/
theorem first_stop_uniform_sample_variance {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (v : Fin n → ℝ) (hv : ∀ x, v x ∈ Set.Icc 0 1) :
    let A := (∑ x, v x)/(n : ℝ)
    (𝔼 X ∈ slice n k, (((∑ x ∈ X, v x)/(k : ℝ))-A)^2) ≤ A/(k : ℝ) := by
  intro A
  let c x := v x-A
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 0 < (n : ℝ)-1 := by
    have H : (2 : ℝ) ≤ n := by exact_mod_cast (hk.trans hn)
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hA : 0 ≤ A := div_nonneg (sum_nonneg fun x _ => (hv x).1) hn0.le
  have hPop : ∑ x, v x = (n : ℝ)*A := by
    dsimp only [A]
    field_simp
  have hc : ∑ x, c x = 0 := by
    simp only [c,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    rw [hPop,sub_self]
  have hC : ∑ x, (c x)^2 ≤ (n : ℝ)*A := by
    have hV : ∑ x, (v x)^2 ≤ ∑ x, v x := sum_le_sum fun x _ => by
      have ⟨h₁,h₂⟩ := hv x
      nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr h₂)]
    have hEq (x : Fin n) : (c x)^2 = (v x)^2-2*A*v x+A^2 := by dsimp only [c]; ring
    simp_rw [hEq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hPop]
    rw [hPop] at hV
    nlinarith only [hV,mul_nonneg hn0.le (sq_nonneg A)]
  have hSq (X : Row n) (hX : X ∈ slice n k) :
      (((∑ x ∈ X, v x)/(k : ℝ))-A)^2 = (∑ x ∈ X, c x)^2/(k : ℝ)^2 := by
    rw [← div_pow]
    congr 1
    have hCard := (mem_powersetCard.mp hX).2
    dsimp only [c]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hCard]
    field_simp
  rw [expect_congr rfl hSq]
  simp_rw [div_eq_mul_inv _ ((k : ℝ)^2), ← expect_mul]
  rw [slice_centered_sum_square_mean hk hn c hc, ← div_eq_mul_inv]
  have hp : 0 ≤ (k : ℝ)/n := by positivity
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
  have hRat : ((k : ℝ)-1)/((n : ℝ)-1) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (by
      have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith) hn1.le,
      (div_le_one hn1).mpr (by linarith)⟩
  apply (div_le_iff₀ (by positivity : 0 < (k : ℝ)^2)).mpr
  calc
    _ ≤ ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1))*((n : ℝ)*A) :=
      mul_le_mul_of_nonneg_left hC (mul_nonneg hp (sub_nonneg.mpr hRat.2))
    _ ≤ ((k : ℝ)/n)*1*((n : ℝ)*A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hRat.1]) hp)
        (mul_nonneg hn0.le hA)
    _ = _ := by field_simp

end WindowRanks
