module

public import Joined.Recover.StarRankTransfer

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The sum of fixed label weights has the expected inclusion rate on a
uniform slice. -/
theorem slice_weighted_mean (V : Finset ℕ) (k : ℕ) (hk : k ≤ V.card)
    (w : ℕ → ℝ) : avg V k (fun A => ∑ x ∈ A, w x) =
      (k : ℝ)/V.card*(∑ x ∈ V, w x) := by
  classical
  by_cases h0 : k=0
  · subst k
    simp [avg]
  have hVp : 0 < V.card := by omega
  have hV : (0 : ℝ) < V.card := by exact_mod_cast hVp
  have hcol (x : ℕ) (hx : x ∈ V) :
      ((V.powersetCard k).filter (fun A => x ∈ A)).card = (V.card-1).choose (k-1) := by
    have he : ({x} : Finset ℕ) ⊆ V := singleton_subset_iff.mpr hx
    have hc := Finset.card_filter_powersetCard_subset ({x} : Finset ℕ) V k he
      (by rw [card_singleton]; omega)
    simpa only [card_singleton,singleton_subset_iff] using hc
  have hsum : (∑ A ∈ V.powersetCard k, ∑ x ∈ A, w x) =
      ((V.card-1).choose (k-1) : ℝ)*∑ x ∈ V, w x := by
    calc
      _ = ∑ A ∈ V.powersetCard k, ∑ x ∈ V, if x ∈ A then w x else 0 := by
        apply sum_congr rfl
        intro A hA
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hA).1]
      _ = _ := by
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro x hx
        rw [← sum_filter,sum_const,hcol x hx,nsmul_eq_mul]
  unfold avg
  rw [hsum]
  have hchoose : ((V.card-1).choose (k-1) : ℝ)*(V.card : ℝ) =
      (V.card.choose k : ℝ)*(k : ℝ) := by
    exact_mod_cast (show (V.card-1).choose (k-1)*V.card = V.card.choose k*k from by
      have h := Nat.choose_mul_succ_eq (V.card-1) (k-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ V.card),← Nat.choose_succ_right_eq, Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
      exact h)
  have hd : (0 : ℝ) < V.card.choose k := by exact_mod_cast Nat.choose_pos hk
  field_simp [hV.ne',hd.ne']
  nlinarith only [congrArg (fun y : ℝ => y*(∑ x ∈ V, w x)) hchoose]

set_option maxHeartbeats 1000000 in
/-- One adjacent-rank coupling step for a Lipschitz test of a subset's
weighted total, in the finite average notation. -/
theorem slice_adjacent_lipschitz (V : Finset ℕ) (k : ℕ) (hk : k+1 ≤ V.card)
    (w : ℕ → ℝ) (hw : ∀ x ∈ V, 0 ≤ w x) (F : ℝ → ℝ)
    (K : ℝ) (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    |avg V (k+1) (fun A => F (∑ x ∈ A, w x)) -
      avg V k (fun A => F (∑ x ∈ A, w x))| ≤ K*(∑ x ∈ V, w x)/V.card := by
  classical
  let f (A : Finset ℕ) := F (∑ x ∈ A, w x)
  let Q (A : Finset ℕ) := ∑ x ∈ A, w x
  have hk' : (0 : ℝ) < k+1 := by positivity
  have hm := (star_rank_marginals hk f).1
  have hstep (A : Finset ℕ) (hA : A ⊆ V) (x : ℕ) (hx : x ∈ A) :
      |f A-f (A.erase x)| ≤ K*w x := by
    have hh := hF (Q A) (Q (A.erase x))
    have he : Q A-Q (A.erase x)=w x := by
      unfold Q
      rw [sum_erase_eq_sub hx]
      ring
    change |f A-f (A.erase x)| ≤ _
    rw [he,abs_of_nonneg (hw x (hA hx))] at hh
    exact hh
  have hmean := slice_weighted_mean V (k+1) hk w
  have hadd : avg V (k+1) (fun A => K*Q A) =
      (k+1 : ℝ)*(K*(∑ x ∈ V, w x)/V.card) := by
    rw [avg_mul_left]
    change K*avg V (k+1) (fun A => ∑ x ∈ A, w x) = _
    rw [hmean,Nat.cast_add,Nat.cast_one]
    ring
  have hUp : avg V (k+1) (fun A => (k+1 : ℝ)*f A) ≤
      avg V (k+1) (fun A => (∑ x ∈ A, f (A.erase x))+K*Q A) := by
    apply avg_mono
    intro A hA hcard
    have hh := sum_le_sum (s := A) (fun x hx =>
      show f A ≤ f (A.erase x)+K*w x by
        have h := (le_abs_self _).trans (hstep A hA x hx)
        linarith only [h])
    simpa only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hcard,Nat.cast_add,
      Nat.cast_one,Q] using hh
  have hLow : avg V (k+1) (fun A => ∑ x ∈ A, f (A.erase x)) ≤
      avg V (k+1) (fun A => (k+1 : ℝ)*f A+K*Q A) := by
    apply avg_mono
    intro A hA hcard
    have hh := sum_le_sum (s := A) (fun x hx =>
      show f (A.erase x) ≤ f A+K*w x by
        have h := (neg_le_abs _).trans (hstep A hA x hx)
        linarith only [h])
    simpa only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hcard,Nat.cast_add,
      Nat.cast_one,Q] using hh
  rw [avg_mul_left,avg_add,hm,hadd] at hUp
  rw [avg_add,hm,avg_mul_left,hadd] at hLow
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hk'
    nlinarith only [hLow]
  · apply le_of_mul_le_mul_left _ hk'
    nlinarith only [hUp]

end Window.Recover
