module

import all Mathlib.Basic.Real.Basic
public import Chord.IndependentBenchmarkRealization
public import Chord.IndependentConditionHead
public import Chord.IndependentLossDimension
public import Chord.BernoulliSplit

@[expose] public section

/-! Split a trial of the winning binomial to get a strictly better
heterogeneous competitor in the next dimension. -/

open Set MeasureTheory ProbabilityTheory unitInterval

namespace Chord

private theorem binomial_tail_increment (n k : ℕ) (p : ℝ) :
    binCDF n (k+1) p-binCDF n k p = (n.choose (k+1) : ℝ)*p^(k+1)*(1-p)^(n-(k+1)) := by
  unfold binCDF
  rw [Finset.sum_range_succ]
  ring

theorem exists_independent_split_binomial {n k : ℕ} (hk : k ≤ n) (p : I)
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (hmean : (k : ℝ) < ((n+1 : ℕ) : ℝ)*p) :
    ∃ (m : Fin (n+2) → ℝ) (μ : ∀ i, UnitLaw (m i)),
      (∑ i, m i) = (n+1 : ℕ)*(p : ℝ) ∧
      binCDF (n+1) k p < independentLowerTail μ k := by
  let q : I := ⟨(p : ℝ)/2,by constructor <;> linarith only [hp.1,hp.2]⟩
  let W (_ : Fin n) := weightedBernoulliUnit p (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  let A (t : ℝ) := independentLowerTail W t
  let a₀ := A k
  let a₁ := A ((k : ℝ)-1)
  let a₂ := A ((k : ℝ)-1-1)
  let p' : Fin (n+2) → I := Fin.cons q (Fin.cons q (fun _ : Fin n => p))
  let m (i : Fin (n+2)) := (p' i : ℝ)*1
  let μ (i : Fin (n+2)) := weightedBernoulliUnit (p' i) (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hμ₀ : (μ 0).measure = Ber((1 : ℝ),0,q) := rfl
  have hμ₁ : (μ 1).measure = Ber((1 : ℝ),0,q) := rfl
  have he : independentLowerTail μ k = bernoulliPairAverage a₀ a₁ a₂ q q :=
    independentLowerTail_equal_range_pair μ k 1 q q hμ₀ hμ₁
  have hA₀ : a₀ = binCDF n k p :=
    independentLowerTail_bernoulli_const (w := fun _ => 1) hk p _ (fun _ => rfl) le_rfl (lt_add_one _)
  have hstep (j : ℕ) (hj : j ≤ n) : A j = binCDF n j p :=
    independentLowerTail_bernoulli_const (w := fun _ => 1) hj p _ (fun _ => rfl) le_rfl (lt_add_one _)
  have hzero (t : ℝ) (ht : t < 0) : A t = 0 := independentLowerTail_of_negative W ht
  have hgap : a₁-a₂ < a₀-a₁ := by
    have h := binomial_atom_gt_predecessor (n := n+1) (show k < n+1 by omega) hp hmean
    rcases k with _ | j
    · change A (0-1)-A (0-1-1) < A 0-A (0-1)
      rw [hzero _ (by norm_num),hzero _ (by norm_num),show A 0 = binCDF n 0 p from hA₀]
      simpa [binCDF,Finset.sum_range_succ] using h
    · have hj : j ≤ n := by omega
      have hc : ((j+1 : ℕ) : ℝ)-1 = j := by push_cast; ring
      change A ((j+1 : ℕ)-1)-A (((j+1 : ℕ) : ℝ)-1-1) <
        A (j+1 : ℕ)-A (((j+1 : ℕ) : ℝ)-1)
      rw [hc,hstep j hj,hstep (j+1) hk,binomial_tail_increment]
      rcases j with _ | j
      · rw [hzero _ (by norm_num)]
        simpa [binCDF,Finset.sum_range_succ] using h
      · have hc' : ((j+1 : ℕ) : ℝ)-1 = j := by push_cast; ring
        rw [hc',hstep j (by omega),binomial_tail_increment]
        simpa only [Nat.add_sub_cancel,Nat.add_sub_cancel_left,ite_false,Nat.succ_ne_zero,
          show n+1-(j+1+1) = n-(j+1) by omega] using h
  have hP : bernoulliPairAverage a₀ a₁ a₂ p 0 = binCDF (n+1) k p := by
    let W' (_ : Fin (n+1)) := weightedBernoulliUnit p (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    have heW := independentLowerTail_weighted_head W' (k : ℝ) 0 1 p
      (show (W' 0).measure = Ber((1 : ℝ),0,p) from rfl)
    rw [independentLowerTail_bernoulli_const (w := fun _ => 1) (Nat.le_succ_of_le hk) p _
      (fun _ => rfl) le_rfl (lt_add_one _)] at heW
    change binCDF (n+1) k p = (1-(p : ℝ))*A ((k : ℝ)-0)+(p : ℝ)*A ((k : ℝ)-1) at heW
    rw [heW]
    simp [bernoulliPairAverage,a₀,a₁]
  have ht : 0 < (q : ℝ) := half_pos hp.1
  have ht' : (q : ℝ) < p := half_lt_self hp.1
  have h' := bernoulliPair_split_lt hgap ht ht'
  change bernoulliPairAverage a₀ a₁ a₂ p 0 <
    bernoulliPairAverage a₀ a₁ a₂ ((p : ℝ)-(p : ℝ)/2) q at h'
  rw [show (p : ℝ)-(p : ℝ)/2 = (q : ℝ) by dsimp [q]; ring,← he,hP] at h'
  refine ⟨m,μ,?_,h'⟩
  unfold m
  simp only [mul_one]
  rw [Fin.sum_univ_succ (fun i => (p' i : ℝ)),Fin.sum_univ_succ (fun i : Fin (n+1) => (p' i.succ : ℝ))]
  change (q : ℝ)+((q : ℝ)+∑ _i : Fin n, (p : ℝ)) = ((n+1 : ℕ) : ℝ)*p
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [q]
  push_cast
  ring

theorem exists_split_above_previous_benchmark {n : ℕ} {c x : ℝ}
    (hc : 1 ≤ c) (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) :
    ∃ (m : Fin (n+2) → ℝ) (μ : ∀ i, UnitLaw (m i)) (b : ℝ),
      b ∈ Icc 0 ((n+2 : ℕ) : ℝ) ∧ x ≤ (∑ i, m i)-c*b ∧
      V (n+1) c (x/c) < independentLowerTail μ b := by
  have hc₀ := zero_lt_one.trans_le hc
  have he : c*(x/c) = x := mul_div_cancel₀ _ hc₀.ne'
  have hl := div_pos hx.1 hc₀
  have hV : 0 < V (n+1) c (x/c) := V_pos_of_deficit_lt_dim hc hl (by rw [he]; exact hx.2)
  obtain ⟨k,hk,hpara,hwin⟩ := exists_maximizing_candidate hc hl hV
  let y := c*((k : ℝ)+x/c)/((n+1 : ℕ) : ℝ)
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [y]; positivity,(div_lt_one hd).mpr hpara⟩
  let p : I := ⟨y,hy.1.le,hy.2.le⟩
  have hm : ((n+1 : ℕ) : ℝ)*y = (c*(k : ℝ))+x := by
    dsimp only [y]
    rw [mul_div_cancel₀ _ hd.ne',mul_add,he]
  have hm' : (k : ℝ) < ((n+1 : ℕ) : ℝ)*p := by
    change (k : ℝ) < ((n+1 : ℕ) : ℝ)*y
    rw [hm]
    have h := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)
    linarith only [h,hx.1]
  obtain ⟨m,μ,hM,hP⟩ := exists_independent_split_binomial (show k ≤ n by omega) p hy hm'
  refine ⟨m,μ,k,⟨Nat.cast_nonneg _,Nat.cast_le.mpr (by omega)⟩,?_ ,?_⟩
  · rw [hM,show ((n+1 : ℕ) : ℝ)*(p : ℝ) = c*k+x from hm]
    linarith
  · rw [← hwin]
    exact hP

end Chord
