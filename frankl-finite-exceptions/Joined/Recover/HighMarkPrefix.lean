module

public import Joined.Recover.GridMarksLimit
public import Joined.Recover.TypedEndPrice

@[expose] public section

open Finset

namespace Window.Recover

theorem high_mark_cut {B : ℕ} (pl pr : Fin (B^2+1) → ℝ)
    (hpl : ∀ j, 0 ≤ pl j) (hpr : ∀ j, 0 ≤ pr j) :
    ∃ J ≤ B^2, ∀ c : EndCell B, highMark (sectionCellMarks pl pr) c =
      if c.1 = false ∧ c.2.val < J then 1 else 0 := by
  classical
  let M := endMark Fin.val pl
  have hMono : Antitone M := endMark_antitone _ _ hpl
  have hExists : ∃ j : ℕ, B^2 ≤ j ∨ M j < 1/2 := ⟨B^2,Or.inl le_rfl⟩
  let J := Nat.find hExists
  have hJ : J ≤ B^2 := Nat.find_min' hExists (Or.inl le_rfl)
  refine ⟨J,hJ,?_⟩
  rintro ⟨side,c⟩
  cases side
  · simp only [sectionCellMarks,Bool.false_eq_true,if_false,highMark,Prod.fst,Prod.snd,true_and]
    by_cases hc : (c : ℕ) < J
    · have hm : ¬ (B^2 ≤ c.val ∨ M c.val < 1/2) := Nat.find_min hExists hc
      have hh := le_of_not_gt (fun h => hm (Or.inr h))
      simp only [M] at hh
      rw [ite_eq_left hh,ite_eq_left hc]
    · have hc' : J ≤ c.val := le_of_not_gt hc
      have hm : M J < 1/2 := (Nat.find_spec hExists).resolve_left (by omega)
      have hh := (hMono hc').trans_lt hm
      simp only [M] at hh
      rw [ite_eq_right (not_le_of_gt hh),ite_eq_right hc]
  · simp only [sectionCellMarks,if_true,highMark,Prod.fst,Prod.snd]
    have hm := (endMark_interval Fin.val pr hpr c.val).1
    have h : ¬ 1/2 ≤ -endMark Fin.val pr c.val := by linarith only [hm]
    rw [ite_eq_right h]
    rfl

theorem high_mark_cut_rate {r B : ℕ} (hr : 0 < r) {J : ℕ} (hJ : J ≤ B^2)
    (b : EndCell B → ℝ) (h : ∀ c, highMark b c = if c.1 = false ∧ c.2.val < J then 1 else 0) :
    (∑ c : EndCell B, (endCellRate r B c : ℝ)*highMark b c) = (endCut r B J : ℝ)/r := by
  let f (k : ℕ) := endCut r B (k+1)-endCut r B k
  have hrate (c : EndCell B) : (endCellRate r B c : ℝ) = (f c.2.val : ℝ)/r := rfl
  simp_rw [h,hrate]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.true_eq_false,false_and,true_and,if_false,mul_zero,sum_const_zero,zero_add]
  have he (c : Fin (B^2)) :
      ((f c.val : ℝ)/r)*(if c.val < J then 1 else 0) =
      if c.val < J then (f c.val : ℝ)/r else 0 := by
    split <;> simp
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun c => if c < J then (f c : ℝ)/r else 0),← sum_filter]
  have hSet : (range (B^2)).filter (· < J) = range J := by
    ext c
    simp only [mem_filter,mem_range]
    omega
  rw [hSet,← sum_div,← Nat.cast_sum,endCut_increment_sum]

theorem high_mark_cut_count {n r B J : ℕ} (hJ : J ≤ B^2) (b : EndCell B → ℝ)
    (h : ∀ c, highMark b c = if c.1 = false ∧ c.2.val < J then 1 else 0)
    (X : Row n) (q : EndCell B → Fin (4*B+1)) (hτ : rowEndType r B X = some q) :
    (∑ c : EndCell B, highMark b c*((q c).val : ℝ)) = Window.prefixCount (endCut r B J) X := by
  rw [← endPrefixCount_left,encoded_endPrefixCount false X hJ hτ]
  simp_rw [h]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.true_eq_false,false_and,true_and,if_false,zero_mul,sum_const_zero,zero_add,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  split <;> simp

end Window.Recover
