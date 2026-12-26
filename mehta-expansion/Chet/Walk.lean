module

public import Chet.SeriesBridge
public import Chet.Trace

@[expose] public section

namespace Chet
noncomputable section
open Finset PowerSeries

variable {m : ℕ} {r : ℝ} {H A : Series}

def tailRow (v : Fin (m+1) → ℝ) (s : ℕ) : ℝ :=
  ∑ j, if s ≤ j.val then v j else 0

theorem tail_diff (v : Fin (m+1) → ℝ) (j : Fin (m+1)) :
    tailRow v j.val = v j + tailRow v (j.val+1) := by
  unfold tailRow
  have e (i : Fin (m+1)) : (if j.val ≤ i.val then v i else 0) =
      (if i = j then v i else 0) + (if j.val+1 ≤ i.val then v i else 0) := by
    split_ifs <;> first | omega | ring
  simp_rw [e,sum_add_distrib]
  simp

theorem tail_high (v : Fin (m+1) → ℝ) (s : ℕ) (hs : m < s) : tailRow v s = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right (by omega)

theorem tail_row_exact (h : ℕ → ℝ) (i : Fin (m+1)) (hi : i.val < m)
    (s : ℕ) (hs : s ≤ i.val) :
    tailRow (matrix m h i) (s+1) = ∑ j ∈ range (i.val-s+1), h j := by
  have z (u : ℕ) (hu : i.val < u) : tailRow (matrix m h i) (u+1) = 0 := by
    apply sum_eq_zero
    intro j _
    split_ifs with e
    · exact (band_matrix m h i j).1 (by omega)
    rfl
  induction hs using Nat.decreasingInduction with
  | self =>
    let j : Fin (m+1) := ⟨i.val+1,by omega⟩
    have d := tail_diff (matrix m h i) j
    rw [show j.val = i.val+1 from rfl,z (i.val+1) (by omega),
      (band_matrix m h i j).2 rfl,pow_one,add_zero] at d
    simpa using d
  | of_succ s hs ih =>
    let j : Fin (m+1) := ⟨s+1,by omega⟩
    have d := tail_diff (matrix m h i) j
    rw [show j.val = s+1 from rfl,ih] at d
    have e : matrix m h i j = h (i.val-s) := by
      simp only [matrix,fill,Matrix.of_apply,show j.val = s+1 from rfl,
        ite_eq_right (by omega : s+1 ≠ 0),ite_eq_right hi.ne,ite_eq_left (by omega : s+1 ≤ i.val+1)]
      congr 1
      omega
    rw [d,e,show i.val-(s+1)+1 = i.val-s by omega,sum_range_succ,add_comm]

theorem row_sum_lt (h : ℕ → ℝ) (i : Fin (m+1)) (hi : i.val < m) :
    ∑ j, matrix m h i j = 1 := by
  have d := tail_diff (matrix m h i) 0
  rw [Fin.val_zero,tail_row_exact h i hi 0 (by omega),Nat.sub_zero] at d
  have e : matrix m h i 0 = 1 - ∑ j ∈ range (i.val+1), h j := by
    simp [matrix,fill,hi.ne,border]
  rw [e,sub_add_cancel] at d
  simpa [tailRow] using d

theorem tail_row_cut (h : ℕ → ℝ) (i : Fin (m+1)) {s t : ℕ}
    (hi : i.val ≤ t) (ht : t < m) :
    tailRow (matrix m h i) (s+1) =
      ∑ j ∈ range (t-s+1), if s+j ≤ i.val then h j else 0 := by
  by_cases hs : s ≤ i.val
  · rw [tail_row_exact h i (by omega) s hs]
    have e : range (i.val-s+1) ⊆ range (t-s+1) :=
      range_mono (by omega)
    rw [← sum_subset e (fun j _ hj => ite_eq_right (by simp at hj; omega))]
    exact sum_congr rfl fun j hj => (ite_eq_left (by simp at hj; omega)).symm
  · apply Eq.trans _ (sum_eq_zero fun _ _ => ite_eq_right (by omega)).symm
    apply sum_eq_zero
    intro j _
    split_ifs
    · exact (band_matrix m h i j).1 (by omega)
    rfl

theorem tail_mul (B C : Square m) (s : ℕ) :
    tailRow ((B*C) 0) s = ∑ i, B 0 i * tailRow (C i) s := by
  unfold tailRow
  simp only [Matrix.mul_apply,mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j =>
    B 0 i * (if s ≤ j.val then C i j else 0))]
  apply sum_congr rfl
  intro j _
  by_cases e : s ≤ j.val <;> simp [e]

theorem tail_step (h : ℕ → ℝ) {t : ℕ} (ht : t < m) (s : ℕ) :
    tailRow ((matrix m h ^ (t+1)) 0) (s+1) =
      ∑ j ∈ range (t-s+1), h j * tailRow ((matrix m h ^ t) 0) (s+j) := by
  rw [pow_succ,tail_mul]
  unfold tailRow
  simp only [mul_sum]
  rw [sum_comm (s := range (t-s+1))]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val ≤ t
  · have e := tail_row_cut h i (s := s) hi ht
    unfold tailRow at e
    rw [← mul_sum,e,mul_sum]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  · have z := ((band_matrix m h).pow t 0 i).1 (by rw [Fin.val_zero]; omega)
    simp [z]

theorem cumulative (h0 : coeff 0 A = 1) (hA : H*A = H-D H + A*X)
    {t : ℕ} (ht : t ≤ m) :
    ∀ s ≤ t, tailRow ((matrix m (fun i => coeff i H) ^ t) 0) s =
      coeff (t-s) (H^t*A) := by
  let h := fun i => coeff i H
  induction t with
  | zero =>
    intro s hs
    have e : s = 0 := by omega
    subst s
    rw [Nat.sub_zero,diagonal h0 hA]
    simp [tailRow,Matrix.one_apply]
  | succ t ih =>
    rintro (_|s) hs
    · rw [Nat.sub_zero,diagonal h0 hA,pow_succ,tail_mul]
      have e := ih (by omega) 0 (by omega)
      rw [Nat.sub_zero,diagonal h0 hA] at e
      rw [← e]
      change (∑ i, (matrix m h ^ t) 0 i * tailRow (matrix m h i) 0) =
        ∑ i, if 0 ≤ i.val then (matrix m h ^ t) 0 i else 0
      apply sum_congr rfl
      intro i _
      rw [ite_eq_left (Nat.zero_le _)]
      by_cases hi : i.val < m
      · simp [tailRow,row_sum_lt h i hi]
      · rw [((band_matrix m h).pow t 0 i).1 (by rw [Fin.val_zero]; omega),zero_mul]
    · rw [tail_step _ (by omega),Nat.succ_sub_succ_eq_sub,pow_succ',mul_assoc,convolution]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [ih (by omega) (s+j) (by omega),Nat.sub_add_eq]

theorem uniform_first (w : SeriesWitness m r H A) (j : Fin (m+1)) :
    (matrix m (fun i => coeff i H) ^ m) 0 j = r^m := by
  obtain ⟨_,h0,hA,v,_⟩ := w
  let h := fun i => coeff i H
  have e (s : ℕ) (hs : s ≤ m+1) :
      tailRow ((matrix m h ^ m) 0) s = r^m * ((m:ℝ)+1-s) := by
    by_cases l : s ≤ m
    · unfold h
      rw [cumulative h0 hA le_rfl s l,v _ (by omega),coeff_C_mul,weight,coeff_mk,Nat.cast_sub l]
      ring
    · rw [tail_high _ _ (by omega),show s=m+1 by omega,Nat.cast_add_one,sub_self,mul_zero]
  have d := tail_diff ((matrix m h ^ m) 0) j
  rw [e _ (by omega),e _ (by omega),Nat.cast_add_one] at d
  change (matrix m h ^ m) 0 j = _
  linarith

end
end Chet
