module

public import Chet.Construction

@[expose] public section

namespace Chet
open Finset Matrix
noncomputable section

variable {m k p q : ℕ} {A B : Square m} {r : ℝ} {h : ℕ → ℝ}

/-- The top nonzero diagonal after p steps. -/
def Band (A : Square m) (p : ℕ) (r : ℝ) : Prop :=
  ∀ i j, (i.val+p < j.val → A i j = 0) ∧ (i.val+p = j.val → A i j = r^p)

theorem Band.mul (a : Band A p r) (b : Band B q r) : Band (A*B) (p+q) r := by
  intro i j
  rw [Matrix.mul_apply]
  constructor
  · intro e
    apply sum_eq_zero
    intro l _
    rcases lt_or_ge (i.val+p) l.val with f|f
    · rw [(a i l).1 f, zero_mul]
    · rw [(b l j).1 (by omega), mul_zero]
  · intro e
    let l : Fin (m+1) := ⟨i.val+p,by omega⟩
    rw [sum_eq_single l,(a i l).2 rfl,(b l j).2 (by dsimp [l]; omega),pow_add]
    · intro x _ ne
      have nx : x.val ≠ i.val+p := fun f => ne (Fin.ext f)
      rcases lt_or_ge (i.val+p) x.val with f|f
      · rw [(a i x).1 f,zero_mul]
      · rw [(b x j).1 (by omega),mul_zero]
    · simp

theorem Band.pow (a : Band A 1 r) (t : ℕ) : Band (A^t) t r := by
  induction t with
  | zero =>
    intro i j
    simp only [pow_zero,Matrix.one_apply,add_zero]
    constructor
    · intro lt
      exact ite_eq_right (by omega)
    · intro e
      exact ite_eq_left (Fin.ext e)
  | succ t ih =>
    rw [pow_succ]
    exact ih.mul a

theorem band_matrix (m : ℕ) (h : ℕ → ℝ) : Band (matrix m h) 1 (h 0) := by
  intro i j
  simp only [matrix,fill,Matrix.of_apply,pow_one]
  constructor
  · intro lt
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  · intro e
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),e,Nat.sub_self]

theorem band_trunc (m : ℕ) (h : ℕ → ℝ) (hk : 0 < k) :
    Band (truncation m k h) 1 (h 0) := by
  intro i j
  simp only [truncation,fill,Matrix.of_apply,pow_one]
  constructor
  · intro lt
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  · intro e
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),e,Nat.sub_self,ite_eq_left hk]

theorem correctionTerm (hk : 0 < k) (hm : k < m) (b : Band B (k-1) (h 0)) :
    trace ((matrix m h - truncation m k h)*B) =
      ((m:ℝ)-k)*h k*(h 0)^(k-1) := by
  have term (i j : Fin (m+1)) :
      (matrix m h - truncation m k h) i j * B j i =
      if k ≤ i.val ∧ i.val < m ∧ j.val = i.val+1-k then h k*(h 0)^(k-1) else 0 := by
    rw [Matrix.sub_apply]
    by_cases lo : j.val+(k-1) < i.val
    · rw [(b j i).1 lo,mul_zero,ite_eq_right (by omega)]
    by_cases e : k ≤ i.val ∧ i.val < m ∧ j.val = i.val+1-k
    · rw [ite_eq_left e,(b j i).2 (by omega)]
      simp only [matrix,truncation,fill,Matrix.of_apply,ite_eq_right (show j.val ≠ 0 by omega),
        ite_eq_right (show i.val ≠ m by omega),ite_eq_left (show j.val ≤ i.val+1 by omega),
        show i.val+1-j.val = k by omega,lt_self_iff_false,ite_false,sub_zero]
    rw [ite_eq_right e]
    suffices matrix m h i j = truncation m k h i j by rw [this,sub_self,zero_mul]
    simp only [matrix,truncation,fill,Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  unfold trace
  simp only [diag_apply,Matrix.mul_apply,term]
  let c := h k*(h 0)^(k-1)
  have row (i : Fin (m+1)) : (∑ j : Fin (m+1),
      if k ≤ i.val ∧ i.val < m ∧ j.val = i.val+1-k then c else 0) =
      if k ≤ i.val ∧ i.val < m then c else 0 := by
    by_cases hi : k ≤ i.val ∧ i.val < m
    · let j : Fin (m+1) := ⟨i.val+1-k,by omega⟩
      simp only [hi.1,hi.2,true_and,ite_true]
      change (∑ x : Fin (m+1), if x.val = j.val then c else 0) = c
      simp [← Fin.ext_iff]
    · apply Eq.trans (sum_eq_zero fun j _ => ite_eq_right (by omega))
      rw [ite_eq_right hi]
  rw [sum_congr rfl (fun i _ => row i)]
  rw [Fin.sum_univ_eq_sum_range (fun i => if k ≤ i ∧ i < m then c else 0),
    sum_range_succ, ite_eq_right (by omega),add_zero]
  conv_lhs => arg 1; rw [show m = k+(m-k) by omega]
  rw [sum_range_add]
  rw [sum_eq_zero (fun i hi => ite_eq_right (by simp at hi; omega)), zero_add]
  rw [sum_congr rfl (g:=fun _ => c) (fun i hi => ite_eq_left (by simp at hi; omega))]
  simp [c,Nat.cast_sub hm.le]
  ring

theorem traceCorrection (hk : 0 < k) (hm : k < m) (h : ℕ → ℝ) :
    trace (matrix m h ^ k) - trace (truncation m k h ^ k) =
      k * ((m:ℝ)-k) * h 0 ^ (k-1) * h k := by
  let M := matrix m h
  let T := truncation m k h
  let c := ((m:ℝ)-k)*h k*h 0^(k-1)
  have aux (p q : ℕ) (e : p+q=k) :
      trace (M^p*T^q) - trace (T^k) = (p:ℝ)*c := by
    induction p generalizing q with
    | zero => simp [show q=k by omega]
    | succ p ih =>
      have b := ((band_trunc m h hk).pow q).mul ((band_matrix m h).pow p)
      rw [show q+p=k-1 by omega] at b
      have f : trace ((M-T)*(T^q*M^p)) = c := correctionTerm hk hm b
      rw [← Matrix.mul_assoc,trace_mul_cycle, Matrix.mul_assoc, sub_mul,
        ← pow_succ',mul_sub,← Matrix.mul_assoc,← pow_succ,trace_sub] at f
      rw [Nat.cast_succ]
      linarith only [f, ih (q+1) (by omega)]
  have z := aux k 0 (by omega)
  rw [pow_zero,mul_one] at z
  rw [show trace (matrix m h ^ k) - trace (truncation m k h ^ k) = (k:ℝ)*c from z]
  unfold c
  ring

end
end Chet
