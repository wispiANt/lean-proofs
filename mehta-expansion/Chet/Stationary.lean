module

public import Chet.Trace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Chet
open Matrix Finset
noncomputable section

variable {m : ℕ} {h : ℕ → ℝ}

theorem reflected (i j : Fin (m+1)) :
    matrix m h i j = matrix m h j.rev i.rev := by
  simp only [matrix,fill,Matrix.of_apply,Fin.val_rev]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem columns (rows : ∀ i : Fin (m+1), i.val < m → ∑ j, matrix m h i j = 1)
    (j : Fin (m+1)) : ∑ i, matrix m h i j = 1 := by
  by_cases hj : j.val = 0
  · simp only [matrix,fill,Matrix.of_apply,hj,ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i=m then corner m h else border h i),
      sum_range_succ, ite_eq_left rfl]
    rw [sum_congr rfl (g:=border h) (fun i hi => ite_eq_right (mem_range.mp hi).ne)]
    unfold corner
    ring
  · have e := Equiv.sum_comp (Fin.revPerm (n:=m+1)) (fun i => matrix m h j.rev i)
    exact (sum_congr rfl (fun i _ => reflected i j)).trans
      (e.trans (rows j.rev (by rw [Fin.val_rev]; omega)))

theorem trace_one {M : Square m} {r c : ℝ}
    (b : Band M 1 r) (hr : 0 < r) (col : ∀ j, ∑ i, M i j = 1)
    (uniform : ∀ j, (M^m) 0 j = c) {k : ℕ} (hk : 0 < k) :
    trace (M^k) = 1 := by
  let P : Square m := Matrix.of fun i j => (M^i.val) 0 j
  have hp : P.IsLowerTriangular := by
    intro i j lt
    change i.val < j.val at lt
    exact ((b.pow i.val) 0 j).1 (by simp [lt])
  have hu : IsUnit P.det := by
    rw [det_of_isLowerTriangular P hp,isUnit_iff_ne_zero]
    apply prod_ne_zero_iff.mpr
    intro i _
    change (M^i.val) 0 i ≠ 0
    rw [((b.pow i.val) 0 i).2 (by simp)]
    exact pow_ne_zero _ hr.ne'
  have fixed (t : ℕ) (j : Fin (m+1)) : (M^(m+t)) 0 j = c := by
    induction t generalizing j with
    | zero => exact uniform j
    | succ t ih =>
      rw [← Nat.add_assoc,pow_succ,Matrix.mul_apply]
      simp_rw [ih]
      rw [← mul_sum, col,mul_one]
  let f (i : Fin (m+1)) : Fin (m+1) := ⟨min (i.val+k) m,by omega⟩
  let T : Square m := Matrix.of fun i j => if f i = j then 1 else 0
  have eq : P*M^k = T*P := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [P,T,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    rw [← Matrix.mul_apply,← pow_add]
    dsimp [f]
    rcases le_total (i.val+k) m with lt|lt
    · rw [min_eq_left lt]
    · rw [min_eq_right lt,uniform,show i.val+k = m+(i.val+k-m) by omega,fixed]
  calc
    trace (M^k) = trace (P⁻¹*(P*M^k)) := by rw [← Matrix.mul_assoc,nonsing_inv_mul P hu,one_mul]
    _ = trace T := by rw [eq,trace_mul_comm,Matrix.mul_assoc,mul_nonsing_inv P hu,mul_one]
    _ = 1 := by
      unfold trace
      rw [sum_eq_single (Fin.last m)]
      · have e : f (Fin.last m) = Fin.last m := by ext; simp [f]
        simp [T,e]
      · intro i _ ne
        have e : f i ≠ i := by
          intro h
          have := congrArg Fin.val h
          dsimp [f] at this
          have : i.val ≠ m := fun g => ne (Fin.ext g)
          omega
        simp [T,e]
      · simp

end
end Chet
