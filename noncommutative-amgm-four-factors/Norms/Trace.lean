module

public import Norms.KyFan

@[expose] public section

open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}
variable {n : ℕ} {A : Fin n → Mat d K}

lemma positive_attain (h : 0 ≤ X) (hk : k ≤ Fintype.card d) :
    ∃ P : Mat d K, Proj P ∧ tr P = k ∧ tr (P * X) = ky h.posSemidef.isHermitian k := by
  let f := h.posSemidef.isHermitian.eigenvalues
  have e : (fun i => |f i|) = f := funext fun i => abs_of_nonneg (h.posSemidef.eigenvalues_nonneg i)
  refine ⟨_,cut_proj h.posSemidef.isHermitian (tops f hk),?_,?_⟩
  · rw [cut_tr,size]
  · rw [cut_score,ky,e,fan_eq _ hk]

lemma trace_one : tr (1 : Mat d K) = Fintype.card d := by simp [tr]

/-- In particular the trace norm detects equality of every input. -/
theorem trace_eq_iff (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ky (th hn ha) (Fintype.card d) = ky (bh ha) (Fintype.card d) ↔
      ∀ i j, A i = A j := by
  rw [(comparison hn ha le_rfl).2]
  constructor
  · rintro ⟨P,p,t,_,h⟩ i j
    have e : P = 1 := (sub_eq_zero.mp (tr_zero p.compl.pos (by rw [tr_sub,trace_one,t,sub_self]))).symm
    simpa [e] using (h i).trans (h j).symm
  · intro h
    obtain ⟨P,p,t,e⟩ := positive_attain (b_pos ha) le_rfl
    refine ⟨P,p,t,e,fun i => ?_⟩
    have a : S A = (n:ℝ) • A i := by
      unfold S
      rw [sum_congr rfl (fun j _ => h j i),sum_const,card_univ,Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    have b : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [a,smul_mul_assoc,avg,inv_smul_smul₀ b]
