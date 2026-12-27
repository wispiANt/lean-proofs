module

public import Four.DerivSand
public import Four.Positive

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
local notation "M" => Mat d ℂ

lemma coeff_symm (a b c : Fin n) : coefficient a b c = coefficient c b a := by
  simp only [coefficient,remainder,pairs,add_comm c a,eq_comm (a := c) (b := a),
    and_comm (a := interior b c)]
  ring

lemma cubic_herm {X : Fin n → M} (h : ∀ i, 0 ≤ X i) :
    (cubicForm X).IsHermitian := by
  change (cubicForm X)ᴴ = _
  simp only [cubicForm,conjTranspose_sum,conjTranspose_smul,star_trivial,conjTranspose_mul,
    herm (h _),Matrix.mul_assoc]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by rw [coeff_symm]

def insertGram (L : ℕ → M) (Y : M) (i j : ℕ) := tr ((L i)ᴴ * Y * L j)

lemma tr_star (X : M) : tr Xᴴ = tr X := by simp [tr,trace_conjTranspose]

lemma insert_symm (L : ℕ → M) {Y : M} (hy : 0 ≤ Y) :
    Deriv.Symm (insertGram L Y) := by
  intro i j
  unfold insertGram
  rw [← tr_star,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    herm hy,Matrix.mul_assoc]

lemma insert_pos (L : ℕ → M) {Y : M} (hy : 0 ≤ Y) (m : ℕ) :
    Deriv.PSD m (insertGram L Y) := by
  intro f
  have a := tr_nn (hy.posSemidef.conjTranspose_mul_mul_same (∑ i ∈ range m, f i • L i)).nonneg
  have ts (t : Finset ℕ) (F : ℕ → M) : tr (∑ i ∈ t, F i) = ∑ i ∈ t, tr (F i) := by
    simp [tr,trace_sum]
  rw [conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul,ts] at a
  simp only [Matrix.mul_sum,ts,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,tr_smul] at a
  apply le_of_le_of_eq a
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold insertGram; ring

lemma le_one_of_test {X : M} (h : X.IsHermitian)
    (t : ∀ P : M, tr (Pᴴ * X * P) ≤ tr (Pᴴ * 1 * P)) : X ≤ 1 := by
  have g : (1-X).IsHermitian := by rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.eq]
  apply sub_nonneg.mp
  apply PosSemidef.nonneg
  apply g.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let P := cut g {i}
  have p : Proj P := cut_proj g _
  have a := sub_nonneg.mpr (t P)
  rw [← tr_sub,← Matrix.sub_mul,← Matrix.mul_sub,p.adj,cyc _ P,
    ← Matrix.mul_assoc,p.sq,cut_score,sum_singleton] at a
  exact a

end
end UI4
