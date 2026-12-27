module

public import Four.DerivVectors

@[expose] public section
open Finset Matrix Zhang Recht Recht.Two
open Recht.Three (form square)
open scoped MatrixOrder ComplexOrder
namespace UI4.Deriv
noncomputable section
variable {n : ℕ} [NeZero n] {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
local notation "M" => Mat d K
local notation "R" => Fin n → M
local notation "J" => (univ.erase (0 : Fin n))

def score (X B : R) (v : M) :=
  form (trilinear X X X) v (B 0 * v) +
  2 * form (trilinear X X B) v v +
  form (trilinear X B X) v v

lemma weighted_act {X : R} (h : ∀ i, (X i)ᴴ = X i) (Y Z : R) (v w : M) :
    weighted Y (act X v) (act Z w) = form (trilinear X Y Z) v w := by
  simp only [weighted,trilinear,act,form,conjTranspose_mul,h,Matrix.mul_sum,
    Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,tr_sum,tr_smul,Matrix.mul_assoc]

lemma fixed_sub (x y : M) : fixed n (x-y) = fixed n x - fixed n y := rfl

lemma score_gap (hn : 4 ≤ n) {X B : R} (hx : ∀ i, 0 ≤ X i) {v : M} (hv : X 0 * v = v) :
    let A := data X B v
    4 * form 1 v v - score X B v =
      C₀ A + C₁ A * param n + C₂ A * param n ^ 2 := by
  dsimp only
  have x (i) := herm (hx i)
  rw [score,← weighted_act x,← weighted_act x,← weighted_act x]
  simp only [weighted_decomp hn,av_cross]
  simp only [C₀,C₁,C₂,ddR,dzR,data,series,base,W,δ,fixed_sub,av_lsub,av_rsub,form_lsub,form_rsub,
    show ∀ (P : R) (v : M), act P v 0 = P 0 * v from fun _ _ => rfl,hv]
  simp only [av_fixed hn,ite_true,ite_false,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT]
  ring

lemma vanish (hn : 4 ≤ n) {X B : R} (hx : ∀ i, 0 ≤ X i) {v : M}
    (h : data X B v 3 0 0 = 0) (i : Fin n) (hi : i ≠ 0) : X i * v = 0 := by
  change mass n * ∑ a ∈ J, form (X a) v v = 0 at h
  have s := (mul_eq_zero.mp h).resolve_left (mass_pos hn).ne'
  have t := (sum_eq_zero_iff_of_nonneg (fun a _ => (square (hx a) v).1)).mp s
  exact (square (hx i) v).2 (t i (mem_erase.mpr ⟨hi,mem_univ i⟩))

/-- The estimate (6) for arbitrary matrix probes supported on the top eigenspace.
The translates may be any positive contractions with the given two-sided bounds. -/
theorem derivative_bound (hn : 8 ≤ n) {X B : R} (hx : ∀ i, 0 ≤ X i) (hu : ∀ i, X i ≤ 1)
    (hl : ∀ i, -X i ≤ B i) (hr : ∀ i, B i ≤ X i) {v : M} (hv : X 0 * v = v) :
    score X B v ≤ 4 * form 1 v v ∧
    (score X B v = 4 * form 1 v v → ∀ i, i ≠ 0 → X i * v = 0) := by
  have hn' : 4 ≤ n := by omega
  have h := admissible hn' hx hu hl hr hv
  obtain ⟨a,b⟩ := abstract_derivative h (z := param n) (parameter hn).1 (parameter hn).2
  have e := score_gap (B := B) hn' hx hv
  dsimp only at e
  rw [← e] at a b
  exact ⟨sub_nonneg.mp a,fun s => vanish hn' hx (b (sub_eq_zero.mpr s.symm))⟩
