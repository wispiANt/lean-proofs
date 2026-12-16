module
public import Norms.Singular

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

lemma spec_sub (U : unitaryGroup d K) (f g : d → ℝ) :
    spec U f - spec U g = spec U (fun i => f i - g i) := by
  unfold spec
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  simp [diagR,Function.comp_def,← diagonal_sub]

lemma spec_const (U : unitaryGroup d K) (t : ℝ) :
    spec U (fun _ => t) = t • (1 : Mat d K) := by
  have h : diagR (fun _ : d => t) = t • (1 : Mat d K) := by
    ext i j
    by_cases e : i = j
    · subst j; simp [diagR,RCLike.real_smul_eq_coe_mul]
    · simp [diagR,diagonal_apply_ne _ e,one_apply_ne e]
  rw [spec,h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    show U.val * U.valᴴ = 1 from U.property.2]

lemma spec_le (U : unitaryGroup d K) {f g : d → ℝ} (e : ∀ i, f i ≤ g i) :
    spec U f ≤ spec U g := by
  rw [← sub_nonneg,spec_sub]
  exact spec_pos U fun i => sub_nonneg.mpr (e i)

def low (t x : ℝ) := max (t-x) 0
def high (t x : ℝ) := max (x-t) 0

structure Clip (X : Mat d K) (t : ℝ) where
  L : Mat d K
  H : Mat d K
  G : Mat d K
  lp : 0 ≤ L
  hp : 0 ≤ H
  gp : 0 ≤ G
  ll : L ≤ t • (1 : Mat d K)
  gl : G ≤ 1
  gz : t = 0 → G = 1
  xg : X*G = H
  lg : L*G = 0
  hl : H*L = 0
  split : X = t • (1 : Mat d K) - L + H

variable {X : Mat d K} {t : ℝ}
lemma make_clip (U : unitaryGroup d K) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) :
    ∃ c : Clip (spec U x) t, c.L = spec U (fun i => low t (x i)) ∧
      c.H = spec U (fun i => high t (x i)) := by
  let g := fun i => if t = 0 then (1:ℝ) else high t (x i) / x i
  refine ⟨⟨_,_,spec U g,spec_pos U (f := fun i => low t (x i)) (fun _ => le_max_right ..),
    spec_pos U (f := fun i => high t (x i)) (fun _ => le_max_right ..),
    spec_pos U ?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i
    unfold g
    split
    · exact zero_le_one
    · exact div_nonneg (le_max_right ..) (hx i)
  · rw [← spec_const U]
    exact spec_le U fun i => max_le (sub_le_self _ (hx i)) ht
  · rw [← one_smul ℝ (1 : Mat d K),← spec_const U]
    apply spec_le
    intro i
    unfold g high
    split
    · exact le_rfl
    by_cases h : x i = 0
    · simp [h]
    exact (div_le_iff₀ (lt_of_le_of_ne (hx i) (Ne.symm h))).mpr
      (by rw [one_mul]; exact max_le (sub_le_self _ ht) (hx i))
  · intro h
    simp [g,h,spec_const]
  · rw [spec_mul]
    congr 1
    funext i
    by_cases h : x i = 0
    · simp [h,high,ht]
    unfold g
    split
    · subst t; simp [high,hx i]
    · field_simp
  · rw [spec_mul,← zero_smul ℝ (1 : Mat d K),← spec_const U]
    congr 1
    funext i
    by_cases h : t ≤ x i
    · simp [low,max_eq_right (sub_nonpos.mpr h)]
    · simp [g,high,show t ≠ 0 by intro e; exact h (e.symm ▸ hx i),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  · rw [spec_mul,← zero_smul ℝ (1 : Mat d K),← spec_const U]
    congr 1
    funext i
    rcases le_total t (x i) with h|h
    · simp [low,max_eq_right (sub_nonpos.mpr h)]
    · simp [high,max_eq_right (sub_nonpos.mpr h)]
  · rw [← spec_const U,← sub_eq_iff_eq_add,spec_sub,spec_sub]
    congr 1
    funext i
    unfold high low
    grind

lemma cube_pos (h : 0 ≤ X) : 0 ≤ X^3 := by
  simpa only [herm h,pow_succ,pow_zero,Matrix.one_mul] using
    (h.posSemidef.conjTranspose_mul_mul_same X).nonneg
