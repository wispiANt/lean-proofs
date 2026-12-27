module

public import Four.Variance

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
variable {n : ℕ} {d m K : Type*} [Fintype d] [DecidableEq d]
  [Fintype m] [DecidableEq m] [RCLike K]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

lemma gram_flip {D : Matrix m d K} (h : Dᴴ * D ≤ 1) : D * Dᴴ ≤ 1 := by
  let X := D * Dᴴ
  have v : 0 ≤ X - X * X := by
    simpa only [X,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc] using
      ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same D).nonneg
  have e : Xᴴ = X := by simp [X]
  have a := add_nonneg (posSemidef_conjTranspose_mul_self (1-X)).nonneg v
  rw [conjTranspose_sub,conjTranspose_one,e,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,sub_add_cancel] at a
  exact sub_nonneg.mp a

def CubicBound (n : ℕ) [NeZero n] (m : Type*) [Fintype m] [DecidableEq m] :=
  ∀ X : Fin n → Mat m ℂ, (∀ a, 0 ≤ X a) → (∀ a, X a ≤ 1) →
    -1 ≤ cubicForm X ∧ cubicForm X ≤ 1

theorem normalized_relative [NeZero n] (hn : 4 ≤ n)
    (h : CubicBound n (Fin n × d)) {A : Fin n → Mat d ℂ}
    (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) :
    -S A ≤ scaled A ∧ scaled A ≤ S A := by
  obtain ⟨p⟩ := cyclic_exists n
  let D := colMap A
  have e : Dᴴ * D = S A := col_gram ha
  have l := gram_flip (e.le.trans hs)
  have a : 0 ≤ D * Dᴴ := by simpa using (posSemidef_conjTranspose_mul_self Dᴴ).nonneg
  obtain ⟨lo,hi⟩ := h _ (fun i => p.twist_nonneg i a) (fun i => p.twist_le_one i l)
  rw [← p.cubic_eq hn] at lo hi
  have t := ((sub_nonneg.mpr hi).posSemidef.conjTranspose_mul_mul_same D).nonneg
  have s := ((sub_nonneg.mpr lo).posSemidef.conjTranspose_mul_mul_same D).nonneg
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,
    compress_multiplier D _ (col_coord ha),e,sub_nonneg] at t s
  exact ⟨s,t⟩

lemma reflect_pos {X : Mat d K} (h : 0 ≤ Three.cm X) : 0 ≤ X := by
  have a : X.IsHermitian := Three.cm_inj (by rw [Three.cm_adj,herm h])
  let U := a.eigenvectorUnitary
  let V := Three.cmU U
  have e : Three.cm X = spec V a.eigenvalues := by rw [← Three.cm_spec,← spectral a]
  have g := (h.posSemidef.conjTranspose_mul_mul_same V.val)
  have v : V.valᴴ * V.val = 1 := V.property.1
  rw [e,spec,← Matrix.mul_assoc,← Matrix.mul_assoc,v,Matrix.one_mul,
    Matrix.mul_assoc,v,Matrix.mul_one] at g
  rw [spectral a]
  exact spec_pos U fun i => by simpa [diagR] using g.diag_nonneg (i := i)

theorem relative_of_cubic [NeZero n] (hn : 4 ≤ n)
    (h : CubicBound n (Fin n × d)) {A : Fin n → Mat d K}
    (ha : ∀ i, 0 ≤ A i) :
    -((rate n * ‖S A‖^3) • S A) ≤ F₄ A ∧ F₄ A ≤ (rate n * ‖S A‖^3) • S A := by
  by_cases hz : S A = 0
  · have he (i) : A i = 0 := le_antisymm
      ((single_le_sum (f := A) (fun j _ => ha j) (mem_univ i)).trans hz.le) (ha i)
    simp [hz,F₄,he]
  have hp := norm_pos_iff.mpr hz
  let Y := fun i => ‖S A‖⁻¹ • A i
  have hs : S Y ≤ 1 := by
    have g := scalePos (inv_pos.mpr hp).le (sub_nonneg.mpr (le_norm (Spos ha).posSemidef.isHermitian))
    rw [smul_sub,inv_smul_smul₀ hp.ne',sub_nonneg] at g
    simpa only [Y,S,← smul_sum] using g
  have hc : S (fun i => Three.cm (Y i)) = Three.cm (S Y) := by simp [S]
  have hy : S (fun i => Three.cm (Y i)) ≤ 1 := by
    have a := Three.cm_pos (sub_nonneg.mpr hs)
    rwa [map_sub,map_one,sub_nonneg,← hc] at a
  obtain ⟨l,u⟩ := normalized_relative hn h (fun i =>
    Three.cm_pos (scalePos (inv_pos.mpr hp).le (ha i))) hy
  rw [hc,complex_scaled] at l u
  have t := mul_pos (Recht.rate_pos hn) (pow_pos hp 4)
  have lo := scalePos t.le (reflect_pos (X := scaled Y - -S Y)
    (by rw [map_sub,map_neg]; exact sub_nonneg.mpr l))
  have hi := scalePos t.le (reflect_pos (X := S Y - scaled Y)
    (by rw [map_sub]; exact sub_nonneg.mpr u))
  have e : (rate n * ‖S A‖^4) • scaled Y = F₄ A := by
    unfold scaled Y
    rw [F_scale,smul_smul,smul_smul,inv_pow,mul_assoc (rate n * _),← mul_inv, mul_inv_cancel₀ t.ne',one_smul]
  have f : (rate n * ‖S A‖^4) • S Y = (rate n * ‖S A‖^3) • S A := by
    rw [show S Y = ‖S A‖⁻¹ • S A by simp [S,Y,Finset.smul_sum],smul_smul,
      pow_succ _ 3,mul_assoc, mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  rw [smul_sub,smul_neg,e,f,sub_nonneg] at lo
  rw [smul_sub,e,f,sub_nonneg] at hi
  exact ⟨lo,hi⟩

theorem relative_seven (hn : 7 ≤ n) {A : Fin n → Mat d K} (ha : ∀ i, 0 ≤ A i) :
    -((rate n * ‖S A‖^3) • S A) ≤ F₄ A ∧ F₄ A ≤ (rate n * ‖S A‖^3) • S A := by
  let : NeZero n := ⟨by omega⟩
  exact relative_of_cubic (by omega) (fun _ x y => large_bounds hn x y) ha

end
end UI4
