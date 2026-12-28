module

public import FixedProof.Close.GaussAux
public import FixedProof.Close.Prob

@[expose] public section

/-!
# Theorem 16: the direction `a`

If `A` is close to the half space `{0 < ⟪a, ·⟫}` and the translates of `A` by `±v` have measure at most `1/2`, then
`⟪a, v⟫` is small. A translate of `A` is close to the same half space. For a Gaussian set of a shifted family the
coordinates of `a` increase and have sum zero.
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LastClose

open HalfBound (Phi Phi_neg Phi_zero)

variable {n : ℕ}

lemma exp_half_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : rexp (v ^ 2 / 2) ≤ 2 := by
  have h2 : rexp (v ^ 2 / 2) ≤ rexp (1 / 2) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : rexp (1 / 2 : ℝ) * rexp (1 / 2 : ℝ) = rexp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

/-- a translate of a set of measure at most `q²` -/
lemma shift_small {S : Set (Eucl n)} (hS : MeasurableSet S) {q : ℝ} (hq : 0 ≤ q)
    (h : (stdGaussian (Eucl n)).real S ≤ q ^ 2) {v : Eucl n} (hv : ‖v‖ ≤ 1) :
    (stdGaussian (Eucl n)).real {y | y + v ∈ S} ≤ 2 * q := by
  have h1 := stdGaussian_real_add_le hS (-v)
  have h2 : (fun y => y + -v) '' S = {y | y + v ∈ S} := by
    ext g; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · exact fun hg => ⟨g + v, hg, by simp⟩
  rw [h2, norm_neg] at h1
  refine h1.trans ?_
  have h3 : √((stdGaussian (Eucl n)).real S) ≤ q := Real.sqrt_le_iff.2 ⟨hq, h⟩
  have h4 := mul_le_mul h3 (exp_half_le (norm_nonneg v) hv) (Real.exp_pos _).le hq
  linarith

lemma dir_one {A : Set (Eucl n)} (hA : MeasurableSet A) {a : Eucl n} (ha : ‖a‖ = 1) {q : ℝ} (hq : 0 ≤ q)
    (h : (stdGaussian (Eucl n)).real (symmDiff A {g | 0 < ⟪a, g⟫}) ≤ q ^ 2) {v : Eucl n} (hv : ‖v‖ ≤ 1)
    (h1 : (stdGaussian (Eucl n)).real {y | y + v ∈ A} ≤ 1 / 2) : Phi ⟪a, v⟫ ≤ 1 / 2 + 2 * q := by
  have h2 := shift_small (hA.symmDiff (isOpen_half a 0).measurableSet) hq h hv
  have h3 : {y : Eucl n | -⟪a, v⟫ < ⟪a, y⟫} ⊆ {y | y + v ∈ A} ∪ {y | y + v ∈ symmDiff A {g | 0 < ⟪a, g⟫}} := by
    intro y hy
    by_cases hA' : y + v ∈ A
    · exact Or.inl hA'
    · refine Or.inr (Or.inr ⟨?_, hA'⟩)
      change 0 < ⟪a, y + v⟫
      rw [inner_add_right]; linarith [show -⟪a, v⟫ < ⟪a, y⟫ from hy]
  have h4 := (measureReal_mono (μ := stdGaussian (Eucl n)) h3).trans (measureReal_union_le _ _)
  rw [stdGaussian_real_inner_Ioi ha, Phi_neg] at h4
  linarith

/-- the coordinates of `a` are small -/
lemma dir_small {A : Set (Eucl n)} (hA : MeasurableSet A) {a : Eucl n} (ha : ‖a‖ = 1) {q : ℝ} (hq : 0 ≤ q)
    (hq1 : 10 * q < 1) (h : (stdGaussian (Eucl n)).real (symmDiff A {g | 0 < ⟪a, g⟫}) ≤ q ^ 2) {v : Eucl n}
    (hv : ‖v‖ ≤ 1) (h1 : (stdGaussian (Eucl n)).real {y | y + v ∈ A} ≤ 1 / 2)
    (h2 : (stdGaussian (Eucl n)).real {y | y + -v ∈ A} ≤ 1 / 2) : |⟪a, v⟫| ≤ 10 * q := by
  have h3 : Phi |⟪a, v⟫| ≤ 1 / 2 + 2 * q := by
    rcases abs_cases ⟪a, v⟫ with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4]
    · exact dir_one hA ha hq h hv h1
    · rw [← inner_neg_right]; exact dir_one hA ha hq h (by rwa [norm_neg]) h2
  have h4 := Phi_sub_half_ge (abs_nonneg ⟪a, v⟫)
  have h5 : min |⟪a, v⟫| 1 ≤ 10 * q := by linarith
  rcases min_le_iff.1 h5 with h6 | h6
  · exact h6
  · linarith

/-- the half space `{0 < ⟪a, ·⟫}` and a translate -/
lemma half_shift {a : Eucl n} (ha : ‖a‖ = 1) (b : ℝ) :
    (stdGaussian (Eucl n)).real (symmDiff {g | b < ⟪a, g⟫} {g | 0 < ⟪a, g⟫}) ≤ |b| := by
  have hsub : symmDiff {g : Eucl n | b < ⟪a, g⟫} {g | 0 < ⟪a, g⟫} ⊆
      {g | ⟪a, g⟫ ≤ max b 0} \ {g | ⟪a, g⟫ ≤ min b 0} := by
    rintro g (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h1' : b < ⟪a, g⟫ := h1
      have h2' : ⟪a, g⟫ ≤ 0 := not_lt.1 h2
      exact ⟨le_max_of_le_right h2', not_le.2 ((min_le_left _ _).trans_lt h1')⟩
    · have h1' : 0 < ⟪a, g⟫ := h1
      have h2' : ⟪a, g⟫ ≤ b := not_lt.1 h2
      exact ⟨le_max_of_le_left h2', not_le.2 ((min_le_right _ _).trans_lt h1')⟩
  have hsub2 : {g : Eucl n | ⟪a, g⟫ ≤ min b 0} ⊆ {g | ⟪a, g⟫ ≤ max b 0} := fun g hg =>
    le_trans (show ⟪a, g⟫ ≤ min b 0 from hg) min_le_max
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_sdiff hsub2 (isClosed_half a _).measurableSet, stdGaussian_real_inner_Iic ha,
    stdGaussian_real_inner_Iic ha]
  refine (le_abs_self _).trans (abs_Phi_sub_le.trans ?_)
  have : |max b 0 - min b 0| = |b| := by rcases le_total b 0 with h | h <;> simp [h]
  rw [this]; linarith [abs_nonneg b]

/-- back to the unshifted set -/
lemma dir_back {G : Set (Eucl n)} (hG : IsClosed G) {a h : Eucl n} (ha : ‖a‖ = 1) (hh : ‖h‖ ≤ 1) {q : ℝ} (hq : 0 ≤ q)
    (h1 : (stdGaussian (Eucl n)).real (symmDiff {y | y + h ∈ G} {g | 0 < ⟪a, g⟫}) ≤ q ^ 2) :
    (stdGaussian (Eucl n)).real (symmDiff G {g | 0 < ⟪a, g⟫}) ≤ 2 * q + ‖h‖ := by
  have hA : MeasurableSet {y : Eucl n | y + h ∈ G} :=
    (hG.preimage (continuous_id.add continuous_const)).measurableSet
  have h2 := shift_small (hA.symmDiff (isOpen_half a 0).measurableSet) hq h1 (v := -h) (by rwa [norm_neg])
  have h3 : {y | y + -h ∈ symmDiff {y : Eucl n | y + h ∈ G} {g | 0 < ⟪a, g⟫}} =
      symmDiff G {g | ⟪a, h⟫ < ⟪a, g⟫} := by
    ext y; simp [Set.mem_symmDiff, inner_add_right]
  rw [h3] at h2
  have h4 := (measureReal_mono (μ := stdGaussian (Eucl n)) (symmDiff_triangle G {g | ⟪a, h⟫ < ⟪a, g⟫}
    {g | 0 < ⟪a, g⟫})).trans (measureReal_union_le _ _)
  have h5 := half_shift ha ⟪a, h⟫
  have h6 := abs_real_inner_le_norm a h
  rw [ha, one_mul] at h6
  linarith

section order
variable {r : ℕ}

/-- the direction clause of the stability theorem for the shifted Gaussian set -/
lemma dir_order (x : Last.Data r) {F : Finset (Finset (Fin x.n))} {e : ℕ → ℝ} {a h : Eucl x.n}
    (H : ∀ v : Eucl x.n, (∀ y ∈ {y | y + h ∈ gaussSet x F e}, ∀ s : ℝ, 0 ≤ s → y + s • v ∈ {y | y + h ∈ gaussSet x F e}) →
      0 ≤ ⟪a, v⟫) : (Monotone fun i => a i) ∧ ∑ i, a i = 0 := by
  have key : ∀ v : Eucl x.n, (∀ j : ℕ, 1 ≤ j → j < x.n → ⟪prefVec x.n j, v⟫ ≤ 0) → 0 ≤ ⟪a, v⟫ := fun v hv =>
    H v fun y hy s hs => by
      change y + s • v + h ∈ gaussSet x F e
      rw [add_right_comm]; exact gaussSet_inv_of_nonpos x F e hv hy hs
  constructor
  · have hstep : ∀ i : ℕ, ∀ hi : i + 1 < x.n, a ⟨i, by omega⟩ ≤ a ⟨i + 1, hi⟩ := fun i hi => by
      have h1 := key (basisVec x.n ⟨i + 1, hi⟩ - basisVec x.n ⟨i, by omega⟩) fun j _ _ =>
        inner_prefVec_swap_le ⟨i, by omega⟩ hi
      rw [inner_sub_right, inner_basisVec, inner_basisVec] at h1
      linarith
    have h2 : ∀ k i : ℕ, ∀ hk : i + k < x.n, a ⟨i, by omega⟩ ≤ a ⟨i + k, hk⟩ := by
      intro k
      induction k with
      | zero => intro i hk; exact le_rfl
      | succ k ih => intro i hk; exact (ih i (by omega)).trans (hstep (i + k) (by omega))
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    have h3 := h2 (j.val - i.val) i.val (by omega)
    have h4 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin x.n) = j := Fin.ext (by simp; omega)
    rwa [h4] at h3
  · let o : Eucl x.n := (WithLp.equiv 2 (Fin x.n → ℝ)).symm fun _ => (1 : ℝ)
    have ho : ∀ v : Eucl x.n, ⟪v, o⟫ = ∑ i, v i := fun v => by
      rw [inner_eucl]; exact Finset.sum_congr rfl fun i _ => mul_one _
    have h0 : ∀ j : ℕ, 1 ≤ j → j < x.n → ⟪prefVec x.n j, o⟫ = 0 := fun j _ hj => by rw [ho, sum_prefVec hj.le]
    have h1 := key o fun j h1 h2 => (h0 j h1 h2).le
    have h2 := key (-o) fun j h1 h2 => by rw [inner_neg_right, h0 j h1 h2, neg_zero]
    rw [inner_neg_right] at h2
    rw [← ho]; linarith
end order

end LastClose
