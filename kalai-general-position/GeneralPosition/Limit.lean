module

public import GeneralPosition.Assignments

@[expose] public section

namespace Cascade.Degree
open Chambers Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

/-- Coverage at z plus a positive infinitesimal times x. -/
def near (J : Finset I) (M : Mat I) (z x : I → ℝ) : Prop :=
  ∀ i ∈ J, 0 < coord M i z ∨ (coord M i z = 0 ∧ 0 < coord M i x)

open Classical in
def localTerm (J : Finset I) (M : Mat I) (z x : I → ℝ) : ℝ :=
  if near J M z x then |M.det| else 0

theorem weight_at (J : Finset I) {A : K → Mat I} (hb : Balanced J A)
    {x : I → ℝ} (hx : Regular (forms A) x) (z : I → ℝ) :
    weight J A x = ∑ a, localTerm J (A a) z x := by
  classical
  obtain ⟨y,ha,hb',_⟩ := perturb (forms A) z x
  have hy : Regular (forms A) y := by
    intro i
    by_cases he : forms A i z = 0
    · exact (hb' i he (hx i)).1
    exact (ha i he).1
  rw [weight_eq J hb hx hy]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hd : (A a).det = 0
  · simp [term,localTerm,hd]
  have he : covered J (A a) y ↔ near J (A a) z x := by
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    let j : {a // (A a).det ≠ 0} × I := (⟨a,hd⟩,i)
    change 0 < forms A j y ↔ 0 < forms A j z ∨ (forms A j z = 0 ∧ 0 < forms A j x)
    by_cases hn : forms A j z = 0
    · simpa [hn] using (hb' j hn (hx j)).2.symm
    simpa [hn] using (ha j hn).2.symm
  simp only [term,localTerm,he]

theorem exists_cover (J : Finset I) {A : K → Mat I} (hb : Balanced J A)
    (a : K) (hd : (A a).det ≠ 0) (z : I → ℝ) :
    ∃ b, (A b).det ≠ 0 ∧ ∀ i ∈ J, 0 ≤ coord (A b) i z := by
  classical
  obtain ⟨x,hx⟩ := exists_regular A
  have hp := weight_pos J hb hx a hd
  rw [weight_at J hb hx z] at hp
  by_contra! h
  refine hp.ne' (Finset.sum_eq_zero fun b _ => ?_)
  by_cases hn : (A b).det = 0
  · simp [localTerm, hn]
  obtain ⟨i,hi,hlt⟩ := h b hn
  have hm : ¬ near J (A b) z x :=
    fun he => (he i hi).elim (fun h => hlt.not_gt h) (fun h => hlt.ne h.1)
  simp [localTerm,hm]

variable {R : Type} [Fintype R] [DecidableEq R]

lemma lower_coord (U : Mat I) (B : Matrix I R ℝ) (D : Mat R)
    (hd : (fromBlocks U B 0 D).det ≠ 0) (x : I ⊕ R → ℝ) (j : R) :
    coord (fromBlocks U B 0 D) (.inr j) x = coord D j (x ∘ Sum.inr) := by
  let N := fromBlocks U B 0 D
  have he : N *ᵥ (N⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  have hlow : D *ᵥ ((N⁻¹ *ᵥ x) ∘ Sum.inr) = x ∘ Sum.inr := by
    funext k
    have h := congrFun he (.inr k)
    rw [show N = fromBlocks U B 0 D by rfl, fromBlocks_mulVec, zero_mulVec, zero_add] at h
    exact h
  have hD : D.det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁] at hd
    exact right_ne_zero_of_mul hd
  rw [← hlow,coord_mul D hD]
  rfl

/-- Local contribution at a saturated block. The remaining free columns
may be empty, in which case the lower factor is simply the absolute
determinant of the reduced stack. -/
theorem saturated_term (U : Mat I) (B : Matrix I R ℝ) (D : Mat R)
    (J : Finset R) (w : I → ℝ) (hw : ∀ i, 0 < w i) (x : I ⊕ R → ℝ) :
    localTerm (Finset.univ.disjSum J) (fromBlocks U B 0 D)
      (Sum.elim (U *ᵥ w) 0) x = |U.det| * term J D (x ∘ Sum.inr) := by
  classical
  let N := fromBlocks U B 0 D
  by_cases hd : N.det = 0
  · have he : U.det = 0 ∨ D.det = 0 := by
      simpa [N,det_fromBlocks_zero₂₁] using hd
    unfold N at hd
    rcases he with h|h <;> simp [term,localTerm,hd,h]
  have he : N *ᵥ Sum.elim w (0:R → ℝ) = Sum.elim (U *ᵥ w) 0 := by
    rw [show N = fromBlocks U B 0 D by rfl,fromBlocks_mulVec]
    change Sum.elim (U *ᵥ w + B *ᵥ 0) (0 *ᵥ w + D *ᵥ 0) = _
    simp
  have hv (i) : coord N i (Sum.elim (U *ᵥ w) 0) = Sum.elim w 0 i := by
    rw [← he, coord_mul N hd]
  have hn : near (Finset.univ.disjSum J) N (Sum.elim (U *ᵥ w) 0) x ↔
      covered J D (x ∘ Sum.inr) := by
    constructor
    · intro h j hj
      have ha := h (.inr j) (Finset.inr_mem_disjSum.mpr hj)
      rw [hv] at ha
      simpa [N,lower_coord U B D hd] using ha
    · rintro h (i|j) hi
      · exact Or.inl (by rw [hv]; exact hw i)
      · exact Or.inr ⟨by rw [hv]; rfl, (lower_coord U B D hd x j).symm ▸
          (h j (Finset.inr_mem_disjSum.mp hi))⟩
  unfold N at hn
  simp only [localTerm,term,hn,det_fromBlocks_zero₂₁,abs_mul,mul_ite,mul_zero]

end
end Cascade.Degree
