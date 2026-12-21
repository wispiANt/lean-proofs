module

public import TreeSwitchZero.FormsFaithful
public import TreeSwitchZero.GeometryBasis
public import TreeSwitchZero.GenericChoice
public import TreeSwitchZero.BasisRatio

@[expose] public section


/-! Wu–Yang §§3–4 for the actual paired matrix. Parameters for a row
and a coordinate stay distinct even when their linear forms coincide.
Delete one reference direction in the projective logarithmic chart. -/

namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Substitution
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Label (I : Type) := Col I ⊕ I
abbrev Directions (r : Col I) := {i : Col I // i ≠ r}

def arrangement (A : Paired I) : Label I → Pol (Col I) := Sum.elim X (row A)

variable (A : Paired I)

omit [DecidableEq I] in
lemma arrangement_lin (i : Label I) : arrangement A i ∈ Lin (Col I) ℝ := by
  cases i with
  | inl j => exact Submodule.subset_span (Set.mem_range_self j)
  | inr k =>
    change (∑ j, algebraMap ℝ (Pol (Col I)) (A k j) * X j) ∈ _
    apply Submodule.sum_mem
    intro j _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

lemma arrangement_ne (ha : ∀ i b, A i (i,b) ≠ 0) (i : Label I) : arrangement A i ≠ 0 := by
  cases i with
  | inl j => exact X_ne_zero _
  | inr k => exact row_ne A k _ (ha k false)

omit [DecidableEq I] in
lemma arrangement_spans :
    Lin (Col I) ℝ ≤ Submodule.span ℝ (arrangement A '' (univ : Finset (Label I))) := by
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨Sum.inl j, mem_univ _, rfl⟩

def pairedCoordinates (r : Col I) (q : Pol (Col I)) :
    Coordinates (symbol (Subtype.val : Directions r → Col I) univ (twist (arrangement A) q)) :=
  (twist_dual (a := arrangement A) (s := univ) (u := fun j : Directions r => Sum.inl j.val)
    (r := Sum.inl r) (k := r) q Subtype.val_injective (mem_univ _) (fun _ => mem_univ _)
    rfl (fun _ => rfl) (fun j => Ne.symm j.property)).coordinates

def pairedChart (ha : ∀ i b, A i (i,b) ≠ 0) (r : Col I) {q : Pol (Col I)}
    (hq : Generic (Lin (Col I) ℝ) univ (arrangement A) q) :
    Chart (Subtype.val : Directions r → Col I) univ (twist (arrangement A) q) := by
  have h := exists_numerator (fun i _ => arrangement_lin A i)
    (fun i _ => arrangement_ne A ha i) (arrangement_spans A)
  exact chart (arrangement_lin A) hq (pairedCoordinates A r q) h.choose_spec.1 h.choose_spec.2

theorem paired_exists (ha : ∀ i b, A i (i,b) ≠ 0) (r : Col I) :
    ∃ q, Generic (Lin (Col I) ℝ) univ (arrangement A) q ∧
      Nonempty (Chart (Subtype.val : Directions r → Col I) univ (twist (arrangement A) q)) := by
  obtain ⟨q,hq⟩ := generic_exists (Lin (Col I) ℝ) univ (arrangement A)
  exact ⟨q,hq,⟨pairedChart A ha r hq⟩⟩

end
end TreeSwitchZero.Residue.Forms
