module

public import TreeSwitchZero.ExchangeFlatStep
public import TreeSwitchZero.TopFormula
public import TreeSwitchZero.PairedSpace

@[expose] public section


/-! Evaluate the wedge scalar in a chart on a labelled list.
The order affects the real determinant but not the basis fraction. -/
namespace TreeSwitchZero.Residue.Forms.Flat
open Finset MvPolynomial Substitution Submodule
noncomputable section
variable {ι J : Type} [Fintype J]

def index (l : List ι) (hl : l.length = Fintype.card J) : J ≃ Fin l.length :=
  (Fintype.equivFin J).trans (finCongr hl.symm)

def lab (l : List ι) (hl : l.length = Fintype.card J) (i : J) := l.get (index l hl i)

lemma lab_mem (l : List ι) (hl : l.length = Fintype.card J) (i : J) : lab l hl i ∈ l :=
  List.get_mem _ _

lemma lab_onto (l : List ι) (hl : l.length = Fintype.card J) {a : ι} (ha : a ∈ l) :
    ∃ i, lab l hl i = a := by
  obtain ⟨m,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨i,rfl⟩ := (index l hl).surjective m
  exact ⟨i,rfl⟩

lemma lab_prod [DecidableEq ι] {R : Type} [CommMonoid R] (f : ι → R)
    (l : List ι) (hl : l.length = Fintype.card J) (hd : l.Nodup) :
    (∏ i, f (lab l hl i)) = ∏ a ∈ l.toFinset, f a := by
  refine prod_bij (fun i _ => lab l hl i) (fun i _ => List.mem_toFinset.mpr (lab_mem _ _ _))
    (fun i _ j _ e => (index l hl).injective (hd.injective_get e)) ?_ (fun _ _ => rfl)
  intro a ha
  obtain ⟨i,hi⟩ := lab_onto l hl (List.mem_toFinset.mp ha)
  exact ⟨i,mem_univ _,hi⟩

variable {I : Type} [Fintype I] [DecidableEq I]
    (A : Paired I) (ha : ∀ i b, A i (i,b) ≠ 0) (r : Col I) (q : Pol (Col I))
    (hq : Generic (Lin (Col I) ℝ) univ (arrangement A) q)
    (l : List (Label I)) (hl : l.length = Fintype.card (Directions r))

def entries (A : Paired I) (r : Col I) (q : Pol (Col I)) (l : List (Label I))
    (hl : l.length = Fintype.card (Directions r)) : Slot r → Pol (Col I) :=
  Sum.elim (fun _ => q) (arrangement A ∘ lab l hl)

lemma entries_range : Set.range (entries A r q l hl) = insert q (arrangement A '' {i | i ∈ l}) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl => exact Set.mem_insert _ _
    | inr i => exact Set.mem_insert_of_mem _ ⟨_,lab_mem l hl i,rfl⟩
  · rintro (rfl | ⟨a,ha,rfl⟩)
    · exact ⟨.inl (),rfl⟩
    obtain ⟨i,rfl⟩ := lab_onto l hl ha
    exact ⟨.inr i,rfl⟩

lemma matrix_eq : wedgeMatrix (fun i => twist (arrangement A) q i ∘
      (Subtype.val : Directions r → Col I)) l =
    Matrix.of fun i j : Directions r =>
      logarithm (inc (arrangement A (lab l hl i))) j.val - logarithm (inc q) j.val := by
  ext i j
  have he : (Fintype.equivFin (Directions r) i).val < l.length := by
    rw [hl]
    exact Fin.isLt _
  simp only [wedgeMatrix,Matrix.of_apply,List.getElem?_map,List.getElem?_eq_getElem he]
  rfl

omit [DecidableEq I] in
include hq in
lemma ref_ne (r : Col I) : q ≠ 0 := by
  intro hz
  have h := hq.2 ∅ (empty_subset _) (by rw [hz]; exact zero_mem _)
  exact (show (X r : Pol (Col I)) ≠ 0 from X_ne_zero r) (by simpa using h (show X r ∈ Lin (Col I) ℝ from
    subset_span (Set.mem_range_self r)))

include ha hq in
theorem evaluated :
    inc q * (∏ i, inc (arrangement A (lab l hl i))) *
      value (Subtype.val : Directions r → Col I) (arrangement A) q l =
      scalar (linDet r (entries A r q l hl)) * inc (coord I) := by
  rw [value,wedge,matrix_eq A r q l hl]
  exact top_formula r q (arrangement A ∘ lab l hl) hq.1 (ref_ne A q hq r)
    (fun _ => arrangement_lin A _) (fun _ => arrangement_ne A ha _)

include ha hq in
theorem ratio_formula (h : Label I) (hd : l.Nodup)
    (ho : arrangement A h ∉ space (arrangement A) l) :
    value (Subtype.val : Directions r → Col I) (arrangement A) q l =
      linDet r (entries A r q l hl) •
        (inc (arrangement A h) / inc q * basisValue A (insert h l.toFinset)) := by
  have eq := evaluated A ha r q hq l hl
  rw [lab_prod (fun i => inc (arrangement A i)) l hl hd, ← map_prod] at eq
  have hn := inc_ne (ref_ne A q hq r)
  have hh := inc_ne (arrangement_ne A ha h)
  have ht := inc_ne (prod_ne_zero_iff.mpr (fun i (_ : i ∈ l.toFinset) => arrangement_ne A ha i))
  have hm : h ∉ l.toFinset := fun e => ho (member (List.mem_toFinset.mp e))
  rw [real_smul, basisValue, prod_insert hm, map_mul]
  apply mul_left_cancel₀ (mul_ne_zero hn ht)
  rw [eq]
  field_simp

end
end TreeSwitchZero.Residue.Forms.Flat
