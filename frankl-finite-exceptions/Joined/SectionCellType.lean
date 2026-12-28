module

public import Joined.SectionActualTest
public import Joined.SectionCellGrid
public import Joined.SectionCoverage

@[expose] public section

/-! Canonical retained count vectors and the collapsed discarded type. -/

open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

abbrev SectionCells (B : ℕ) := Bool × Fin (B^2)
abbrev SectionCellType (B r : ℕ) := Option (SectionCells B → Fin (2*B*r+1))

instance sectionCellType_measurable (B r : ℕ) : MeasurableSpace (SectionCellType B r) := ⊤

instance sectionCellType_discrete (B r : ℕ) : DiscreteMeasurableSpace (SectionCellType B r) :=
  ⟨fun _ => trivial⟩

def sectionLabelCell {B r : ℕ} (hr : 0 < r)
    (side : Fin (2*B*r) ≃ Bool × Fin (B*r)) (i : Fin (2*B*r)) : SectionCells B :=
  ((side i).1,sectionCellIndex hr (side i).2)

def sectionCounts {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (X : Finset (Fin (2*B*r))) (j : SectionCells B) : Fin (2*B*r+1) :=
  ⟨(X.filter fun x => cell x = j).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simpa using Finset.card_le_univ X))⟩

def sectionRowType {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (X : Finset (Fin (2*B*r))) : SectionCellType B r :=
  if 4*B < X.card then none else some (sectionCounts cell X)

def sectionTypeSize {B r : ℕ} : SectionCellType B r → ℕ
  | none => 0
  | some counts => ∑ j, (counts j).val

def sectionTypeCounts {B r : ℕ} (τ : SectionCellType B r) (j : SectionCells B) : ℝ :=
  τ.elim 0 (fun c => (c j).val)

theorem sectionCounts_sum {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (X : Finset (Fin (2*B*r))) : (∑ j, (sectionCounts cell X j).val) = X.card := by
  unfold sectionCounts
  simpa only [Finset.mem_univ,Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter X Finset.univ cell

theorem sectionRowType_discard {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (X : Finset (Fin (2*B*r))) :
    sectionRowType cell X ∈ ({none} : Finset (SectionCellType B r)) ↔ 4*B < X.card := by
  by_cases h : 4*B < X.card <;> simp [sectionRowType,h]

def sectionRetainedTypes {B r : ℕ} : Finset (SectionCellType B r) :=
  Finset.univ.filter fun τ => τ ≠ none ∧ sectionTypeSize τ ≤ 4*B

def sectionDiscardTypes {B r : ℕ} : Finset (SectionCellType B r) :=
  Finset.univ \ sectionRetainedTypes

theorem sectionRowType_discard_iff {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (X : Finset (Fin (2*B*r))) :
    sectionRowType cell X ∈ sectionDiscardTypes ↔ 4*B < X.card := by
  by_cases h : 4*B < X.card
  · simp [sectionRowType,h,sectionDiscardTypes,sectionRetainedTypes]
  · have hx : X.card ≤ 4*B := le_of_not_gt h
    have hi : some (sectionCounts cell X) ∈ sectionRetainedTypes := by
      rw [sectionRetainedTypes,mem_filter]
      exact ⟨mem_univ _,Option.some_ne_none _,by rwa [sectionTypeSize,sectionCounts_sum]⟩
    simp [sectionRowType,h,sectionDiscardTypes,hi]

theorem sectionRowType_exact_size {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (τ : SectionCellType B r) (hτ : τ ∉ sectionDiscardTypes) :
    sectionTypeSize τ ≤ 4*B ∧ ∀ X, sectionRowType cell X = τ → X.card = sectionTypeSize τ := by
  have ht : τ ≠ none ∧ sectionTypeSize τ ≤ 4*B := by
    simpa [sectionDiscardTypes,sectionRetainedTypes] using hτ
  refine ⟨ht.2,fun X hx => ?_⟩
  have hx' : ¬4*B < X.card := by
    intro h
    exact ht.1 (hx.symm.trans (ite_eq_left h))
  rw [← hx,sectionRowType,ite_eq_right hx',sectionTypeSize,sectionCounts_sum]

def sectionCellRate {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (j : SectionCells B) : ℝ≥0 :=
  ((Finset.univ.filter fun x => cell x = j).card:ℝ≥0)/(r:ℝ≥0)

theorem sectionCellRate_sum_sq {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (ζ : SectionCells B → ℝ) (P : ℝ) :
    (∑ j, (sectionCellRate cell j:ℝ)*(ζ j/P)^2) =
      (∑ x, (ζ (cell x))^2)/(P^2*(r:ℝ)) := by
  have h (j : SectionCells B) :
      (sectionCellRate cell j:ℝ)*(ζ j/P)^2 =
        ∑ x ∈ (Finset.univ : Finset (Fin (2*B*r))).filter (fun x => cell x = j),
          (ζ (cell x))^2/(P^2*(r:ℝ)) := by
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
    simp only [sectionCellRate,NNReal.coe_div,NNReal.coe_natCast,div_pow]
    ring
  simp_rw [h]
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _),← sum_div]

theorem sectionRowType_score {B r : ℕ} (cell : Fin (2*B*r) → SectionCells B)
    (ζ : SectionCells B → ℝ) (P : ℝ) (X : Finset (Fin (2*B*r)))
    (hX : ¬4*B < X.card) :
    sectionCountScore (sectionCellRate cell) (fun j => ζ j/P)
      (sectionTypeCounts (sectionRowType cell X)) =
      (∑ x ∈ X, ζ (cell x))/P - (∑ x, ζ (cell x))/((r:ℝ)*P) := by
  unfold sectionCountScore
  simp only [sectionRowType,ite_eq_right hX,sectionTypeCounts,Option.elim_some,sectionCounts,
    ← sub_eq_add_neg,sum_sub_distrib]
  congr 1
  · have he (j : SectionCells B) : (ζ j/P)*((X.filter fun x => cell x = j).card:ℝ) =
        ∑ x ∈ X.filter (fun x => cell x = j), ζ (cell x)/P := by
      rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul,mul_comm]
    simp_rw [he]
    rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _),← sum_div]
  · have he (j : SectionCells B) : (ζ j/P)*(sectionCellRate cell j:ℝ) =
        ∑ x ∈ (Finset.univ : Finset (Fin (2*B*r))).filter (fun x => cell x = j),
          ζ (cell x)/((r:ℝ)*P) := by
      rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
      simp only [sectionCellRate,NNReal.coe_div,NNReal.coe_natCast]
      ring
    simp_rw [he]
    rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _),← sum_div]

end Diffuse
