module
public import FourHoles
public import FourHoles.Sharp.Witness
public import FourHoles.Sharp.Sharp
public import FourHoles.Sharp.Exclude

public section
namespace FourHoles
open scoped Classical

theorem avoiding86 :
    ∃ R B : Finset Point, Disjoint R B ∧ R.card = 43 ∧ B.card = 43 ∧
      GeneralPosition (R ∪ B) ∧ ¬ HasHole R B := by
  obtain ⟨gp, classes, red, blue, sr, sb⟩ := checked
  have nodup := distinct uniqueX
  have split : sites allSites = sites class0 ∪ sites class1 := by
    rw [classes, sites, List.map_append, List.toFinset_append]
    rfl
  have nd := nodup
  rw [classes, List.map_append, List.nodup_append] at nd
  obtain ⟨nr,nb,dj⟩ := nd
  refine ⟨sites class0, sites class1, ?_, (counts nr).trans red, (counts nb).trans blue,
    split ▸ general nodup gp, ?_⟩
  · exact Finset.disjoint_left.mpr fun {x} hx hy =>
      dj x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  · rintro ⟨Q,card,mono,extreme,empty⟩
    have e : ∀ p ∈ sites allSites, p ∈ convexHull ℝ (Q : Set Point) → p ∈ Q := by
      rw [split]
      exact fun p hp => empty p (Finset.mem_union.mp hp)
    rcases mono with h | h
    · exact noQuartet nr sr h card extreme e
    · exact noQuartet nb sb h card extreme e

theorem threshold_lower_bound (N : ℕ)
    (forces : ∀ R B : Finset Point, Disjoint R B → GeneralPosition (R ∪ B) →
      N ≤ (R ∪ B).card → HasHole R B) : 87 ≤ N := by
  obtain ⟨R,B,d,r,b,g,h⟩ := avoiding86
  by_contra small
  apply h (forces R B d g ?_)
  rw [Finset.card_union_of_disjoint d, r, b]
  omega

theorem balanced86 :
    ∃ R B : Finset Point, Disjoint R B ∧ R.card = 43 ∧ B.card = 43 ∧
      GeneralPosition (R ∪ B) ∧ ¬ HasHole R B ∧ Nested (R ∪ B) := by
  obtain ⟨gp, classes, red, blue, sr, sb⟩ := checked
  have nodup := distinct uniqueX
  have split : sites allSites = sites class0 ∪ sites class1 := by
    rw [classes, sites, List.map_append, List.toFinset_append]
    rfl
  have nd := nodup
  rw [classes, List.map_append, List.nodup_append] at nd
  obtain ⟨nr,nb,dj⟩ := nd
  refine ⟨sites class0, sites class1, ?_, (counts nr).trans red, (counts nb).trans blue,
    split ▸ general nodup gp, ?_, split ▸ balancedDrawing⟩
  · exact Finset.disjoint_left.mpr fun {x} hx hy =>
      dj x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  · rintro ⟨Q,card,mono,extreme,empty⟩
    have e : ∀ p ∈ sites allSites, p ∈ convexHull ℝ (Q : Set Point) → p ∈ Q := by
      rw [split]
      exact fun p hp => empty p (Finset.mem_union.mp hp)
    rcases mono with h | h
    · exact noQuartet nr sr h card extreme e
    · exact noQuartet nb sb h card extreme e

theorem upper86 (R B : Finset Point) (disj : Disjoint R B)
    (gp : GeneralPosition (R ∪ B)) (nested : Nested (R ∪ B)) (avoid : ¬ HasHole R B) :
    (R ∪ B).card ≤ 86 := by
  exact CornerGeometry.sharp Corner.Frozen.exclude R B disj gp nested avoid

end FourHoles
