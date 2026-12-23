module
public import FourHoles.Sharp.Overlap
public import FourHoles.Sharp.Gap
import Mathlib.Data.Finset.Max
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {H L : Finset Point} {i j : Nat} {a b : Point} (d : Drawing n)

namespace Drawing
theorem ordered (hi : i < n) (hj : j < n) : d.p i 0 < d.p j 0 ↔ i < j := by
  refine ⟨fun h => ?_,fun t => d.sorted t hj⟩
  rcases lt_trichotomy i j with a|a|a
  · exact a
  · subst j; exact False.elim (lt_irrefl _ h)
  exact False.elim (lt_asymm h (d.sorted a hi))

theorem strictX (ha : a ∈ d.R ∪ d.B) (hb : b ∈ d.R ∪ d.B) (e : a 0 = b 0) : a = b := by
  obtain ⟨i,hi,rfl⟩ := (d.cover _).mp ha
  obtain ⟨j,hj,rfl⟩ := (d.cover _).mp hb
  rcases lt_trichotomy i j with t|t|t
  · exact False.elim ((d.sorted t hj).ne e)
  · rw [t]
  exact False.elim ((d.sorted t hi).ne e.symm)

theorem separate (eq : H ∪ L = d.R ∪ d.B) (dis : Disjoint H L) : SeparateX H L := by
  intro a ha b hb e
  have g := d.strictX (by rw [←eq]; exact Finset.mem_union_left _ ha)
    (by rw [←eq]; exact Finset.mem_union_right _ hb) e
  exact Finset.disjoint_left.mp dis (g ▸ ha) hb

noncomputable def index (a : Point) :=
  if h : a ∈ d.R ∪ d.B then Classical.choose ((d.cover _).mp h) else 0

theorem idx (ha : a ∈ d.R ∪ d.B) : d.index a < n ∧ d.p (d.index a) = a := by
  unfold index
  split
  · exact Classical.choose_spec ((d.cover _).mp ha)
  · contradiction

theorem idxP (hi : i < n) : d.index (d.p i) = i := by
  obtain ⟨u,v⟩ := d.idx (d.mem hi)
  rcases lt_trichotomy (d.index (d.p i)) i with t|t|t
  · exact False.elim (d.ne t hi v)
  · exact t
  exact False.elim (d.ne t u v.symm)

theorem getSpan (sub : H ⊆ d.R ∪ d.B) (size : 2 ≤ H.card) : Nonempty (Span H) := by
  have ne := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨a,ha,lo⟩ := Finset.exists_min_image H (fun p => p 0) ne
  obtain ⟨b,hb,hi⟩ := Finset.exists_max_image H (fun p => p 0) ne
  refine ⟨⟨a,b,ha,hb,?_,fun p hp => ⟨lo p hp,hi p hp⟩⟩⟩
  obtain ⟨c,hc,diff⟩ := Finset.exists_mem_ne (show 1 < H.card by omega) a
  exact lt_of_lt_of_le (lt_of_le_of_ne (lo c hc)
    (fun eq => diff (d.strictX (sub hc) (sub ha) eq.symm))) (hi c hc)
end Drawing
end FourHoles.CornerGeometry
