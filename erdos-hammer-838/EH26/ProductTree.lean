module

public import EH26.GeoRealHull
public import EH26.ProductScreen

/-! A chronological refinement is given by the answer of each leaf
at each possible decision. Zero denotes a skipped decision. Positive
answers give the ordered children. A decision, when reached, is reached
by precisely one class of the previous local history. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt

abbrev Tree := Nat → Nat → Nat

def SamePast (q : Tree) (t x y : Nat) := ∀ s < t, q s x = q s y

structure Refinement (k stop : Nat) (level : Nat → Nat) (a : Code) (q : Tree) : Prop where
  legal : a.Legal k (cap k)
  finite : ∀ t x, x ≤ a.last → 0 < q t x → t < stop ∧ 0 < level t ∧ level t < k
  active : ∀ t x y, x ≤ a.last → y ≤ a.last → 0 < q t x →
    (0 < q t y ↔ SamePast q t x y)
  order : ∀ t x y, x < y → y ≤ a.last → 0 < q t x → 0 < q t y → q t x ≤ q t y
  splits : ∀ t x, x ≤ a.last → 0 < q t x → ∃ y ≤ a.last, 0 < q t y ∧ q t x ≠ q t y
  partition : ∀ x y, x ≤ y → y ≤ a.last → ∀ j,
    a.block j x = a.block j y ↔ ∀ t, j < level t → q t x = q t y

structure Arena (k c : Nat) (A : Nat → Code) where
  stop : Nat
  level : Nat → Nat
  tree : Nat → Tree
  order : ∀ s t, s ≤ t → t < stop → level t ≤ level s
  refine : ∀ r < c, Refinement k stop level (A r) (tree r)
  owner : ∀ r < c, ∀ s < c, ∀ t x y, x ≤ (A r).last → y ≤ (A s).last →
    0 < tree r t x → 0 < tree s t y → r = s

/-- The least differing answer is computed from the trees, independently
of all marker moves. -/
noncomputable def splitAt (q : Tree) (x y : Nat) : Nat := by
  classical
  exact if h : ∃ t, q t x ≠ q t y then (least h).choose else 0

variable {q : Tree} {x y z t k c : Nat} {A : Nat → Code}

theorem first_answer (h : ∃ t, q t x ≠ q t y) :
    q (splitAt q x y) x ≠ q (splitAt q x y) y ∧ SamePast q (splitAt q x y) x y := by
  rw [splitAt,dif_pos h]
  exact ⟨(least h).choose_spec.1,fun s hs =>
    Classical.byContradiction fun ne => Nat.not_le_of_lt hs ((least h).choose_spec.2 s ne)⟩

theorem symmetric (q : Tree) (x y : Nat) : splitAt q x y = splitAt q y x := by
  by_cases h : ∃ t, q t x ≠ q t y
  · obtain ⟨u,v⟩ := first_answer h
    obtain ⟨w,z⟩ := first_answer (q:=q) (x:=y) (y:=x) ⟨_,Ne.symm u⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun p => w (v _ p).symm))
      (Nat.le_of_not_gt (fun p => u (z _ p).symm))
  · have no : ¬∃ t, q t y ≠ q t x := by
      rintro ⟨j,hj⟩
      exact h ⟨j,Ne.symm hj⟩
    rw [splitAt,splitAt,dif_neg h,dif_neg no]

namespace Arena
variable (g : Arena k c A) {r : Nat}

theorem conflict (hr : r < c) (xy : x < y) (hy : y ≤ (A r).last) :
    ∃ t, g.tree r t x ≠ g.tree r t y := by
  have a := g.refine r hr
  have v := ((A r).edge_range a.legal xy hy).1
  apply Classical.byContradiction
  intro no
  have same := (a.partition _ _ (Nat.le_of_lt xy) hy 0).mpr
    (fun s _ => Classical.byContradiction fun ne => no ⟨s,ne⟩)
  have := ((A r).same_block (Nat.le_of_lt xy) _).mp same
  omega

theorem split (hr : r < c) (xy : x < y) (hy : y ≤ (A r).last) :
    let t := splitAt (g.tree r) x y
    t < g.stop ∧ 0 < g.tree r t x ∧ g.tree r t x < g.tree r t y ∧
      g.level t = (A r).edge x y := by
  intro t
  have a := g.refine r hr
  obtain ⟨d,hist⟩ := first_answer (g.conflict hr xy hy)
  change g.tree r t x ≠ g.tree r t y at d
  have hx : x ≤ (A r).last := by omega
  have px : 0 < g.tree r t x := by
    by_cases l : 0 < g.tree r t x
    · exact l
    · exact (a.active t y x hy hx (by omega)).mpr (fun i hi => (hist i hi).symm)
  have py := (a.active _ _ _ hx hy px).mpr hist
  have h := a.order _ _ _ xy hy px py
  obtain ⟨stop,st,_⟩ := a.finite t x hx px
  refine ⟨stop,px,by omega,Eq.symm ?_⟩
  apply ((A r).first_separation (Nat.le_of_lt xy) (g.level t) st).mpr
  rw [a.partition _ _ (Nat.le_of_lt xy) hy,Ne,a.partition _ _ (Nat.le_of_lt xy) hy]
  constructor
  · intro i hi
    by_cases p : g.tree r i x = g.tree r i y
    · exact p
    apply hist
    have lim : i < g.stop := by
      by_cases q : 0 < g.tree r i x
      · exact (a.finite i x hx q).1
      · exact (a.finite i y hy (by omega)).1
    exact Nat.lt_of_not_ge fun ti => Nat.not_le_of_lt hi (g.order _ _ ti lim)
  · intro s
    exact d (s t (by omega))

end Arena

end EH26.Geo.Words.Game
