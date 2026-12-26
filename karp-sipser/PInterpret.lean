module
public import PSwitch
@[expose] public section

/-!
# Interpretation of the largest component and the exceptional cycles

The component defined by closed sets is the set of live vertices reached
by a finite walk, for every ordinary terminal deletion order. A largest
component containing more than half the live vertices is unique. Every
other component, in particular every other isolated cycle component, is
disjoint from it.
-/
namespace Par
open KS Finset Relation
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {E H : V → V → Prop} {i j : V} {k : ℕ}

theorem part_reach : j ∈ part E i ↔ j ∈ live (core E) ∧ ReflTransGen (core E) i j := by
  rw [part_iff]
  constructor
  · rintro ⟨h,r⟩
    let S := univ.filter (ReflTransGen (core E) i)
    have a : i ∈ S := mem_filter.mpr ⟨mem_univ _,.refl⟩
    have b : ∀ u v, core E u v → u ∈ S → v ∈ S :=
      fun u v e m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.tail e⟩
    exact ⟨h,(mem_filter.mp (r S a b)).2⟩
  rintro ⟨hj,r⟩
  refine ⟨hj,?_⟩
  clear hj
  intro S a b
  induction r with
  | refl => exact a
  | tail p e ih => exact b _ _ e ih

theorem part_path (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    (p : KSDouble.Peels E H k) (t : KSDouble.Terminal H) :
    j ∈ part E i ↔ j ∈ live H ∧ ReflTransGen H i j := by
  have eq := (canonical (KSDouble.peels_double sym irr p)
    ((KSDouble.terminal_iff (KSDouble.peels_sym sym p)).mp t)).1
  rw [part_reach,eq]

theorem part_sub_live (E : V → V → Prop) (i : V) : part E i ⊆ live (core E) :=
  fun _ m => (part_reach.mp m).1

theorem big_le (E : V → V → Prop) : big E ≤ (live (core E)).card :=
  Finset.sup_le fun i _ => card_le_card (part_sub_live E i)

theorem part_le_big (E : V → V → Prop) (i : V) : (part E i).card ≤ big E :=
  le_sup (f:=fun i => (part E i).card) (mem_univ i)

omit [DecidableEq V] in
private theorem backward (sym : ∀ i j, E i j → E j i)
    (r : ReflTransGen (core E) i j) : ReflTransGen (core E) j i := by
  induction r with
  | refl => exact .refl
  | tail _ e ih => exact .head (KSDouble.core_sym sym _ _ e) ih

theorem part_eq_of_common (sym : ∀ i j, E i j → E j i) {v : V}
    (a : v ∈ part E i) (b : v ∈ part E j) : part E i = part E j := by
  have ij := (part_reach.mp a).2.trans (backward sym (part_reach.mp b).2)
  ext x
  rw [part_reach,part_reach]
  exact and_congr_right fun _ => ⟨(backward sym ij).trans,ij.trans⟩

theorem big_unique (sym : ∀ i j, E i j → E j i)
    (hi : big E ≤ (part E i).card) (hj : big E ≤ (part E j).card)
    (large : (live (core E)).card < 2 * big E) : part E i = part E j := by
  by_contra no
  have d : Disjoint (part E i) (part E j) :=
    disjoint_left.mpr fun _ a b => no (part_eq_of_common sym a b)
  have u := card_le_card (union_subset (part_sub_live E i) (part_sub_live E j))
  rw [card_union_of_disjoint d] at u
  omega

/-- A cycle component of the simple core is a connected component all
of whose vertices have degree two. Its vertices are measured in the core,
not in the original graph. -/
def cyclePart (E : V → V → Prop) (j : V) : Prop :=
  j ∈ live (core E) ∧ ∀ v ∈ part E j, (univ.filter (core E v)).card = 2

/-- Include every vertex of every isolated cycle component other than the
selected component. The bound will not require their lengths or parities. -/
def otherCycles (E : V → V → Prop) (i : V) : Finset V :=
  univ.filter fun x => ∃ j, cyclePart E j ∧ part E j ≠ part E i ∧ x ∈ part E j

theorem cycle_waste (sym : ∀ i j, E i j → E j i) (hi : big E ≤ (part E i).card) :
    (otherCycles E i).card ≤ (live (core E)).card - big E := by
  have sub : otherCycles E i ⊆ live (core E) \ part E i := by
    intro x hx
    obtain ⟨j,_,ne,m⟩ := (mem_filter.mp hx).2
    exact mem_sdiff.mpr ⟨part_sub_live _ _ m,fun h => ne (part_eq_of_common sym m h)⟩
  have h := card_le_card sub
  rw [card_sdiff_of_subset (part_sub_live _ _)] at h
  exact h.trans (Nat.sub_le_sub_left hi _)

#print axioms part_path
#print axioms big_unique
#print axioms cycle_waste
end
end Par
