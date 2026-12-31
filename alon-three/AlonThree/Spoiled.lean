module

public import AlonThree.Menu
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Spoiled physical lists and loss counts under presentation -/

namespace AlonThree.Descent
open Finset
open scoped Classical
noncomputable section

variable {S K C X I : Type} {D cost : ℕ}
    (a : Placement.Layout S C K X (Fin D))

/-- The physical list for a unit, or a color and an exterior index. -/
abbrev ListIndex (C K : Type) := C ⊕ Fin 3 × K

def usesList (σ : S) (c : C) : ListIndex C K → Prop
  | .inl u => c = u
  | .inr (y,j) => a.geo.lift σ y c = j

theorem usesList_unique {σ : S} {c d : C} {l : ListIndex C K}
    (h : usesList a σ c l) (h' : usesList a σ d l) : c = d := by
  rcases l with u | ⟨y,j⟩
  · exact Eq.trans h (Eq.symm h')
  · exact a.geo.inj σ y (Eq.trans h (Eq.symm h'))

variable [Fintype C]

def spoiledUnits (σ : S) (bad : Finset (ListIndex C K)) :=
  univ.filter fun c => ∃ l ∈ bad, usesList a σ c l

/-- The schedule may ignore some lists, but no physical list can spoil
two different units on that schedule. -/
theorem spoiledUnits_card (σ : S) (bad : Finset (ListIndex C K)) :
    (spoiledUnits a σ bad).card ≤ bad.card := by
  have witness (c : ↥(spoiledUnits a σ bad)) : ∃ l ∈ bad, usesList a σ c.val l :=
    (mem_filter.mp c.property).2
  choose f hf hu using witness
  let g : ↥(spoiledUnits a σ bad) → ↥bad := fun c => ⟨f c, hf c⟩
  have inj : Function.Injective g := by
    intro c d e
    have he : f c = f d := congrArg Subtype.val e
    exact Subtype.ext (usesList_unique a (hu c) (he.symm ▸ hu d))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

theorem after_spoilage (σ : S) (bad : Finset (ListIndex C K)) (failed : Finset C)
    {h : ℕ} (few : bad.card < h) (many : 2*h ≤ failed.card) :
    h ≤ (failed \ spoiledUnits a σ bad).card := by
  have := spoiledUnits_card a σ bad
  exact le_trans (by omega) (le_card_sdiff ..)

variable [Fintype K] [Fintype X]

def colorList (col : X → Fin 3) (y : Fin 3) := univ.filter fun x => col x = y

/-- These thresholds depend only on physical losses, before any
permutation or choice of marks. -/
def spoiledLists (col : X → Fin 3) (Zbad : Finset (K × X))
    (Pbad : Finset (C × Fin D)) (p t Δ : ℝ) : Finset (ListIndex C K) :=
  univ.filter (Sum.elim
    (fun c => (D : ℝ) * (p/2) < (univ.filter fun d => (c,d) ∈ Pbad).card)
    (fun z => ((colorList col z.1).card : ℝ) * (t + Δ/3) <
      ((colorList col z.1).filter fun x => (z.2,x) ∈ Zbad).card))

variable [Fintype I] (spl : X → I)

omit [Fintype K] [Fintype C] [Fintype X] in
theorem extra_marks (Y : Finset X) (E : Finset I)
    (few : E.card ≤ 2*cost)
    (split : ∀ i, (Y.filter fun x => spl x = i).card * Fintype.card I ≤ 2*Y.card)
    (wide : 0 < Fintype.card I) {Δ : ℝ}
    (room : 4 * (cost:ℝ) ≤ Fintype.card I * (Δ/3)) :
    ((Y.filter fun x => spl x ∈ E).card : ℝ) ≤ Y.card * (Δ/3) := by
  let B := Y.filter fun x => spl x ∈ E
  let F := fun i => Y.filter fun x => spl x = i
  have sub : B ⊆ E.biUnion F := by
    intro x hx
    obtain ⟨hy, hi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨spl x, hi, mem_filter.mpr ⟨hy, rfl⟩⟩
  have total : B.card * Fintype.card I ≤ 4 * cost * Y.card := by
    calc
      _ ≤ (∑ i ∈ E, (F i).card) * Fintype.card I :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ ≤ ∑ _i ∈ E, 2 * Y.card := by
        rw [sum_mul]
        exact sum_le_sum fun i _ => split i
      _ = E.card * (2 * Y.card) := by simp
      _ ≤ 2 * cost * (2 * Y.card) := Nat.mul_le_mul_right _ few
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card I)
  calc
    _ ≤ 4 * (cost:ℝ) * Y.card := by exact_mod_cast total
    _ ≤ Fintype.card I * (Δ/3) * Y.card := mul_le_mul_of_nonneg_right room (by positivity)
    _ = _ := by ring

/-- All four child lists meet their thresholds simultaneously for
every menu choice outside the spoiled units. Permutations are arbitrary. -/
theorem presentation_bounds (Zbad : Finset (K × X)) (Pbad : Finset (C × Fin D))
    (σ : S) (c : C) (f : Fin 3 → Finset I) (hf : f ∈ menu I cost)
    {p t Δ : ℝ}
    (ok : c ∉ spoiledUnits a σ (spoiledLists a.color Zbad Pbad p t Δ))
    (split : ∀ y i, ((colorList a.color y).filter fun x => spl x = i).card *
      Fintype.card I ≤ 2*(colorList a.color y).card)
    (wide : 0 < Fintype.card I) (room : 4 * (cost:ℝ) ≤ Fintype.card I * (Δ/3)) :
    ((selectedLoss a Pbad σ c).card : ℝ) ≤ D * (p/2) ∧
    ∀ y, (((presented a spl Zbad σ c f).filter fun x => a.color x = y).card : ℝ) ≤
      (colorList a.color y).card * (t + 2*Δ/3) := by
  have good (l : ListIndex C K) (hl : usesList a σ c l) :
      l ∉ spoiledLists a.color Zbad Pbad p t Δ :=
    fun h => ok (mem_filter.mpr ⟨mem_univ _, l, h, hl⟩)
  constructor
  · have slot : ((univ.filter fun d => (c,d) ∈ Pbad).card : ℝ) ≤ D * (p/2) := by
      exact le_of_not_gt fun h => good (.inl c) rfl (mem_filter.mpr ⟨mem_univ _, h⟩)
    refine le_trans ?_ slot
    exact_mod_cast (card_le_card_of_injOn (a.slot σ c)
      (show Set.MapsTo (a.slot σ c) (selectedLoss a Pbad σ c)
        (univ.filter fun d => (c,d) ∈ Pbad) from fun _ h =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩) (a.slot σ c).injective.injOn)
  intro y
  let Y := colorList a.color y
  let j := a.geo.lift σ y c
  let E := Y.filter fun x => (j,x) ∈ Zbad
  let M := Y.filter fun x => spl x ∈ f y
  have hz : (E.card : ℝ) ≤ Y.card * (t + Δ/3) :=
    le_of_not_gt fun h => good (.inr (y,j)) rfl (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hm : (M.card : ℝ) ≤ Y.card * (Δ/3) :=
    extra_marks spl Y (f y) ((mem_filter.mp hf).2 y) (split y) wide room
  have count : ((presented a spl Zbad σ c f).filter fun x => a.color x = y).card ≤
      E.card + M.card := by
    refine le_trans (card_le_card_of_injOn (a.perm σ c) ?_ (a.perm σ c).injective.injOn)
      (card_union_le E M)
    intro x hx
    obtain ⟨hp, hy⟩ := mem_filter.mp hx
    have mem : a.perm σ c x ∈ Y := mem_filter.mpr ⟨mem_univ _, (a.preserve σ c x).trans hy⟩
    rcases (mem_filter.mp hp).2 with erased | mark
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, by
        simpa only [Placement.Layout.put, hy, j] using erased⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem, hy ▸ mark⟩)
  refine le_trans ?_ ((add_le_add hz hm).trans_eq ?_)
  · exact_mod_cast count
  · unfold Y
    ring

/-- Convert the integer interference estimate into the room needed in
the presentation bound. In `LightAllocation.list_bound` take scale = 2^(8fv). -/
theorem presentation_room {W scale cost : ℕ} {Δ : ℝ}
    (bound : 4 * cost * scale ≤ W) (gap : 3 ≤ (scale : ℝ) * Δ) :
    4 * (cost:ℝ) ≤ W * (Δ/3) := by
  have hp : 0 < (scale:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg _)
    rw [hz, zero_mul] at gap
    norm_num at gap
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ (W:ℝ) := by exact_mod_cast bound
    _ ≤ W * ((scale:ℝ)*Δ/3) := le_mul_of_one_le_right (by positivity)
      ((le_div_iff₀ (by norm_num)).mpr (by simpa using gap))
    _ = _ := by ring

end
end AlonThree.Descent
