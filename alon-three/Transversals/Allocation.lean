module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

-- Peeling
section
/-!
# Sparse marks in one pool

This proves the deterministic allocation step. A slot has one owner and one
index. Repetitions cost at most d per name on average on sets of at most
2*K names, where D = 4*d in the application. Index losses are adversarial.
-/

namespace MaximumTransversals.Peeling
open Finset

variable {S N I P : Type*}

section Fibers

variable {A B : Finset S} {X Y : Finset N} {f : S → I} {g : S → N}
  [DecidableEq I] [DecidableEq N]

/-- Slots in a given fiber. -/
def fiber (f : S → I) (A : Finset S) (x : I) := A.filter fun a => f a = x

@[simp] theorem mem_fiber {x : I} {a : S} : a ∈ fiber f A x ↔ a ∈ A ∧ f a = x :=
  mem_filter

theorem fiber_mono (f : S → I) {A B : Finset S} (h : A ⊆ B) (x : I) :
    fiber f A x ⊆ fiber f B x := by
  intro a ha
  exact mem_fiber.mpr ⟨h (mem_fiber.mp ha).1, (mem_fiber.mp ha).2⟩

/-- All slots whose index occurs at least twice, including first occurrences. -/
def repeated (f : S → I) (A : Finset S) :=
  A.filter fun a => 1 < (fiber f A (f a)).card

theorem repeated_bound (f : S → I) (A : Finset S) :
    (repeated f A).card + (A.image f).card + (A.image f).card ≤ A.card + A.card := by
  have ha : Set.MapsTo f A (A.image f) := fun _ h => mem_image_of_mem f h
  have hb : Set.MapsTo f (repeated f A) (A.image f) :=
    fun _ h => ha (mem_filter.mp h).1
  have h : ∀ i ∈ A.image f, (fiber f (repeated f A) i).card + 1 + 1 ≤
      (fiber f A i).card + (fiber f A i).card := by
    intro i hi
    have hpos : 0 < (fiber f A i).card := by
      obtain ⟨s, hs, e⟩ := mem_image.mp hi
      exact card_pos.mpr ⟨s, mem_fiber.mpr ⟨hs, e⟩⟩
    by_cases htwo : 1 < (fiber f A i).card
    · have hle := card_le_card (fiber_mono f (show repeated f A ⊆ A from filter_subset _ _) i)
      omega
    · have hzero : (fiber f (repeated f A) i).card = 0 := by
        by_contra hne
        obtain ⟨s, hs⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨hr, e⟩ := mem_fiber.mp hs
        exact htwo (e ▸ (mem_filter.mp hr).2)
      omega
  have hsum := sum_le_sum h
  simp only [sum_add_distrib, fiber, ← card_eq_sum_card_fiberwise ha,
    ← card_eq_sum_card_fiberwise hb, ← card_eq_sum_ones] at hsum
  exact hsum

theorem unique_of_not_repeated {a b : S} (ha : a ∈ A) (hb : b ∈ A)
    (hu : a ∉ repeated f A) (he : f a = f b) : a = b := by
  have h : (fiber f A (f a)).card ≤ 1 :=
    le_of_not_gt fun h => hu (mem_filter.mpr ⟨ha, h⟩)
  exact card_le_one.mp h a (mem_fiber.mpr ⟨ha, rfl⟩) b (mem_fiber.mpr ⟨hb, he.symm⟩)

/-- Slots owned by a given set of names. -/
def owned (g : S → N) (A : Finset S) (X : Finset N) := A.filter fun a => g a ∈ X

@[simp] theorem mem_owned {a : S} : a ∈ owned g A X ↔ a ∈ A ∧ g a ∈ X :=
  mem_filter

theorem owned_mono (g : S → N) (A : Finset S) (h : X ⊆ Y) :
    owned g A X ⊆ owned g A Y := by
  intro a ha
  exact mem_owned.mpr ⟨(mem_owned.mp ha).1, h (mem_owned.mp ha).2⟩

theorem sum_fibers (g : S → N) (A : Finset S) (X : Finset N) :
    ∑ x ∈ X, (fiber g A x).card = (owned g A X).card :=
  sum_card_fiberwise_eq_card_filter _ _ _

theorem many_slots {k : ℕ} (h : ∀ x ∈ X, k ≤ (fiber g A x).card) :
    X.card * k ≤ (owned g A X).card := by
  simpa only [sum_const_nat (f := fun _ => k) (fun _ _ => rfl), sum_fibers] using
    sum_le_sum h

theorem few_slots {k : ℕ} (hx : X.Nonempty) (h : A.card ≤ X.card * k) :
    ∃ x ∈ X, (fiber g A x).card ≤ k := by
  by_contra! hbad
  have ht := many_slots (X := X) (k := k + 1) (g := g) (A := A) hbad
  have ht' : X.card * (k + 1) ≤ A.card := ht.trans (card_filter_le _ _)
  rw [Nat.mul_succ] at ht'
  have := card_pos.mpr hx
  omega

end Fibers

section Allocation

variable [DecidableEq S] [DecidableEq I] [DecidableEq N]
  {A : Finset S} {X Y : Finset N} {f : S → I} {g : S → N} {K d : ℕ}

/-- On all lists of at most 2*K names, the number of slots beyond the first
occurrence of each index is at most d times the number of names. -/
def Sparse (g : S → N) (f : S → I) (A : Finset S) (K d : ℕ) : Prop :=
  ∀ Y : Finset N, Y.card ≤ 2 * K →
    (owned g A Y).card ≤ ((owned g A Y).image f).card + Y.card * d

/-- Allot private slots in a peeling order. At most 2*d slots per name
are missing from the final injective allotment. -/
theorem Sparse.peel (h : Sparse g f A K d) (hy : Y.card ≤ 2 * K) :
    ∃ B ⊆ owned g A Y, Set.InjOn f B ∧ ∀ x ∈ Y, (fiber g A x \ B).card ≤ 2 * d := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases hn : Y.Nonempty
    · have hrep := repeated_bound f (owned g A Y)
      have hd := h Y hy
      have ht : (repeated f (owned g A Y)).card ≤ Y.card * (2 * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm Y.card 2, Nat.mul_assoc]
        omega
      obtain ⟨x, hx, hc⟩ := few_slots (g := g) hn ht
      obtain ⟨B, hb, hi, hmiss⟩ := ih (Y.erase x) (erase_ssubset hx)
        ((card_le_card (erase_subset _ _)).trans hy)
      let L := fiber g A x \ repeated f (owned g A Y)
      have hB := hb.trans (owned_mono g A (erase_subset x Y))
      have hL : L ⊆ owned g A Y := by
        intro s hs
        obtain ⟨hsA, hsg⟩ := mem_fiber.mp (mem_sdiff.mp hs).1
        exact mem_owned.mpr ⟨hsA, hsg.symm ▸ hx⟩
      have hboth : B ∪ L ⊆ owned g A Y := union_subset hB hL
      refine ⟨B ∪ L, hboth, ?_, ?_⟩
      · intro a ha b hb' he
        have ha' := hboth ha
        have hb'' := hboth hb'
        rcases mem_union.mp ha with haB | haL
        · rcases mem_union.mp hb' with hbB | hbL
          · exact hi haB hbB he
          · exact (unique_of_not_repeated hb'' ha' (mem_sdiff.mp hbL).2 he.symm).symm
        · exact unique_of_not_repeated ha' hb'' (mem_sdiff.mp haL).2 he
      · intro y hY
        by_cases ey : y = x
        · subst y
          refine (card_le_card ?_).trans hc
          intro a ha
          obtain ⟨hax, haout⟩ := mem_sdiff.mp ha
          refine mem_fiber.mpr ⟨?_, (mem_fiber.mp hax).2⟩
          by_contra hgood
          exact haout (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hax, hgood⟩)))
        · exact (card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left)).trans
            (hmiss y (mem_erase.mpr ⟨ey, hY⟩))
    · refine ⟨∅, empty_subset _, ?_, fun _ hx => (hn ⟨_, hx⟩).elim⟩
      simp

/-- All slots whose index is one of the proposed indices. -/
def hits (f : S → I) (A : Finset S) (Z : Finset I) := A.filter fun a => f a ∈ Z

omit [DecidableEq S] in
@[simp] theorem mem_hits {Z : Finset I} {a : S} :
    a ∈ hits f A Z ↔ a ∈ A ∧ f a ∈ Z := mem_filter

omit [DecidableEq S] in
theorem hits_mono (f : S → I) (A : Finset S) {Z W : Finset I} (h : Z ⊆ W) :
    hits f A Z ⊆ hits f A W := by
  intro a ha
  exact mem_hits.mpr ⟨(mem_hits.mp ha).1, h (mem_hits.mp ha).2⟩

/-- Outside names meeting the indices of X in more than 2*d slots. -/
def crowded (g : S → N) (f : S → I) (A : Finset S) (X : Finset N) (d : ℕ) :=
  (A.image g \ X).filter fun x =>
    2 * d < (fiber g (hits f A ((owned g A X).image f)) x).card

/-- All Y-slots hitting X are dispensable when X and Y are disjoint. -/
theorem Sparse.cross (h : Sparse g f A K d) (hy : (X ∪ Y).card ≤ 2 * K)
    (dis : ∀ x ∈ Y, x ∉ X) :
    (owned g (hits f A ((owned g A X).image f)) Y).card ≤ (X ∪ Y).card * d := by
  let L := owned g (hits f A ((owned g A X).image f)) Y
  let V := owned g A (X ∪ Y)
  have hl : L ⊆ V := by
    intro a ha
    obtain ⟨hs, he⟩ := mem_owned.mp ha
    exact mem_owned.mpr ⟨(mem_hits.mp hs).1, mem_union.mpr (.inr he)⟩
  have hre : V.image f ⊆ (V \ L).image f := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    by_cases hz : s ∈ L
    · obtain ⟨t, ht, et⟩ := mem_image.mp (mem_hits.mp (mem_owned.mp hz).1).2
      refine mem_image.mpr ⟨t, mem_sdiff.mpr ⟨?_, ?_⟩, et⟩
      · exact owned_mono g A subset_union_left ht
      · exact fun htL => dis _ (mem_owned.mp htL).2 (mem_owned.mp ht).2
    · exact mem_image_of_mem f (mem_sdiff.mpr ⟨hs, hz⟩)
  have hb : (V.image f).card ≤ (V \ L).card := (card_le_card hre).trans card_image_le
  have he : V.card ≤ (V.image f).card + (X ∪ Y).card * d := h _ hy
  have hc := card_sdiff_add_card_eq_card hl
  change L.card ≤ _
  omega

/-- The extra names which have to participate in the peeling fit in the
spare capacity. -/
theorem Sparse.crowded_lt (h : Sparse g f A K d) (hk : 0 < K) (hx : X.card ≤ K) :
    (crowded g f A X d).card < K := by
  by_contra! hmany
  obtain ⟨Y, hy, he⟩ := exists_subset_card_eq hmany
  have hdis : ∀ y ∈ Y, y ∉ X :=
    fun _ hy' => (mem_sdiff.mp (mem_filter.mp (hy hy')).1).2
  have hyk : (X ∪ Y).card ≤ 2 * K := by
    have := card_union_le X Y
    omega
  have hl : Y.card * (2*d + 1) ≤ (owned g (hits f A ((owned g A X).image f)) Y).card :=
    many_slots fun _ h' => (mem_filter.mp (hy h')).2
  have hu := (hl.trans (h.cross hyk hdis)).trans (Nat.mul_le_mul_right d hyk)
  rw [he, Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm K 2] at hu
  omega

/-- Injective allotment to the requests alone. The bound on outside slots
holds simultaneously for every subset of allotted indices. -/
theorem Sparse.allot (h : Sparse g f A K d) (hk : 0 < K) (hx : X.card ≤ K) :
    ∃ B ⊆ owned g A X, Set.InjOn f B ∧
      (∀ x ∈ X, (fiber g A x \ B).card ≤ 2 * d) ∧
      ∀ Z ⊆ B.image f, ∀ x ∉ X, (fiber g (hits f A Z) x).card ≤ 2 * d := by
  let C := crowded g f A X d
  have hc : C.card < K := h.crowded_lt hk hx
  have hy : (X ∪ C).card ≤ 2 * K := by
    have := card_union_le X C
    omega
  obtain ⟨B, hb, hi, hm⟩ := h.peel hy
  let L := owned g B X
  have hl : L ⊆ owned g A X := by
    intro a ha
    obtain ⟨haB, hax⟩ := mem_owned.mp ha
    exact mem_owned.mpr ⟨(mem_owned.mp (hb haB)).1, hax⟩
  have hlb : L ⊆ B := filter_subset _ _
  refine ⟨L, hl, fun _ hs _ ht => hi (hlb hs) (hlb ht), ?_, ?_⟩
  · intro x hx'
    refine (card_le_card ?_).trans (hm x (mem_union.mpr (.inl hx')))
    intro a ha
    obtain ⟨hax, haout⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hax, fun haB => haout
      (mem_owned.mpr ⟨haB, (mem_fiber.mp hax).2.symm ▸ hx'⟩)⟩
  · intro Z hZ x hnx
    by_cases hxc : x ∈ C
    · refine (card_le_card ?_).trans (hm x (mem_union.mpr (.inr hxc)))
      intro a ha
      obtain ⟨haZ, he⟩ := mem_fiber.mp ha
      obtain ⟨haA, haf⟩ := mem_hits.mp haZ
      obtain ⟨b, hbL, ef⟩ := mem_image.mp (hZ haf)
      refine mem_sdiff.mpr ⟨mem_fiber.mpr ⟨haA, he⟩, ?_⟩
      intro haB
      have eb := hi (hlb hbL) haB ef
      exact hnx ((show g b = x from eb ▸ he) ▸ (mem_owned.mp hbL).2)
    · by_contra! hlarge
      have hZ' := hZ.trans (image_subset_image hl)
      have ht := hlarge.trans_le (card_le_card (fiber_mono g (hits_mono f A hZ') x))
      obtain ⟨a, ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hlarge)
      obtain ⟨haZ, he⟩ := mem_fiber.mp ha
      have hxa : x ∈ A.image g := mem_image.mpr ⟨a, (mem_hits.mp haZ).1, he⟩
      exact hxc (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxa, hnx⟩, ht⟩)

/-- Charging losses. Every failed name consumes at least 2*d distinct lost
indices. The argument counts all the surviving slots before any single
representative for a piece is selected. -/
theorem charge {B : Finset S} {Z : Finset I} (hi : Set.InjOn f B)
    (hmiss : ∀ x ∈ Y, (fiber g A x \ B).card ≤ 2 * d)
    (hfail : ∀ x ∈ Y, ∃ E ⊆ fiber g A x, 4 * d ≤ E.card ∧
      ∀ a ∈ E, a ∈ B → f a ∈ Z) :
    Y.card * (2 * d) ≤ Z.card := by
  have hc : ∀ x ∈ Y, 2 * d ≤ (fiber g (hits f B Z) x).card := by
    intro x hx
    obtain ⟨E, he, hmin, hz⟩ := hfail x hx
    have hsub : E ⊆ (fiber g A x \ B) ∪ fiber g (hits f B Z) x := by
      intro a ha
      by_cases haB : a ∈ B
      · exact mem_union.mpr (.inr (mem_fiber.mpr
          ⟨mem_hits.mpr ⟨haB, hz a ha haB⟩, (mem_fiber.mp (he ha)).2⟩))
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨he ha, haB⟩))
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    have := hmiss x hx
    omega
  have hn := (many_slots hc).trans (show (owned g (hits f B Z) Y).card ≤
    (hits f B Z).card from card_filter_le _ _)
  exact hn.trans (card_le_card_of_injOn f (fun _ ha => (mem_hits.mp ha).2)
    (fun _ ha _ hb => hi (mem_hits.mp ha).1 (mem_hits.mp hb).1))

end Allocation

section Pieces

variable [DecidableEq S] [DecidableEq I] [DecidableEq N] [DecidableEq P]
  {A : Finset S} {X : Finset N} {f : S → I} {g : S → N} {p : S → P} {K d : ℕ}

/-- The slots in a single piece of one name. -/
def piece (g : S → N) (p : S → P) (A : Finset S) (x : N) (b : P) :=
  fiber p (fiber g A x) b

/-- Single-pool theorem in slot form. Y is passed onwards, and W consists
of surviving slots. A selection of one witness per successful piece has
distinct indices and the same outside guarantee. -/
theorem Sparse.pass (h : Sparse g f A K d) (hk : 0 < K) (hd : 0 < d)
    (hx : X.card ≤ K) {Z : Finset I} (hz : Z.card ≤ K * d)
    (hpiece : ∀ x ∈ X, ∀ b : P, 4 * d ≤ (piece g p A x b).card) :
    ∃ Y ⊆ X, Y.card ≤ K / 2 ∧ ∃ W ⊆ A, Set.InjOn f W ∧
      (∀ a ∈ W, f a ∉ Z) ∧
      (∀ x ∈ X \ Y, ∀ b : P, ∃ a ∈ W, g a = x ∧ p a = b) ∧
      ∀ V ⊆ W.image f, ∀ x ∉ X, (fiber g (hits f A V) x).card ≤ 2 * d := by
  classical
  obtain ⟨B, hb, hi, hm, hout⟩ := h.allot hk hx
  let W := B.filter fun a => f a ∉ Z
  let Y := X.filter fun x => ∃ b : P, ¬∃ a ∈ W, g a = x ∧ p a = b
  have hy : Y ⊆ X := filter_subset _ _
  have hw : W ⊆ B := filter_subset _ _
  have hc : Y.card * (2 * d) ≤ Z.card := by
    refine charge hi (fun x h => hm x (hy h)) ?_
    intro x hxy
    obtain ⟨b, hf⟩ := (mem_filter.mp hxy).2
    refine ⟨piece g p A x b, filter_subset _ _, hpiece x (hy hxy) b, ?_⟩
    intro a ha haB
    by_contra haZ
    obtain ⟨hag, hap⟩ := mem_fiber.mp ha
    exact hf ⟨a, mem_filter.mpr ⟨haB, haZ⟩, (mem_fiber.mp hag).2, hap⟩
  have hyk : Y.card ≤ K / 2 := by
    rw [← Nat.mul_assoc] at hc
    have := Nat.le_of_mul_le_mul_right (hc.trans hz) hd
    omega
  refine ⟨Y, hy, hyk, W, hw.trans (hb.trans (filter_subset _ _)),
    fun _ ha _ hb => hi (hw ha) (hw hb), fun _ ha => (mem_filter.mp ha).2, ?_, ?_⟩
  · intro x hx' b
    obtain ⟨hxX, hxY⟩ := mem_sdiff.mp hx'
    by_contra hnone
    exact hxY (mem_filter.mpr ⟨hxX, b, hnone⟩)
  · exact fun V hV => hout V (hV.trans (image_subset_image hw))

end Pieces

section Rows

variable {R : Type*} [DecidableEq R] [DecidableEq N] [DecidableEq P]
  {M : R → N → Finset P} {X Y : Finset N} {U V L : Finset R} {d k K : ℕ}

/-- The distinct pieces marked at x by at least one row of U. -/
def touched (M : R → N → Finset P) (U : Finset R) (x : N) :=
  U.biUnion fun r => M r x

/-- A simultaneous assignment of one distinct row per requested piece.
The values of the assignment outside the requested names are irrelevant. -/
def Serves (M : R → N → Finset P) (X : Finset N) (U : Finset R) : Prop :=
  ∃ row : N → P → R, (∀ x ∈ X, ∀ b, row x b ∈ U ∧ b ∈ M (row x b) x) ∧
    ∀ x ∈ X, ∀ b, ∀ y ∈ X, ∀ c, row x b = row y c → x = y ∧ b = c

omit [DecidableEq R] [DecidableEq N] in
/-- The used rows can be taken from U. A bound for the union of the marks
of U holds for any choice of the rows inside it. -/
theorem touched_mono (M : R → N → Finset P) (h : U ⊆ V) (x : N) :
    touched M U x ⊆ touched M V x := by
  intro b hb
  obtain ⟨r, hr, hm⟩ := mem_biUnion.mp hb
  exact mem_biUnion.mpr ⟨r, h hr, hm⟩

omit [DecidableEq N] in
theorem touched_union (M : R → N → Finset P) (U V : Finset R) (x : N) :
    (touched M (U ∪ V) x).card ≤ (touched M U x).card + (touched M V x).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro b hb
  obtain ⟨r, hr, hm⟩ := mem_biUnion.mp hb
  rcases mem_union.mp hr with hr | hr
  · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨r, hr, hm⟩))
  · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨r, hr, hm⟩))

omit [DecidableEq P] in
/-- The assignments from two disjoint pools can be concatenated. -/
theorem Serves.join (h₁ : Serves M (X \ Y) U) (h₂ : Serves M Y V)
    (dis : ∀ r ∈ U, r ∉ V) : Serves M X (U ∪ V) := by
  obtain ⟨a, ha, ia⟩ := h₁
  obtain ⟨b, hb, ib⟩ := h₂
  let row : N → P → R := fun x => if x ∈ Y then b x else a x
  refine ⟨row, ?_, ?_⟩
  · intro x hx c
    by_cases h : x ∈ Y
    · obtain ⟨hr, hm⟩ := hb x h c
      simp only [row, ite_eq_left h]
      exact ⟨mem_union.mpr (.inr hr), hm⟩
    · obtain ⟨hr, hm⟩ := ha x (mem_sdiff.mpr ⟨hx, h⟩) c
      simp only [row, ite_eq_right h]
      exact ⟨mem_union.mpr (.inl hr), hm⟩
  · intro x hx c y hy e he
    by_cases h : x ∈ Y
    · simp only [row, ite_eq_left h] at he
      by_cases h' : y ∈ Y
      · rw [ite_eq_left h'] at he
        exact ib x h c y h' e he
      · rw [ite_eq_right h'] at he
        exact (dis _ (ha y (mem_sdiff.mpr ⟨hy, h'⟩) e).1 (he ▸ (hb x h c).1)).elim
    · simp only [row, ite_eq_right h] at he
      by_cases h' : y ∈ Y
      · rw [ite_eq_left h'] at he
        exact (dis _ (ha x (mem_sdiff.mpr ⟨hx, h⟩) c).1 (he.symm ▸ (hb y h' e).1)).elim
      · rw [ite_eq_right h'] at he
        exact ia x (mem_sdiff.mpr ⟨hx, h⟩) c y (mem_sdiff.mpr ⟨hy, h'⟩) e he

/-- A pool tolerates k lost rows, serves all but K/2 names out of K,
and touches at most 2*d pieces of each outside name. -/
def Stage (M : R → N → Finset P) (V : Finset R) (k K d : ℕ) : Prop :=
  ∀ (L : Finset R), L.card ≤ k → ∀ X : Finset N, X.card ≤ K →
    ∃ Y ⊆ X, Y.card ≤ K / 2 ∧ ∃ U ⊆ V \ L, Serves M (X \ Y) U ∧
      ∀ x ∉ X, (touched M U x).card ≤ 2 * d

end Rows

section Copies

variable {R : Type*} [DecidableEq R] [DecidableEq I] [DecidableEq N] [DecidableEq P]
  {A : Finset S} {X : Finset N} {g : S → N} {p : S → P} {f : S → I}
  {ρ : R → I} {V L : Finset R} {k K d c : ℕ}

/-- Pool marks indexed by the value copied to each row. -/
def marks (g : S → N) (p : S → P) (f : S → I) (A : Finset S) (ρ : R → I)
    (r : R) (x : N) := (fiber g (fiber f A (ρ r)) x).image p

omit [DecidableEq R] in
/-- Every touched piece has a slot hit by a used row. -/
theorem touches_piece (g : S → N) (p : S → P) (f : S → I) (A : Finset S)
    (ρ : R → I) (U : Finset R) (x : N) :
    touched (marks g p f A ρ) U x ⊆ (fiber g (hits f A (U.image ρ)) x).image p := by
  intro b hb
  obtain ⟨r, hr, hm⟩ := mem_biUnion.mp hb
  obtain ⟨a, ha, he⟩ := mem_image.mp hm
  obtain ⟨hf, hg⟩ := mem_fiber.mp ha
  obtain ⟨haA, haf⟩ := mem_fiber.mp hf
  exact mem_image.mpr ⟨a, mem_fiber.mpr
    ⟨mem_hits.mpr ⟨haA, mem_image.mpr ⟨r, hr, haf.symm⟩⟩, hg⟩, he⟩

/-- Every index lost from a pool containing at least c copies of it
charges c distinct row losses. No distribution assumption on losses. -/
theorem copies {J : Finset I} (hc : 0 < c) (hcopies : ∀ i ∈ J, c ≤ (fiber ρ V i).card)
    (hl : L.card ≤ k) (hsize : k ≤ K * d * c) :
    (J \ (V \ L).image ρ).card ≤ K * d := by
  have ht := many_slots (X := J \ (V \ L).image ρ) (A := V) (g := ρ) (k := c)
    (fun i hi => hcopies i (mem_sdiff.mp hi).1)
  have hs : owned ρ V (J \ (V \ L).image ρ) ⊆ L := by
    intro r hr
    obtain ⟨hrV, hrJ⟩ := mem_owned.mp hr
    by_contra hn
    exact (mem_sdiff.mp hrJ).2 (mem_image_of_mem ρ (mem_sdiff.mpr ⟨hrV, hn⟩))
  exact Nat.le_of_mul_le_mul_right
    (((ht.trans (card_le_card hs)).trans hl).trans hsize) hc

/-- The deterministic single-pool conclusion, for any external mark system
agreeing with the specified marks on rows of this pool. -/
theorem Sparse.stage [DecidableEq S] [Nonempty R] {M : R → N → Finset P}
    (h : Sparse g f A K d) (hk : 0 < K) (hd : 0 < d)
    (hpiece : ∀ x : N, ∀ b : P, 4 * d ≤ (piece g p A x b).card)
    (hc : 0 < c) (hcopies : ∀ i ∈ A.image f, c ≤ (fiber ρ V i).card)
    (hsize : k ≤ K * d * c) (hm : ∀ r ∈ V, M r = marks g p f A ρ r) :
    Stage M V k K d := by
  intro L hl X hx
  let Z := A.image f \ (V \ L).image ρ
  have hz : Z.card ≤ K * d := copies hc hcopies hl hsize
  obtain ⟨Y, hy, hyk, W, hw, hi, hsurv, hcover, hout⟩ :=
    h.pass hk hd hx hz (fun x _ => hpiece x)
  let U := (V \ L).filter fun r => ρ r ∈ W.image f
  have hu : U ⊆ V \ L := filter_subset _ _
  have hu' : U.image ρ ⊆ W.image f := by
    intro i hi'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi'
    exact (mem_filter.mp hr).2
  refine ⟨Y, hy, hyk, U, hu, ?_, ?_⟩
  · have pick : ∀ x : N, ∀ b : P, ∃ r : R, x ∈ X \ Y →
        r ∈ U ∧ ∃ a ∈ W, f a = ρ r ∧ g a = x ∧ p a = b := by
      intro x b
      by_cases hxy : x ∈ X \ Y
      · obtain ⟨a, ha, hag, hap⟩ := hcover x hxy b
        have hlive : f a ∈ (V \ L).image ρ := by
          by_contra hn
          exact hsurv a ha (mem_sdiff.mpr ⟨mem_image_of_mem f (hw ha), hn⟩)
        obtain ⟨r, hr, he⟩ := mem_image.mp hlive
        exact ⟨r, fun _ => ⟨mem_filter.mpr ⟨hr, mem_image.mpr ⟨a, ha, he.symm⟩⟩,
          a, ha, he.symm, hag, hap⟩⟩
      · exact ⟨Classical.arbitrary R, fun hx' => (hxy hx').elim⟩
    let row := fun x b => Classical.choose (pick x b)
    have hrow := fun x b => Classical.choose_spec (pick x b)
    refine ⟨row, ?_, ?_⟩
    · intro x hxy b
      obtain ⟨hr, a, ha, haf, hag, hap⟩ := hrow x b hxy
      refine ⟨hr, ?_⟩
      rw [hm _ (mem_sdiff.mp (hu hr)).1]
      exact mem_image.mpr ⟨a, mem_fiber.mpr ⟨mem_fiber.mpr ⟨hw ha, haf⟩, hag⟩, hap⟩
    · intro x hxy b y hyx e he
      obtain ⟨_, a, ha, haf, hag, hap⟩ := hrow x b hxy
      obtain ⟨_, t, ht, htf, htg, htp⟩ := hrow y e hyx
      have hat := hi ha ht (haf.trans ((congrArg ρ he).trans htf.symm))
      subst t
      exact ⟨hag.symm.trans htg, hap.symm.trans htp⟩
  · intro x hx'
    have hsub : touched M U x ⊆ touched (marks g p f A ρ) U x := by
      intro b hb
      obtain ⟨r, hr, hb'⟩ := mem_biUnion.mp hb
      rw [hm _ (mem_sdiff.mp (hu hr)).1] at hb'
      exact mem_biUnion.mpr ⟨r, hr, hb'⟩
    have hc' := card_le_card (hsub.trans (touches_piece g p f A ρ U x))
    exact (hc'.trans card_image_le).trans (hout _ hu' x hx')

end Copies

section Pools

variable {R : Type*} [Nonempty R] [DecidableEq R] [DecidableEq N] [DecidableEq P]
  {M : R → N → Finset P} {pool : ℕ → Finset R} {X : Finset N} {L V : Finset R}
  {k K d m : ℕ}

/-- The cap vanishes after m halvings. The pool properties can be applied
to any order of fixed disjoint pools, with the same adversarial losses in all. -/
theorem cascade (hcap : K < 2 ^ m) (hV : ∀ j < m, pool j ⊆ V)
    (hdis : ∀ j < m, ∀ i < j, ∀ r ∈ pool j, r ∉ pool i)
    (hs : ∀ j < m, 0 < K / 2 ^ j → Stage M (pool j) k (K / 2 ^ j) d)
    (hl : L.card ≤ k) (hx : X.card ≤ K) :
    ∃ U ⊆ V \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (2 * d) := by
  induction m generalizing V pool X K with
  | zero =>
    rw [pow_zero] at hcap
    have hX : X = ∅ := card_eq_zero.mp (by omega)
    subst X
    exact ⟨∅, empty_subset _, ⟨fun _ _ => Classical.arbitrary R, by simp, by simp⟩,
      by simp [touched]⟩
  | succ m ih =>
    by_cases h0 : K = 0
    · have hX : X = ∅ := card_eq_zero.mp (by omega)
      subst X
      exact ⟨∅, empty_subset _, ⟨fun _ _ => Classical.arbitrary R, by simp, by simp⟩,
        by simp [touched]⟩
    have hstage : Stage M (pool 0) k K d := by
      simpa using hs 0 (Nat.zero_lt_succ _) (by simp [Nat.pos_of_ne_zero h0])
    obtain ⟨Y, hy, hyk, U, hu, hsu, htu⟩ := hstage L hl X hx
    have hcap' : K / 2 < 2 ^ m := by
      rw [pow_succ] at hcap
      omega
    let W := V \ pool 0
    let ps := fun j => pool (j+1)
    have hw : ∀ j < m, ps j ⊆ W := by
      intro j hj r hr
      have hj' := Nat.succ_lt_succ hj
      exact mem_sdiff.mpr ⟨hV _ hj' hr, hdis _ hj' 0 (Nat.zero_lt_succ j) r hr⟩
    have hsep : ∀ j < m, ∀ i < j, ∀ r ∈ ps j, r ∉ ps i :=
      fun _ hj _ hi => hdis _ (Nat.succ_lt_succ hj) _ (Nat.succ_lt_succ hi)
    have hs' : ∀ j < m, 0 < K / 2 / 2 ^ j → Stage M (ps j) k (K / 2 / 2 ^ j) d := by
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hs _ (Nat.succ_lt_succ hj)
    obtain ⟨U', hu', hsu', htu'⟩ := ih hcap' hw hsep hs' hyk
    have hsub : U ∪ U' ⊆ V \ L :=
      union_subset (hu.trans (sdiff_subset_sdiff (hV _ (Nat.zero_lt_succ _)) (Subset.refl _)))
        (hu'.trans (sdiff_subset_sdiff sdiff_subset (Subset.refl _)))
    have hd : ∀ r ∈ U, r ∉ U' :=
      fun _ hr hr' => (mem_sdiff.mp (mem_sdiff.mp (hu' hr')).1).2 (mem_sdiff.mp (hu hr)).1
    refine ⟨_, hsub, hsu.join hsu' hd, ?_⟩
    intro x hnx
    have ht := touched_union M U U' x
    have h1 := htu x hnx
    have h2 := htu' x (fun h => hnx (hy h))
    rw [Nat.succ_mul]
    omega

/-- Deterministic sparse allocation. The slot table and the replication map
can differ across pools. Each active pool needs a sparse table and sufficiently
many copies of each index. A single fixed mark system works for every loss
pattern and every request set, with no restriction on how they are selected. -/
theorem allocation [DecidableEq S] [DecidableEq I]
    (g : S → N) (p : S → P) (A : Finset S) (f : ℕ → S → I) (ρ : ℕ → R → I)
    (c : ℕ → ℕ) (hd : 0 < d) (hcap : k < 2 ^ m)
    (hV : ∀ j < m, pool j ⊆ V)
    (hdis : ∀ j < m, ∀ i < j, ∀ r ∈ pool j, r ∉ pool i)
    (hpiece : ∀ x : N, ∀ b : P, 4 * d ≤ (piece g p A x b).card)
    (hs : ∀ j < m, 0 < k / 2 ^ j →
      Sparse g (f j) A (k / 2 ^ j) d ∧ 0 < c j ∧
      (∀ i ∈ A.image (f j), c j ≤ (fiber (ρ j) (pool j) i).card) ∧
      k ≤ (k / 2 ^ j) * d * c j) :
    ∃ M : R → N → Finset P, ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
      ∃ U ⊆ V \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (2 * d) := by
  classical
  have hpick : ∀ r, ∃ i : ℕ, ∀ j < m, r ∈ pool j → i = j := by
    intro r
    by_cases hr : ∃ i < m, r ∈ pool i
    · obtain ⟨i, hi, hri⟩ := hr
      refine ⟨i, ?_⟩
      intro j hj hrj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hdis j hj i hij r hrj hri).elim
      · exact hij
      · exact (hdis i hi j hij r hri hrj).elim
    · exact ⟨0, fun j hj hrj => (hr ⟨j, hj, hrj⟩).elim⟩
  let a := fun r => Classical.choose (hpick r)
  let M := fun r => marks g p (f (a r)) A (ρ (a r)) r
  have ht : ∀ j < m, 0 < k / 2 ^ j → Stage M (pool j) k (k / 2 ^ j) d := by
    intro j hj hk
    obtain ⟨h, hc, hcopies, hsize⟩ := hs j hj hk
    apply h.stage hk hd hpiece hc hcopies hsize
    intro r hr
    have e : a r = j := Classical.choose_spec (hpick r) j hj hr
    simp only [M, e]
  exact ⟨M, fun _ hl _ hx => cascade hcap hV hdis ht hl hx⟩

end Pools

end MaximumTransversals.Peeling
end

-- Expansion
section
/-
Existence of a family of incidences satisfying many expansion
conditions at once. A choice is a function from the incidence slots
I to the ordinary indices R. The input inequality is a finite sum,
estimated in the proof of the mask lemma.
-/

open Finset
namespace MaximumTransversals.Expansion
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

/- Pick one occurrence of each value. When a collision bound fails,
there are j slots T disjoint from all the picked occurrences. -/
omit [Fintype I] [Fintype R] in
lemma repeated (A : Finset I) (f : I → R) (j : ℕ)
    (many : (A.image f).card + j ≤ A.card) :
    ∃ T ∈ A.powersetCard j, ∀ i ∈ T, ∃ u ∈ A \ T, f u = f i := by
  let W := A.image f
  have rep (v : W) : ∃ u ∈ A, f u = v.val := mem_image.mp v.property
  choose pick pin eq using rep
  let D := W.attach.image pick
  have small : D.card ≤ W.card := (card_image_le).trans card_attach.le
  have cover : j ≤ (A \ D).card := by
    have := card_sdiff_add_card_inter A D
    have h : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
    change W.card + j ≤ A.card at many
    omega
  obtain ⟨T,ts,n⟩ := exists_subset_card_eq cover
  refine ⟨T,mem_powersetCard.mpr ⟨ts.trans sdiff_subset,n⟩,?_⟩
  intro i hi
  let v : W := ⟨f i,mem_image_of_mem f (mem_sdiff.mp (ts hi)).1⟩
  have h : pick v ∈ D := mem_image.mpr ⟨v,mem_attach _ _,rfl⟩
  exact ⟨pick v,mem_sdiff.mpr ⟨pin v,fun hx => (mem_sdiff.mp (ts hx)).2 h⟩,eq v⟩

def group (R : Type) [Fintype R] [DecidableEq R] (A T : Finset I) :
    Finset (I → R) :=
  univ.filter (fun f => ∀ i ∈ T, ∃ u ∈ A \ T, f u = f i)

/- Keep all values outside T, and encode each slot in T by a pointer
to a matching slot in A outside T. -/
lemma encode (A T : Finset I) :
    (group R A T).card ≤ (Fintype.card R)^(Fintype.card I-T.card) * A.card^T.card := by
  classical
  let H := group R A T
  have choosePtr (w : H) (i : T) : ∃ u : A, u.val ∉ T ∧ w.val u.val = w.val i.val := by
    obtain ⟨u,hu,eq⟩ := (mem_filter.mp w.property).2 i.val i.property
    exact ⟨⟨u,(mem_sdiff.mp hu).1⟩,(mem_sdiff.mp hu).2,eq⟩
  choose ptr away eq using choosePtr
  let outside := Tᶜ
  let code (w : H) : (↑outside → R) × (↑T → ↑A) :=
    (fun i => w.val i.val,ptr w)
  have inj : Function.Injective code := by
    intro w z same
    have off (i : I) (h : i ∉ T) : w.val i = z.val i :=
      congrFun (congrArg Prod.fst same) ⟨i,mem_compl.mpr h⟩
    have keys (i : T) : ptr w i = ptr z i := congrFun (congrArg Prod.snd same) i
    apply Subtype.ext
    funext i
    by_cases h : i ∈ T
    · let j : T := ⟨i,h⟩
      change w.val j.val = z.val j.val
      rw [←eq w j,←eq z j,off _ (away w j),keys j]
    · exact off i h
  have sz := Fintype.card_le_of_injective code inj
  simpa [H,outside,Fintype.card_prod,card_compl] using sz

def bad (R : Type) [Fintype R] [DecidableEq R] (A : Finset I) (j : ℕ) : Finset (I → R) :=
  univ.filter (fun f => (A.image f).card + j < A.card)

theorem one_condition (A : Finset I) (j : ℕ) :
    (bad R A j).card ≤ A.card.choose j *
      ((Fintype.card R)^(Fintype.card I-j) * A.card^j) := by
  have sub : bad R A j ⊆ (A.powersetCard j).biUnion (group R A) := by
    intro f hf
    obtain ⟨T,ht,tg⟩ := repeated A f j (mem_filter.mp hf).2.le
    exact mem_biUnion.mpr ⟨T,ht,mem_filter.mpr ⟨mem_univ _,tg⟩⟩
  apply le_trans ((card_le_card sub).trans card_biUnion_le)
  calc
    _ ≤ ∑ _T ∈ A.powersetCard j,
        (Fintype.card R)^(Fintype.card I-j) * A.card^j := by
      apply sum_le_sum
      intro T ht
      simpa only [(mem_powersetCard.mp ht).2] using encode (R := R) A T
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_powersetCard]

/-- Joint choice. For every condition z, A z is the set of slots in that
condition. Its |A z| values may lose at most j z distinct neighbours. -/
theorem exists_expanding {Z : Type} (tests : Finset Z)
    (A : Z → Finset I) (j : Z → ℕ)
    (count : (∑ z ∈ tests, (A z).card.choose (j z) *
        ((Fintype.card R)^(Fintype.card I-j z) * (A z).card^(j z))) <
      (Fintype.card R)^(Fintype.card I)) :
    ∃ f : I → R, ∀ z ∈ tests, (A z).card ≤ ((A z).image f).card + j z := by
  classical
  have few : (tests.biUnion (fun z => bad R (A z) (j z))).card <
      (univ : Finset (I → R)).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans
      (sum_le_sum (fun z _ => one_condition (R := R) (A z) (j z)))) ?_
    simpa using count
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨f,?_⟩
  intro z hz
  by_contra! h
  exact good (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end MaximumTransversals.Expansion
end

-- TrialCount
section
/-
A finite integer estimate for the global incidence union bound.
It applies to the larger cell count N ≤ y^256 in the passage proof.
Cancel the m in the number of m-sets against m of the repeated slots.
This avoids logarithms and bounds on the base of natural logarithms.
-/

namespace MaximumTransversals.Trials.Count

/-- A coarse factorial estimate by cutting the product in half. -/
lemma factorial (k : ℕ) : k^k ≤ 8^k * k.factorial := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k < 2
    · rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> decide
    let a := (k+1)/2
    have low : k ≤ 2*a := by unfold a; omega
    have lt : a < k := by unfold a; omega
    have hi : k+3*a ≤ 3*k := by unfold a; omega
    have fact : a.factorial * a^(k-a) ≤ k.factorial := by
      have h : a^(k-a) ≤ k.descFactorial (k-a) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _)
      have eq := Nat.factorial_mul_descFactorial (Nat.sub_le k a)
      rw [show k-(k-a)=a by omega] at eq
      exact (Nat.mul_le_mul_left _ h).trans_eq eq
    have two : 2^k * 8^a ≤ (8:ℕ)^k := by
      rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hi
    calc
      _ ≤ (2*a)^k := Nat.pow_le_pow_left low _
      _ = 2^k * (a^a * a^(k-a)) := by rw [mul_pow,← pow_add,Nat.add_sub_of_le lt.le]
      _ ≤ 2^k * ((8^a * a.factorial) * a^(k-a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (ih a lt))
      _ = (2^k * 8^a) * (a.factorial * a^(k-a)) := by ring
      _ ≤ _ := Nat.mul_le_mul two fact

lemma choose_bound (n k : ℕ) : n.choose k * k^k ≤ (8*n)^k := by
  calc
    _ ≤ n.choose k * (8^k * k.factorial) := Nat.mul_le_mul_left _ (factorial k)
    _ = 8^k * (k.factorial * n.choose k) := by ring
    _ ≤ _ := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

lemma choose_slots {v j z : ℕ} (pos : 0 < j) (eq : v = 4*z*j) :
    v.choose j ≤ (32*z)^j := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j^j by positivity)
  apply (choose_bound v j).trans
  rw [← mul_pow,eq]
  exact le_of_eq (by ring)

/-- Slot factor h=D/4. The exponential bit length h pays for the
larger cell count, the number of names and the two object scales. -/
lemma exponential_room {t : ℕ} (ht : 16 ≤ t) : 13 + 253*t ≤ 2^(t-2) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have e : t+1-2 = (t-2)+1 := by omega
    rw [e,pow_succ]
    omega

lemma room {M N U K D z h ℓ t : ℕ}
    (ht : 16 ≤ t) (hd : D = 2^t) (factor : D = 4*h)
    (wide : 8*ℓ ≤ D) (names : U ≤ K*2^(2*ℓ))
    (tables : N ≤ D^256) (objects : M ≤ N*U*D^4) (scale : z ≤ D^4) :
    2048*z^2*M*D ≤ (K*D^16)*4^(h-1) := by
  have high : 13 + 253*t ≤ h := by
    have q := exponential_room ht
    have eq : 2^(t-2)*4 = D := by
      rw [show 4=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega),hd]
    omega
  have fit : 11+253*t+2*ℓ ≤ 2*(h-1) := by omega
  have bound : 2048*D^253*2^(2*ℓ) ≤ 4^(h-1) := by
    rw [hd,show 2048=2^11 by decide,← pow_mul,Nat.mul_comm t 253,
      ← pow_add,← pow_add,show 4=2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) fit
  calc
    _ ≤ 2048*(D^4)^2 * (D^256 * (K*2^(2*ℓ)) * D^4) * D := by
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _))
        (objects.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul tables names)))
    _ = K*D^16 * (2048*D^253*2^(2*ℓ)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

/-- The factor 8^m moves to the left to avoid fractions. M is the
number of available objects in this test, v=zDm their slot count.
The two tests per stage use z=1 and z=w. -/
theorem one_size {M v j z D h m S total : ℕ}
    (pos : 0 < m) (hp : 0 < h) (zp : 0 < z)
    (factor : D = 4*h) (eq : v = z*D*m) (cut : j = h*m)
    (small : 200*z^2*v ≤ S) (fits : j ≤ total)
    (enough : 2048*z^2*M*D ≤ S*4^(h-1)) :
    8^m * (M.choose m * (v.choose j * (S^(total-j) * v^j))) ≤ S^total := by
  have slots := choose_slots (v := v) (j := j) (z := z) (by rw [cut]; positivity)
    (by rw [eq,factor,cut]; ring)
  let A := 32*z*v
  have sparse : 4*A ≤ S := by
    have scale : z ≤ z^2 := by simpa using Nat.pow_le_pow_right zp (show 1 ≤ 2 by decide)
    unfold A
    linarith [Nat.mul_le_mul_right v scale]
  have front : 8^m * M.choose m * A^m ≤ (S*4^(h-1))^m := by
    calc
      _ = (M.choose m * m^m) * (8*(32*z*z*D))^m := by
        unfold A; rw [eq]; simp only [mul_pow]; ring
      _ ≤ (8*M)^m * (8*(32*z*z*D))^m :=
        Nat.mul_le_mul_right _ (choose_bound _ _)
      _ = (2048*z^2*M*D)^m := by rw [← mul_pow]; ring
      _ ≤ _ := Nat.pow_le_pow_left enough _
  have split : j = m + (h-1)*m := by
    calc
      _ = (1+(h-1))*m := by rw [cut,Nat.add_sub_of_le hp]
      _ = _ := by ring
  have core : 8^m * M.choose m * A^j ≤ S^j := by
    rw [split,pow_add,pow_add,← mul_assoc]
    calc
      _ ≤ (S*4^(h-1))^m * A^((h-1)*m) := Nat.mul_le_mul_right _ front
      _ = S^m * (4*A)^((h-1)*m) := by rw [mul_pow,← pow_mul,mul_pow (4:ℕ) A]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sparse _)
  calc
    _ ≤ 8^m * (M.choose m * ((32*z)^j * (S^(total-j) * v^j))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ slots))
    _ = (8^m * M.choose m * A^j) * S^(total-j) := by
      unfold A; rw [mul_pow (32*z)]; ring
    _ ≤ S^j * S^(total-j) := Nat.mul_le_mul_right _ core
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le fits]

end MaximumTransversals.Trials.Count
end

-- SparseTables
section
/-!
# Sparse marks for a single pool

The finite counting argument supplies the slot table used in
'MaximumTransversals.Peeling.allocation'. There are D = 1000*R slots per
piece, U ≤ 2^R names, w pieces per name, K requests at the pool, and
K*w^4*D possible indices. We use only exact natural-number inequalities.
-/

open Finset
namespace MaximumTransversals.Peeling

namespace SparseTables

/-- At one size m, the extra factor U+1 pays for the union over sizes.
Even the elementary estimate U^m for the number of m-sets suffices. -/
theorem name_factor {R m U : ℕ} (hr : 0 < R) (hm : 0 < m) (hu : U ≤ 2^R) :
    (U+1) * U.choose m ≤ 2^(m * (250*R)) := by
  have ha : U+1 ≤ 2^(R+1) := by
    rw [pow_succ]
    have : 0 < 2^R := by positivity
    omega
  calc
    _ ≤ 2^(R+1) * (2^R)^m :=
      Nat.mul_le_mul ha ((Nat.choose_le_pow U m).trans (Nat.pow_le_pow_left hu m))
    _ = 2^(R+1+R*m) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h : R ≤ R*m := by simpa using Nat.mul_le_mul_left R hm
      rw [show m * (250 * R) = 250 * (R*m) by ring]
      omega

/-- The deletion cost including the factor 2 per deleted slot available
to pay for all choices of names. -/
theorem deletion_factor {K w D m : ℕ} (hw : 32 ≤ w) (hcap : m ≤ 2*K) :
    2 * (32*w) * (m * (w*D)) ≤ K*w^4*D := by
  have hw2 : 128 ≤ w^2 := by
    exact (by decide : 128 ≤ 32^2).trans (Nat.pow_le_pow_left hw _)
  calc
    _ ≤ 2 * (32*w) * (2*K * (w*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcap)
    _ = 128 * (K*w^2*D) := by ring
    _ ≤ w^2 * (K*w^2*D) := Nat.mul_le_mul_right _ hw2
    _ = _ := by ring

/-- The count of bad tables at a fixed size, summed over all name sets
of that size, is at most 1/(U+1) of all tables. -/
theorem one_size {U w R K D v j m I L : ℕ}
    (hw : 32 ≤ w) (hr : 0 < R) (hu : U ≤ 2^R)
    (hm : 0 < m) (hcap : m ≤ 2*K) (hD : D = 1000*R)
    (hv : v = m * (w*D)) (hj : j = m * (250*R)) (hfit : j ≤ L)
    (hi : I = K*w^4*D) :
    (U+1) * (U.choose m * (v.choose j * (I^(L-j) * v^j))) ≤ I^L := by
  have names : (U+1) * U.choose m ≤ 2^j := hj.symm ▸ name_factor hr hm hu
  have slots : v.choose j ≤ (32*w)^j :=
    Trials.Count.choose_slots (by rw [hj]; positivity) (by rw [hj, hv, hD]; ring)
  have room : 2 * (32*w) * v ≤ I := by
    rw [hv, hi]
    exact deletion_factor hw hcap
  calc
    _ = ((U+1) * U.choose m) * (v.choose j * (I^(L-j) * v^j)) := by rw [mul_assoc]
    _ ≤ 2^j * ((32*w)^j * (I^(L-j) * v^j)) :=
      Nat.mul_le_mul names (Nat.mul_le_mul_right _ slots)
    _ = (2 * (32*w) * v)^j * I^(L-j) := by
      rw [mul_pow (2 * (32*w)), mul_pow 2]
      ring
    _ ≤ I^j * I^(L-j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hfit]

/-- Group the tests by the size of the name set. There are at most U
nonempty sizes. This form of the union bound requires no division. -/
theorem sum_lt {N : Type} [Fintype N]
    (tests : Finset (Finset N)) (cost : ℕ → ℕ) {T : ℕ}
    (ht : 0 < T) (pos : ∀ X ∈ tests, 0 < X.card)
    (hc : ∀ X ∈ tests, (Fintype.card N+1) *
      ((Fintype.card N).choose X.card * cost X.card) ≤ T) :
    (∑ X ∈ tests, cost X.card) < T := by
  classical
  let U := Fintype.card N
  let key := fun X : Finset N => X.card-1
  have maps : ∀ X ∈ tests, key X ∈ range U := by
    intro X hx
    have hu : X.card ≤ U := card_le_univ X
    have hp := pos X hx
    exact mem_range.mpr (by unfold key; omega)
  have bound (i : ℕ) :
      (U+1) * (∑ X ∈ tests with key X = i, cost X.card) ≤ T := by
    let B := tests.filter fun X => key X = i
    change (U+1) * (∑ X ∈ B, cost X.card) ≤ T
    rcases B.eq_empty_or_nonempty with hB|hB
    · simp [hB]
    obtain ⟨Y, hy⟩ := hB
    obtain ⟨hy', hyi⟩ := mem_filter.mp hy
    have hs : ∀ X ∈ B, X.card = Y.card := by
      intro X hx
      obtain ⟨hx', hxi⟩ := mem_filter.mp hx
      have hxp := pos X hx'
      have hyp := pos Y hy'
      unfold key at hxi hyi
      omega
    have sub : B ⊆ (univ : Finset N).powersetCard Y.card :=
      fun X hx => mem_powersetCard.mpr ⟨subset_univ X, hs X hx⟩
    have hcard : B.card ≤ U.choose Y.card := by
      simpa only [card_powersetCard, card_univ] using card_le_card sub
    rw [sum_const_nat (m := cost Y.card) (fun X hx => congrArg cost (hs X hx))]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)).trans (hc Y hy')
  have hsum : (U+1) * (∑ X ∈ tests, cost X.card) ≤ U * T := by
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    exact (sum_le_sum (fun i _ => bound i)).trans_eq (by rw [sum_const, Nat.nsmul_eq_mul, card_range])
  by_contra! h
  have hbad := (Nat.mul_le_mul_left (U+1) h).trans hsum
  rw [Nat.succ_mul] at hbad
  omega

end SparseTables

/-- A sparse table for one pool. In the application, every name is split
into w pieces of D slots each. The existence argument itself needs only
the total number of slots per name. -/
theorem exists_sparse {S N : Type} [Fintype S] [Fintype N] [DecidableEq S] [DecidableEq N]
    {w R K D : ℕ} (g : S → N) (A : Finset S)
    (hw : 32 ≤ w) (hr : 0 < R) (hu : Fintype.card N ≤ 2^R) (hk : 0 < K)
    (hD : D = 1000*R) (size : ∀ x : N, (fiber g A x).card = w * D) :
    ∃ f : S → Fin (K*w^4*D), Sparse g f A K (250*R) := by
  let tests : Finset (Finset N) := univ.filter fun X => 0 < X.card ∧ X.card ≤ 2*K
  let slots := fun X : Finset N => owned g A X
  let j := fun X : Finset N => X.card * (250*R)
  let I := K*w^4*D
  let L := Fintype.card S
  let v := fun m => m * (w*D)
  let t := fun m => m * (250*R)
  let cost := fun m => (v m).choose (t m) * (I^(L-t m) * (v m)^(t m))
  have hs : ∀ X : Finset N, (slots X).card = v X.card := by
    intro X
    exact (sum_fibers g A X).symm.trans (sum_const_nat (fun x _ => size x))
  have hd : 0 < D := by omega
  have hi : 0 < I := by unfold I; positivity
  have hfit : ∀ X : Finset N, t X.card ≤ L := by
    intro X
    have h : 250*R ≤ w*D := by
      have hw' : 1 ≤ w := by omega
      have h' := Nat.mul_le_mul_right D hw'
      omega
    exact (Nat.mul_le_mul_left X.card h).trans ((hs X).symm.le.trans (card_le_univ _))
  have hc : (∑ X ∈ tests, cost X.card) < I^L := by
    refine SparseTables.sum_lt tests cost (by positivity)
      (fun X hx => (mem_filter.mp hx).2.1) ?_
    intro X hx
    obtain ⟨hp, ht⟩ := (mem_filter.mp hx).2
    exact SparseTables.one_size hw hr hu hp ht hD rfl rfl (hfit X) rfl
  have count : (∑ X ∈ tests, (slots X).card.choose (j X) *
      (Fintype.card (Fin I) ^ (L - j X) * (slots X).card ^ (j X))) <
      Fintype.card (Fin I) ^ L := by
    simp only [Fintype.card_fin, hs]
    exact hc
  obtain ⟨f, hf⟩ := Expansion.exists_expanding (R := Fin I) tests slots j count
  refine ⟨f, ?_⟩
  intro X hx
  by_cases hp : 0 < X.card
  · exact hf X (mem_filter.mpr ⟨mem_univ _, hp, hx⟩)
  · have hz : X.card = 0 := by omega
    have hzero : (owned g A X).card = 0 := by
      simpa only [v, hz, zero_mul] using hs X
    rw [hzero]
    exact Nat.zero_le _

end MaximumTransversals.Peeling
end

-- PoolSizes
section
/-
Simple replication with disjoint pools. At step j, take two to the
power j+1 copies of each index. This costs at most 2*k*W rows per
step, also when the number of requests is odd.
-/

namespace MaximumTransversals.Peeling
open Finset
variable {R S N P : Type}

theorem split_pools [Fintype R] [DecidableEq R] {m v : ℕ}
    (room : m * v ≤ Fintype.card R) :
    ∃ pool : ℕ → Finset R, (∀ j < m, (pool j).card = v) ∧
      ∀ j < m, ∀ i < j, ∀ r ∈ pool j, r ∉ pool i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin m × Fin v) (β := R) (by simpa using room)
  let take := fun (j : Fin m) (t : Fin v) => e (j,t)
  let pool (j : ℕ) := if h : j < m then univ.image (take ⟨j,h⟩) else ∅
  refine ⟨pool, ?_, ?_⟩
  · intro j hj
    have inj : Function.Injective (take ⟨j,hj⟩) := by
      intro a b eq
      exact congrArg Prod.snd (e.injective eq)
    simp only [pool, hj, ↓reduceDIte, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro j hj i hi r h h'
    have lt := hi.trans hj
    simp only [pool, hj, lt, ↓reduceDIte] at h h'
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,eq⟩ := mem_image.mp h'
    exact hi.ne (congrArg (fun z => z.1.val) (e.injective eq))

theorem distribute_pool [DecidableEq R] (Q : Finset R) (v c : ℕ)
    (room : v*c ≤ Q.card) :
    ∃ ρ : R → ℕ, ∀ i < v, c ≤ (fiber ρ Q i).card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin v × Fin c) (β := Q) (by simpa using room)
  let ρ (r : R) : ℕ := if h : ∃ t, (e t).val = r then h.choose.1.val else 0
  refine ⟨ρ,?_⟩
  intro i hi
  let a : Fin v := ⟨i,hi⟩
  let get := fun (j : Fin c) => (e (a,j)).val
  have inj : Function.Injective get := by
    intro x y he
    exact congrArg Prod.snd (e.injective (Subtype.ext he))
  have sub : univ.image get ⊆ fiber ρ Q i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_fiber.mpr ⟨(e (a,j)).property,?_⟩
    have has : ∃ t, (e t).val = get j := ⟨(a,j),rfl⟩
    have same := e.injective (show e has.choose = e (a,j) from Subtype.ext has.choose_spec)
    simp only [ρ, has, ↓reduceDIte, same]
    rfl
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem replication {k j W d : ℕ} (h : 0 < k/2^j) (pos : 0 < d) :
    (k / 2^j * W) * 2^(j+1) ≤ 2*k*W ∧ k ≤ k / 2^j * d * 2^(j+1) := by
  have q : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have eu := Nat.div_add_mod k (2^j)
  have rem := Nat.mod_lt k q
  have low := Nat.mul_le_mul_left (2^j) (show 1 ≤ k/2^j from h)
  rw [Nat.mul_one] at low
  constructor
  · calc
      _ = 2*(2^j * (k/2^j))*W := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  · calc
      k ≤ 2*(2^j * (k/2^j)) := by omega
      _ = k / 2^j * 1 * 2^(j+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pos)

/-- Once a table is available for each positive capacity, the stated
row budget suffices for a single mark system against all losses. -/
theorem of_tables [Fintype R] [DecidableEq R] [Nonempty R]
    [DecidableEq S] [DecidableEq N] [DecidableEq P]
    {m k W d : ℕ} (g : S → N) (p : S → P) (A : Finset S)
    (hd : 0 < d) (cap : k < 2 ^ m) (room : m * (2*k*W) ≤ Fintype.card R)
    (many : ∀ x : N, ∀ b : P, 4*d ≤ (piece g p A x b).card)
    (tables : ∀ K : ℕ, 0 < K → ∃ f : S → Fin (K*W), Sparse g f A K d) :
    ∃ M : R → N → Finset P, ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
      ∃ U ⊆ univ \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (2*d) := by
  obtain ⟨pool,size,dis⟩ := split_pools room
  have build (j : ℕ) : ∃ (f : S → ℕ) (ρ : R → ℕ),
      j < m → 0 < k / 2^j →
        Sparse g f A (k / 2^j) d ∧ 0 < 2^(j+1) ∧
        (∀ i ∈ A.image f, 2^(j+1) ≤ (fiber ρ (pool j) i).card) ∧
        k ≤ (k/2^j)*d*2^(j+1) := by
    by_cases ok : j < m ∧ 0 < k / 2^j
    · obtain ⟨hj,hk⟩ := ok
      obtain ⟨s,t⟩ := tables _ hk
      obtain ⟨l,r⟩ := replication (W := W) hk hd
      obtain ⟨ρ,hρ⟩ := distribute_pool (pool j) _ _ (l.trans_eq (size j hj).symm)
      refine ⟨Fin.val ∘ s,ρ,fun _ _ => ⟨?_,Nat.pow_pos (by decide),?_,r⟩⟩
      · intro Y hY
        rw [← image_image,card_image_of_injective _ Fin.val_injective]
        exact t Y hY
      · intro i hi
        obtain ⟨x,_,rfl⟩ := mem_image.mp hi
        exact hρ _ (s x).isLt
    · exact ⟨fun _ => 0,fun _ => 0,fun hj hk => (ok ⟨hj,hk⟩).elim⟩
  choose f ρ hf using build
  exact allocation g p A f ρ (fun j => 2^(j+1)) hd cap
    (fun j _ => subset_univ (pool j)) dis many hf

/-- The sparse allocation lemma with numerical hypotheses only.
R is the type of rows, N the names, P the pieces per name.
Use m pools and D = 1000*m slots per piece. The conclusion even
improves the outside bound and needs only a factor 2 in the row count. -/
theorem sparse_allocation (R N P : Type) [Fintype R] [Fintype N] [Fintype P]
    [DecidableEq R] [DecidableEq N] [DecidableEq P]
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cap : k < 2 ^ m)
    (names : Fintype.card N ≤ 2 ^ m) (wide : 32 ≤ Fintype.card P)
    (room : 2*m*k*(Fintype.card P)^4*(1000*m) ≤ Fintype.card R) :
    ∃ M : R → N → Finset P, ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
      ∃ U ⊆ univ \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (500*m) := by
  let D := 1000*m
  let w := Fintype.card P
  let W := w^4*D
  let S := N × P × Fin D
  let g (t : S) := t.1
  let p (t : S) := t.2.1
  have pos : 0 < Fintype.card P := by omega
  let _ : Nonempty R := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) room)
  have size (x : N) : (fiber g univ x).card = w * D := by
    let row := fun a : P × Fin D => (x,a)
    have inj : Function.Injective row := fun _ _ e => congrArg Prod.snd e
    have eq : fiber g univ x = univ.image row := by
      ext ⟨a,b,c⟩
      constructor
      · intro h
        have eq : a = x := (mem_fiber.mp h).2
        exact mem_image.mpr ⟨(b,c),mem_univ _,by rw [eq]⟩
      · intro h
        obtain ⟨t,_,eq⟩ := mem_image.mp h
        exact mem_fiber.mpr ⟨mem_univ _,(congrArg Prod.fst eq).symm⟩
    rw [eq,card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin]
  have many (x : N) (b : P) : 4*(250*m) ≤ (piece g p univ x b).card := by
    let slot := fun t : Fin D => (x,b,t)
    have inj : Function.Injective slot := fun _ _ e => congrArg (fun z => z.2.2) e
    have sub : univ.image slot ⊆ piece g p univ x b := by
      intro a ha
      obtain ⟨t,_,rfl⟩ := mem_image.mp ha
      exact mem_fiber.mpr ⟨mem_fiber.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at h
    unfold D at h
    omega
  have rs : m * (2*k*W) ≤ Fintype.card R := by
    unfold W w D
    exact le_trans (le_of_eq (by ring)) room
  have tables (K : ℕ) (hK : 0 < K) : ∃ f : S → Fin (K*W), Sparse g f univ K (250*m) := by
    have eq : K * W = K*w^4*D := (Nat.mul_assoc _ _ _).symm
    rw [eq]
    exact exists_sparse g univ wide hm names hK rfl size
  have result := of_tables g p univ (by omega : 0 < 250*m) cap rs many tables
  rwa [show 2*(250*m) = 500*m by omega] at result

end MaximumTransversals.Peeling
end
