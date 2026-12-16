module

public import EK.Basic
public import EK.Construction
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section


open Finset
namespace EK.Three

abbrev Block := Finset (Point 3)
variable {F : Family 3} {A B : Block}

def missing (F : Family 3) := powersetCard 4 (univ : Block) \ F

private lemma ne_of_disjoint {X Y : Block} (h : Disjoint X Y) (hx : 0 < X.card) :
    X ≠ Y := by
  rintro rfl
  obtain ⟨x, hx⟩ := card_pos.mp hx
  exact disjoint_left.mp h hx hx

/-- In the eight remaining points, each complementary pair loses a four-set. -/
theorem complement_bound (h : NoFour F) (ha : A ∈ F) (hb : B ∈ F)
    (da : 0 < A.card) (db : 0 < B.card) (hs : A.card + B.card = 5)
    (hd : Disjoint A B) :
    35 ≤ (powersetCard 4 (univ \ (A ∪ B)) \ F).card := by
  let R : Block := univ \ (A ∪ B)
  let U := powersetCard 4 R
  have hr : R.card = 8 := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint hd, hs]
    simp [Point]
  have hu : U.card = 70 := by
    unfold U
    rw [card_powersetCard, hr]
    decide
  have inj : (U ∩ F).card ≤ (U \ F).card := by
    apply card_le_card_of_injOn (fun C => R \ C)
    · intro C hc
      obtain ⟨hc, hcf⟩ := mem_inter.mp hc
      obtain ⟨sub, cc⟩ := mem_powersetCard.mp hc
      have cd : (R \ C).card = 4 := by rw [card_sdiff_of_subset sub, hr, cc]
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, cd⟩, ?_⟩
      intro hf
      have d : Disjoint (A ∪ B) R := disjoint_sdiff
      obtain ⟨ac, bc⟩ := disjoint_union_left.mp (d.mono_right sub)
      obtain ⟨ad, bd⟩ := disjoint_union_left.mp (d.mono_right
        (show R \ C ⊆ R from sdiff_subset))
      exact h A ha B hb C hcf _ hf (ne_of_disjoint hd da) (ne_of_disjoint ac da)
        (ne_of_disjoint ad da) (ne_of_disjoint bc db) (ne_of_disjoint bd db)
        (ne_of_disjoint disjoint_sdiff (by omega)) hd ac ad bc bd disjoint_sdiff
    · intro X hx Y hy e
      have sx := (mem_powersetCard.mp (mem_inter.mp hx).1).1
      have sy := (mem_powersetCard.mp (mem_inter.mp hy).1).1
      exact (Finset.sdiff_sdiff_eq_self sx).symm.trans
        ((congrArg (fun S => R \ S) e).trans (Finset.sdiff_sdiff_eq_self sy))
  have := card_sdiff_add_card_inter U F
  change 35 ≤ (U \ F).card
  omega

theorem pair_triple_bound (h : NoFour F) (ha : A ∈ F) (hb : B ∈ F)
    (ca : A.card = 2) (cb : B.card = 3) (hd : Disjoint A B) :
    35 ≤ (missing F).card := by
  apply (complement_bound h ha hb (by omega) (by omega) (by omega) hd).trans
  apply card_le_card
  intro C hc
  obtain ⟨hc, hf⟩ := mem_sdiff.mp hc
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hc).2⟩, hf⟩

/-- Count disjoint incidences between present and missing four-sets outside A. -/
theorem singleton_bound (h : NoFour F) (ha : A ∈ F) (ca : A.card = 1) :
    165 ≤ (missing F).card := by
  let R : Block := univ \ A
  let U := powersetCard 4 R
  have hr : R.card = 12 := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _), ca]
    simp [Point]
  have hu : U.card = 495 := by
    unfold U
    rw [card_powersetCard, hr]
    decide
  have edges : (U ∩ F).card * 35 ≤ (U \ F).card * 70 := by
    apply card_mul_le_card_mul (fun X Y : Block => Disjoint X Y)
    · intro X hx
      obtain ⟨hx, hf⟩ := mem_inter.mp hx
      obtain ⟨sx, cx⟩ := mem_powersetCard.mp hx
      have d := (subset_sdiff.mp sx).2.symm
      apply (complement_bound h ha hf (by omega) (by omega) (by omega) d).trans
      apply card_le_card
      intro Y hy
      obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
      obtain ⟨sy, cy⟩ := mem_powersetCard.mp hy
      obtain ⟨ya, yx⟩ := disjoint_union_right.mp (subset_sdiff.mp sy).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨subset_sdiff.mpr ⟨subset_univ _, ya⟩, cy⟩, hny⟩, yx.symm⟩
    · intro Y hy
      obtain ⟨sy, cy⟩ := mem_powersetCard.mp (mem_sdiff.mp hy).1
      have eq : (powersetCard 4 (R \ Y)).card = 70 := by
        rw [card_powersetCard, card_sdiff_of_subset sy, hr, cy]
        decide
      apply le_trans _ eq.le
      apply card_le_card
      intro X hx
      obtain ⟨hx, d⟩ := mem_filter.mp hx
      obtain ⟨sx, cx⟩ := mem_powersetCard.mp (mem_inter.mp hx).1
      exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨sx, d⟩, cx⟩
  have := card_sdiff_add_card_inter U F
  apply le_trans (show 165 ≤ (U \ F).card by omega)
  apply card_le_card
  intro C hc
  obtain ⟨hc, hf⟩ := mem_sdiff.mp hc
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hc).2⟩, hf⟩

def level (F : Family 3) (j : ℕ) := F.filter (fun X => X.card = j)

private def off (j : ℕ) (X : Block) := powersetCard j (univ \ X)

private lemma card_off (j : ℕ) (X : Block) :
    (off j X).card = (13 - X.card).choose j := by
  unfold off
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _)]
  simp [Point]

private lemma mem_off {X Y : Block} {j : ℕ} :
    X ∈ off j Y ↔ Disjoint X Y ∧ X.card = j := by
  simp [off, mem_powersetCard, subset_sdiff]

private lemma count_excluding (j : ℕ) (G : Family 3)
    (hg : ∀ X ∈ G, X.card = j ∧ X ∉ F) :
    (level F j).card + G.card ≤ Nat.choose 13 j := by
  have d : Disjoint (level F j) G := disjoint_left.mpr fun X hx hx' =>
    (hg X hx').2 (mem_filter.mp hx).1
  have sub : level F j ∪ G ⊆ powersetCard j (univ : Block) := by
    intro X hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_union.mp hx).elim
      (fun t => (mem_filter.mp t).2) (fun t => (hg X t).1)⟩
  rw [← card_union_of_disjoint d]
  simpa [card_powersetCard, Point] using card_le_card sub

theorem two_pairs (h : NoFour F) (hm : (missing F).card < 35)
    (ha : A ∈ level F 2) (hb : B ∈ level F 2) (hne : A ≠ B) :
    (level F 3).card ≤ 76 := by
  obtain ⟨ha, ca⟩ := mem_filter.mp ha
  obtain ⟨hb, cb⟩ := mem_filter.mp hb
  have count := count_excluding (F := F) 3 (off 3 A ∪ off 3 B) (by
    intro X hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨d, cx⟩ := mem_off.mp hx
      exact ⟨cx, fun hf => hm.not_ge (pair_triple_bound h ha hf ca cx d.symm)⟩
    · obtain ⟨d, cx⟩ := mem_off.mp hx
      exact ⟨cx, fun hf => hm.not_ge (pair_triple_bound h hb hf cb cx d.symm)⟩)
  have inter : off 3 A ∩ off 3 B = off 3 (A ∪ B) := by
    ext X
    simp only [mem_inter, mem_off, disjoint_union_right]
    tauto
  have lo : 3 ≤ (A ∪ B).card := by
    by_contra! hh
    exact hne ((eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ B).card ≤ A.card)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ B).card ≤ B.card)).symm)
  have eq := card_union_add_card_inter (off 3 A) (off 3 B)
  rw [inter, card_off, card_off, card_off, ca, cb] at eq
  have bound : (13 - (A ∪ B).card).choose 3 ≤ Nat.choose 10 3 :=
    Nat.choose_le_choose 3 (by omega)
  change _ ≤ 286 at count
  change _ = 165 + 165 at eq
  change _ ≤ 120 at bound
  omega

private def large : Family 3 := (Icc (3+1) (4*3+1)).biUnion fun j => powersetCard j univ

private lemma in_large {X : Block} (hx : 4 ≤ X.card) : X ∈ large := by
  have hh : X.card ≤ 13 := by simpa [Point] using card_le_card (subset_univ X)
  exact mem_biUnion.mpr ⟨X.card, mem_Icc.mpr ⟨hx, hh⟩,
    mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩

private lemma large_count (k : ℕ) :
    ((Icc (k+1) (4*k+1)).biUnion fun j => powersetCard j (univ : Finset (Point k))).card =
    ∑ j ∈ Icc (k+1) (4*k+1), (4*k+1).choose j := by
  rw [card_biUnion]
  · simp [card_powersetCard, Point]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

private lemma size : target 3 = large.card + 122 := by
  have assoc : ∀ m : ℕ, m + ((4*3+1 : ℕ).choose 3 - (4*3+1-2 : ℕ).choose 3) +
      (if (3 : ℕ) ≤ 3 then (4*3+1-2 : ℕ).choose (3-3) else 0) = m + 122 := by
    intro m
    rw [Nat.add_assoc]
    exact congrArg (m + ·) (by decide)
  exact (assoc _).trans (congrArg (· + 122) (large_count 3).symm)

theorem low_bound (h : NoFour F) (he : ∅ ∉ F) (hm : (missing F).card < 165)
    (ht : target 3 ≤ F.card) :
    122 + (missing F).card ≤ (level F 2).card + (level F 3).card := by
  have sub : F ∪ missing F ⊆ large ∪ (level F 2 ∪ level F 3) := by
    intro X hx
    rcases mem_union.mp hx with hf | hn
    · have hz : X.card ≠ 0 := fun hc => he (card_eq_zero.mp hc ▸ hf)
      have ho : X.card ≠ 1 := fun hc => hm.not_ge (singleton_bound h hf hc)
      by_cases hl : 4 ≤ X.card
      · exact mem_union_left _ (in_large hl)
      apply mem_union_right
      rcases (by omega : X.card = 2 ∨ X.card = 3) with h2 | h3
      · exact mem_union_left _ (mem_filter.mpr ⟨hf, h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hf, h3⟩)
    · exact mem_union_left _ (in_large (mem_powersetCard.mp (mem_sdiff.mp hn).1).2.ge)
  have hd : Disjoint F (missing F) := disjoint_sdiff
  have t := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd] at t
  rw [size] at ht
  have := card_union_le (level F 2) (level F 3)
  omega

/-- The strict missing-set bound is needed only in the presence of a pair. -/
theorem pair_reduction (h : NoFour F) (he : ∅ ∉ F) (hm : (missing F).card < 35)
    (ht : target 3 ≤ F.card) (ha : A ∈ level F 2) :
    F ⊆ marked 3 A := by
  have low := low_bound h he (by omega) ht
  have cap : (level F 2).card ≤ 78 := by
    have t := count_excluding (F := F) 2 ∅ (by simp)
    simpa using (show (level F 2).card + (∅ : Family 3).card ≤ 78 from t)
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < (level F 3).card by omega)
  obtain ⟨tf, ct⟩ := mem_filter.mp hT
  have count := count_excluding (F := F) 2 (off 2 T) (by
    intro X hx
    obtain ⟨d, cx⟩ := mem_off.mp hx
    exact ⟨cx, fun hf => hm.not_ge (pair_triple_bound h hf tf cx ct d)⟩)
  rw [card_off, ct] at count
  change (level F 2).card + 45 ≤ 78 at count
  intro X hx
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
  have hz : X.card ≠ 0 := fun hc => he (card_eq_zero.mp hc ▸ hx)
  have ho : X.card ≠ 1 := fun hc => (show (missing F).card < 165 by omega).not_ge (singleton_bound h hx hc)
  rcases (by omega : X.card = 2 ∨ X.card = 3 ∨ 4 ≤ X.card) with h2 | h3 | h4
  · have e : X = A := by
      by_contra hn
      have := two_pairs h hm (mem_filter.mpr ⟨hx, h2⟩) ha hn
      omega
    rw [← e, inter_self, h2]
  · obtain ⟨af, ca⟩ := mem_filter.mp ha
    have d : ¬ Disjoint X A := fun hd =>
      hm.not_ge (pair_triple_bound h af hx ca h3 hd.symm)
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero] at d
    omega
  · omega

theorem pair_equality (h : NoFour F) (he : ∅ ∉ F) (hm : (missing F).card < 35)
    (ht : target 3 ≤ F.card) (ha : A ∈ level F 2) :
    F = marked 3 A := by
  apply eq_of_subset_of_card_le (pair_reduction h he hm ht ha)
  rw [marked_card (mem_filter.mp ha).2]
  exact ht

end EK.Three
