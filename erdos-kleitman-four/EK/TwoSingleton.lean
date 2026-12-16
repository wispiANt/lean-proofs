module

public import EK.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section


open Finset
namespace EK
namespace TwoSingleton
abbrev Block := Finset (Point 2)

variable {F : Family 2} {x : Point 2}

def rem (x : Point 2) (S : Block) : Block := univ \ insert x S

lemma rem_card {S : Block} (hx : x ∉ S) :
    (rem x S).card = 9 - (S.card + 1) := by
  unfold rem
  rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hx]
  rfl

def edges (x : Point 2) : Family 2 := powersetCard 2 (univ \ {x})
def missing (F : Family 2) (x : Point 2) : Family 2 :=
  powersetCard 3 (univ \ {x}) \ F

lemma mem_edges {A : Block} : A ∈ edges x ↔ x ∉ A ∧ A.card = 2 := by
  simp [edges, mem_powersetCard, subset_iff, imp_not_comm]

lemma mem_missing {T : Block} :
    T ∈ missing F x ↔ (x ∉ T ∧ T.card = 3) ∧ T ∉ F := by
  simp [missing, mem_powersetCard, subset_iff, imp_not_comm]

lemma avoids {A T : Block} (ht : T ⊆ rem x A) : x ∉ T ∧ Disjoint A T := by
  constructor
  · intro hin
    exact (mem_sdiff.mp (ht hin)).2 (mem_insert_self ..)
  · exact disjoint_left.mpr fun y hy h => (mem_sdiff.mp (ht h)).2 (mem_insert_of_mem hy)

/-- Each edge avoiding the singleton forces one missing triple in each complementary
    pair on the remaining six points. Each missing triple can be counted at most ten times. -/
lemma incidence (h : NoFour F) (hx : {x} ∈ F) :
    (edges x ∩ F).card ≤ (missing F x).card := by
  suffices (edges x ∩ F).card * 10 ≤ (missing F x).card * 10 by omega
  apply card_mul_le_card_mul (fun A T : Block => Disjoint A T)
  · intro A ha
    obtain ⟨ha, haF⟩ := mem_inter.mp ha
    obtain ⟨hxa, ca⟩ := mem_edges.mp ha
    let R := rem x A
    have cr : R.card = 6 := by rw [show R = rem x A from rfl, rem_card hxa, ca]
    let B := (missing F x).bipartiteAbove (fun A T : Block => Disjoint A T) A
    have sub : powersetCard 3 R ⊆ B ∪ B.image (fun T => R \ T) := by
      intro T ht
      obtain ⟨st, ct⟩ := mem_powersetCard.mp ht
      obtain ⟨hxt, dat⟩ := avoids st
      by_cases htF : T ∈ F
      · let U := R \ T
        have cu : U.card = 3 := by
          unfold U
          rw [card_sdiff_of_subset st, cr, ct]
        have su : U ⊆ R := sdiff_subset
        obtain ⟨hxu, dau⟩ := avoids su
        have dtu : Disjoint T U := disjoint_sdiff
        have huF : U ∉ F := by
          intro hu
          have ntu : T ≠ U := by
            obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card by omega)
            exact fun e => disjoint_left.mp dtu ht (e ▸ ht)
          have c : ({x} : Block).card = 1 := card_singleton _
          exact h _ hx _ haF _ htF _ hu (by grind) (by grind) (by grind)
            (by grind) (by grind) ntu (by simpa) (by simpa) (by simpa) dat dau dtu
        have hu : U ∈ B := mem_filter.mpr ⟨mem_missing.mpr ⟨⟨hxu, cu⟩, huF⟩, dau⟩
        exact mem_union_right _ (mem_image.mpr ⟨U, hu, by unfold U; grind⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_missing.mpr ⟨⟨hxt, ct⟩, htF⟩, dat⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    rw [card_powersetCard, cr, show Nat.choose 6 3 = 20 by decide] at bound
    have ci : 20 ≤ B.card + B.card := bound.trans (Nat.add_le_add le_rfl card_image_le)
    change 10 ≤ B.card
    omega
  · intro T ht
    obtain ⟨⟨hxt,ct⟩,_⟩ := mem_missing.mp ht
    refine (card_le_card (t := powersetCard 2 (rem x T)) ?_).trans ?_
    · intro A ha
      obtain ⟨ha, d⟩ := mem_filter.mp ha
      obtain ⟨hxa, ca⟩ := mem_edges.mp (mem_inter.mp ha).1
      refine mem_powersetCard.mpr ⟨fun y hy => mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ca⟩
      simp only [mem_insert]
      exact not_or.mpr ⟨fun e => hxa (e ▸ hy), disjoint_left.mp d hy⟩
    · rw [card_powersetCard, rem_card hxt, ct]
      decide

def singles (F : Family 2) : Finset (Point 2) := univ.filter fun y => {y} ∈ F

lemma singles_le (h : NoFour F) : (singles F).card ≤ 3 := by
  by_contra! hh
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card.mp hh
  simp only [singles, mem_filter, mem_univ, true_and] at ha hb hc hd
  exact h _ ha _ hb _ hc _ hd (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)

lemma bound (h : NoFour F) (hx : {x} ∈ F) : F.card ≤ 478 := by
  let L := powersetCard 1 (univ \ singles F)
  let E := edges x \ F
  let T := missing F x
  have cl : 6 ≤ L.card := by
    unfold L
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), Nat.choose_one_right,
      show (univ : Block).card = 9 by decide]
    have := singles_le h
    omega
  have ce : E.card + (edges x ∩ F).card = 28 := by
    unfold E
    rw [card_sdiff_add_card_inter]
    unfold edges
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_singleton]
    decide
  have ct : (edges x ∩ F).card ≤ T.card := incidence h hx
  have sub : L ∪ E ∪ T ⊆ univ.powerset \ F := by
    intro S hs
    refine mem_sdiff.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    rcases mem_union.mp hs with hs|hs
    · rcases mem_union.mp hs with hs|hs
      · obtain ⟨hs,c⟩ := mem_powersetCard.mp hs
        obtain ⟨y,rfl⟩ := card_eq_one.mp c
        exact fun hy => (mem_sdiff.mp (hs (mem_singleton_self y))).2
          (mem_filter.mpr ⟨mem_univ _,hy⟩)
      · exact (mem_sdiff.mp hs).2
    · exact (mem_sdiff.mp hs).2
  have dl : Disjoint L E := by
    refine disjoint_left.mpr fun S hs he => ?_
    have := (mem_powersetCard.mp hs).2
    have := (mem_edges.mp (mem_sdiff.mp he).1).2
    omega
  have dt : Disjoint (L ∪ E) T := by
    refine disjoint_left.mpr fun S hs ht => ?_
    have := (mem_missing.mp ht).1.2
    rcases mem_union.mp hs with hl|he
    · have := (mem_powersetCard.mp hl).2
      omega
    · have := (mem_edges.mp (mem_sdiff.mp he).1).2
      omega
  have b := card_le_card sub
  have sf : F ⊆ univ.powerset := fun _ _ => mem_powerset.mpr (subset_univ _)
  have bf := card_le_card sf
  rw [card_union_of_disjoint dt, card_union_of_disjoint dl, card_sdiff_of_subset sf] at b
  rw [card_powerset, show (univ : Block).card = 9 by decide] at b bf
  omega

end TwoSingleton

theorem two_singleton {F : Family 2} (h : NoFour F) (_he : ∅ ∉ F)
    (hx : ∃ x : Point 2, {x} ∈ F) : F.card < target 2 := by
  obtain ⟨_, hx⟩ := hx
  exact lt_of_le_of_lt (TwoSingleton.bound h hx) (by decide)

end EK
