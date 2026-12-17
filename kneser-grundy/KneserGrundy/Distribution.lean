module

public import KneserGrundy.Extremal

@[expose] public section

open Finset Finset.Colex

namespace KneserGrundy

variable {N r s t : ℕ} {I L : Finset (Finset (Fin N))}

/-- Lexicographic comparison of increasing lists of equal size. -/
def LexBefore (a b : Finset (Fin N)) :=
  ∃ i ∈ a, i ∉ b ∧ ∀ j ∈ b, j ∉ a → i < j

namespace Distribution

private abbrev Low (N s t : ℕ) := {x : Fin N // s ≤ x.val ∧ x.val < t}
private abbrev Parts (N s t : ℕ) := Finset (Fin s) × Finset (Low N s t)

variable (hst : s ≤ t) (htN : t ≤ N)

/-- Reversed labels in the prefix make the first differing point the largest. -/
private def hi (hst : s ≤ t) (htN : t ≤ N) : Fin s ↪ Fin N where
  toFun x := ⟨x.rev.val, x.rev.isLt.trans_le (hst.trans htN)⟩
  inj' := by
    intro x y he
    have h : x.rev = y.rev := Fin.ext (congrArg (@Fin.val N) he)
    simpa using congrArg Fin.rev h

private def lo : Low N s t ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩

private def joinParts (hst : s ≤ t) (htN : t ≤ N) (p : Parts N s t) :=
  p.1.map (hi hst htN) ∪ p.2.map lo

private theorem hi_lt_lo (x : Fin s) (y : Low N s t) :
    hi hst htN x < lo y :=
  Nat.lt_of_lt_of_le x.rev.isLt y.property.1

private theorem hi_not_lo (x : Fin s) (B : Finset (Low N s t)) :
    hi hst htN x ∉ B.map lo := by
  intro h
  obtain ⟨y, _, he⟩ := mem_map.mp h
  exact (hi_lt_lo hst htN x y).ne he.symm

private theorem lo_not_hi (y : Low N s t) (D : Finset (Fin s)) :
    lo y ∉ D.map (hi hst htN) := by
  intro h
  obtain ⟨x, _, he⟩ := mem_map.mp h
  exact (hi_lt_lo hst htN x y).ne he

private theorem mem_hi (p : Parts N s t) (x : Fin s) :
    hi hst htN x ∈ joinParts hst htN p ↔ x ∈ p.1 := by
  rw [joinParts, mem_union, mem_map', or_iff_left (hi_not_lo hst htN x _)]

private theorem mem_lo (p : Parts N s t) (y : Low N s t) :
    lo y ∈ joinParts hst htN p ↔ y ∈ p.2 := by
  rw [joinParts, mem_union, mem_map', or_iff_right (lo_not_hi hst htN y _)]

private theorem join_inj : Function.Injective (joinParts hst htN) := by
  intro p q he
  apply Prod.ext
  · ext x
    rw [← mem_hi hst htN p, ← mem_hi hst htN q, he]
  · ext y
    rw [← mem_lo hst htN p, ← mem_lo hst htN q, he]

private theorem join_size (p : Parts N s t) :
    #(joinParts hst htN p) = #p.1 + #p.2 := by
  rw [joinParts, card_union_of_disjoint, card_map, card_map]
  apply disjoint_left.mpr
  intro i hi'
  obtain ⟨x, _, rfl⟩ := mem_map.mp hi'
  exact hi_not_lo hst htN x _

private theorem join_support (p : Parts N s t) :
    ∀ i ∈ joinParts hst htN p, i.val < t := by
  intro i hi'
  rcases mem_union.mp hi' with h|h
  · obtain ⟨x, _, rfl⟩ := mem_map.mp h
    exact x.rev.isLt.trans_le hst
  · obtain ⟨y, _, rfl⟩ := mem_map.mp h
    exact y.property.2

private theorem join_surj {a : Finset (Fin N)} (hs : ∀ i ∈ a, i.val < t) :
    ∃ p, joinParts hst htN p = a := by
  refine ⟨(univ.filter fun x => hi hst htN x ∈ a, univ.filter fun y => lo y ∈ a), ?_⟩
  ext i
  constructor
  · intro hi'
    rcases mem_union.mp hi' with h|h
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hx).2
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hy).2
  intro hai
  rcases lt_or_ge i.val s with h|h
  · let x : Fin s := ⟨i.val, h⟩
    have he : hi hst htN x.rev = i := Fin.ext (by change x.rev.rev.val = i.val; rw [Fin.rev_rev])
    exact mem_union_left _ (mem_map.mpr ⟨x.rev, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hai⟩, he⟩)
  · let y : Low N s t := ⟨i, h, hs i hai⟩
    exact mem_union_right _ (mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hai⟩, rfl⟩)

private theorem join_prefix (p : Parts N s t) :
    (∀ i ∈ joinParts hst htN p, i.val < s) ↔ p.2 = ∅ := by
  constructor
  · intro h
    exact eq_empty_iff_forall_notMem.mpr fun y hy =>
      y.property.1.not_gt (h _ ((mem_lo hst htN p y).mpr hy))
  intro he i hi'
  rw [joinParts, he, map_empty, union_empty] at hi'
  obtain ⟨x, _, rfl⟩ := mem_map.mp hi'
  exact x.rev.isLt

private def layer (N r s t : ℕ) : Finset (Parts N s t) :=
  univ.filter fun p => #p.1 + #p.2 = r

private def missing (hst : s ≤ t) (htN : t ≤ N) (r : ℕ) (L : Finset (Finset (Fin N))) :=
  (layer N r s t).filter fun p => joinParts hst htN p ∉ L

private theorem mem_missing {p : Parts N s t} :
    p ∈ missing hst htN r L ↔ #p.1 + #p.2 = r ∧ joinParts hst htN p ∉ L := by
  simp [missing, layer]

private theorem count_missing (hL : ∀ a ∈ L, #a = r) (hsL : ∀ a ∈ L, ∀ i ∈ a, i.val < t) :
    #L + #(missing hst htN r L) = #(layer N r s t) := by
  unfold missing
  refine Eq.trans ?_ (card_filter_add_card_filter_not (s := layer N r s t)
    (fun p => joinParts hst htN p ∈ L))
  congr 1
  symm
  refine card_bij (fun p _ => joinParts hst htN p) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ he => join_inj hst htN he) ?_
  intro a ha
  obtain ⟨p, rfl⟩ := join_surj hst htN (hsL a ha)
  exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (join_size hst htN p).symm.trans (hL _ ha)⟩, ha⟩, rfl⟩

private theorem count_high (hL : ∀ a ∈ L, #a = r) (hsL : ∀ a ∈ L, ∀ i ∈ a, i.val < t) :
    #(L.filter fun a => ∀ i ∈ a, i.val < s) + #(highParts (missing hst htN r L) ∅) =
      #(univ.powersetCard r : Finset (Finset (Fin s))) := by
  let P : Finset (Finset (Fin s)) := univ.powersetCard r
  let f := fun D : Finset (Fin s) => joinParts hst htN (D, ∅)
  have he : highParts (missing hst htN r L) ∅ = P.filter (fun D => f D ∉ L) := by
    ext D
    simp [mem_missing, P, f]
  rw [he]
  refine Eq.trans ?_ (card_filter_add_card_filter_not (s := P) (fun D => f D ∈ L))
  congr 1
  symm
  refine card_bij (fun D _ => f D) ?_ ?_ ?_
  · exact fun D h => mem_filter.mpr ⟨(mem_filter.mp h).2,
      (join_prefix hst htN (D, ∅)).mpr rfl⟩
  · exact fun _ _ _ _ he => congrArg Prod.fst (join_inj hst htN he)
  intro a ha
  obtain ⟨ha, hsa⟩ := mem_filter.mp ha
  obtain ⟨⟨D, B⟩, rfl⟩ := join_surj hst htN (hsL a ha)
  have hb : B = ∅ := (join_prefix hst htN (D, B)).mp hsa
  subst B
  have hD : #D = r := by simpa [join_size] using hL _ ha
  exact ⟨D, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hD⟩, ha⟩, rfl⟩

private theorem lex_of_colex {p : Parts N s t} {T : Finset (Fin s)}
    (hc : toColex T < toColex p.1) :
    LexBefore (joinParts hst htN p) (joinParts hst htN (T, ∅)) := by
  obtain ⟨x, hx, hxT, hmax⟩ := toColex_lt_toColex_iff_exists_forall_lt.mp hc
  refine ⟨hi hst htN x, (mem_hi hst htN p x).mpr hx,
    fun h => hxT ((mem_hi hst htN (T, ∅) x).mp h), ?_⟩
  intro j hj hjp
  simp only [joinParts, map_empty, union_empty] at hj
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
  change x.rev.val < y.rev.val
  exact Fin.rev_lt_rev.mpr (hmax _ hy (fun h => hjp ((mem_hi hst htN p y).mpr h)))

/-- Replace each suffix point by one of the unused prefix points of S. -/
private theorem shifted_high
    (hshift : ∀ a ∈ L, ∀ i j : Fin N, i < j → i ∉ a → j ∈ a → insert i (a.erase j) ∈ L)
    (S : Finset (Fin s)) (B : Finset (Low N s t)) :
    ∀ D ⊆ S, #S = #D + #B → joinParts hst htN (D, B) ∈ L → joinParts hst htN (S, ∅) ∈ L := by
  induction B using Finset.induction_on with
  | empty =>
    intro D hD he ha
    rw [card_empty, add_zero] at he
    rwa [eq_of_subset_of_card_le hD he.le] at ha
  | @insert y B hy ih =>
    intro D hD he ha
    rw [card_insert_of_notMem hy] at he
    obtain ⟨x, hx, hxD⟩ := exists_mem_notMem_of_card_lt_card (s := D) (t := S) (by omega)
    have hnew := hshift _ ha _ _ (hi_lt_lo hst htN x y)
      (fun h => hxD ((mem_hi hst htN (D, insert y B) x).mp h))
      ((mem_lo hst htN (D, insert y B) y).mpr (mem_insert_self _ _))
    refine ih (insert x D) (insert_subset hx hD) (by rw [card_insert_of_notMem hxD]; omega) ?_
    have hy' : lo y ∉ B.map lo := by rwa [mem_map']
    simp only [joinParts, map_insert, erase_union_distrib,
      erase_eq_of_notMem (lo_not_hi hst htN y D), erase_insert hy', insert_union] at hnew ⊢
    exact hnew

end Distribution

open Distribution

/-- Among fixed-size left-shifted families on a prefix of size t, the initial
lex segment minimizes the count supported on every smaller prefix of size s. -/
theorem prefix_distribution (hst : s ≤ t) (htN : t ≤ N)
    (hI : ∀ a ∈ I, #a = r) (hL : ∀ a ∈ L, #a = r)
    (hsI : ∀ a ∈ I, ∀ i ∈ a, i.val < t) (hsL : ∀ a ∈ L, ∀ i ∈ a, i.val < t)
    (hseg : ∀ b ∈ I, ∀ a : Finset (Fin N), #a = r → (∀ i ∈ a, i.val < t) →
      LexBefore a b → a ∈ I)
    (hshift : ∀ a ∈ L, ∀ i j : Fin N, i < j → i ∉ a → j ∈ a → insert i (a.erase j) ∈ L)
    (hsize : #I ≤ #L) :
    #(I.filter fun a => ∀ i ∈ a, i.val < s) ≤ #(L.filter fun a => ∀ i ∈ a, i.val < s) := by
  have hmiss : #(missing hst htN r L) ≤ #(missing hst htN r I) := by
    have h₁ := count_missing hst htN hI hsI
    have h₂ := count_missing hst htN hL hsL
    omega
  have hhigh : #(highParts (missing hst htN r L) ∅) ≤ #(highParts (missing hst htN r I) ∅) := by
    apply colex_high_le (r := r) _ _ _ _ hmiss
    · exact fun p hp => ((mem_missing hst htN).mp hp).1.symm
    · exact fun p hp => ((mem_missing hst htN).mp hp).1.symm
    · intro p hp T hc hlt
      obtain ⟨he, hnot⟩ := (mem_missing hst htN).mp hp
      refine (mem_missing hst htN).mpr ⟨by simp [hc], fun ha => hnot ?_⟩
      exact hseg _ ha _ ((join_size hst htN p).trans he) (join_support hst htN p)
        (lex_of_colex hst htN hlt)
    · intro S hS D hD B he
      obtain ⟨hc, hnot⟩ := (mem_missing hst htN).mp hS
      refine (mem_missing hst htN).mpr ⟨?_, fun ha => hnot (shifted_high hst htN hshift S B D hD he ha)⟩
      simpa [← he] using hc
  have h₁ := count_high hst htN hI hsI
  have h₂ := count_high hst htN hL hsL
  omega

end KneserGrundy
