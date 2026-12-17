module

public import KneserGrundy.Cut

@[expose] public section
namespace KneserGrundy.Pairs
open Finset
variable {n r k : ℕ} (P : Pairs n r k)

def diag := univ.filter fun i => P.A i = P.B i
def family := P.diag.image P.A

theorem family_card : P.family.card = P.diag.card := card_image_of_injective _ P.injA

theorem member {s : Finset (Fin n)} :
    s ∈ P.family ↔ ∃ i, P.A i = P.B i ∧ P.A i = s := by
  simp [family,diag]

/-- Every star set disjoint from the two endpoints is absent from the diagonal family. -/
theorem missing (hr : 1 ≤ r) (hk : (n-1).choose (r-1) < k) (x : Fin n) :
    (P.family.filter fun t => x ∈ t).card + (n-1-2*r).choose (r-1) ≤
      (n-1).choose (r-1) := by
  obtain ⟨i,j,hij,hi,hj⟩ := P.crossing x hk
  let U := P.A i ∪ P.B j
  let T := (univ.erase x) \ U
  have hu : U.card ≤ 2*r := by
    have h := card_union_le (P.A i) (P.B j)
    rw [P.sizeA, P.sizeB] at h
    exact h.trans (by omega)
  have ht : n-1-2*r ≤ T.card := by
    have hs : U ⊆ univ.erase x := subset_erase.mpr ⟨subset_univ _, by simp [U,hi,hj]⟩
    unfold T
    rw [card_sdiff_of_subset hs, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  let L := powersetCard (r-1) T
  let g := fun s : Finset (Fin n) => insert x s
  have hx {s} (hs : s ∈ L) : x ∉ s := fun h =>
    (notMem_erase _ _) (mem_sdiff.mp ((mem_powersetCard.mp hs).1 h)).1
  have hg : Set.InjOn g L := by
    intro a ha b hb he
    simpa [g, erase_insert (hx ha), erase_insert (hx hb)] using
      congrArg (fun t => Finset.erase t x) he
  let D := P.family.filter fun t => x ∈ t
  have hdis : Disjoint D (L.image g) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨l,hl,he⟩ := P.member.mp (mem_filter.mp ha).1
    have hd : Disjoint (g s) U := by
      apply disjoint_left.mpr
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · simp [U,hi,hj]
      · exact (mem_sdiff.mp ((mem_powersetCard.mp hs).1 hy)).2
    rcases lt_or_ge l j with h | h
    · apply (P.cross l j h).2
      rw [he]
      exact hd.mono_right subset_union_right
    · rcases lt_or_eq_of_le (hij.trans h) with hil | hil
      · apply (P.cross i l hil).2
        rw [← hl, he]
        exact (hd.mono_right subset_union_left).symm
      · subst l
        exact hi (by rw [he]; exact mem_insert_self ..)
  have hsize : ∀ a ∈ D ∪ L.image g, a.card = r := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨l,_,rfl⟩ := P.member.mp (mem_filter.mp ha).1
      exact P.sizeA l
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      unfold g
      rw [card_insert_of_notMem (hx hs), (mem_powersetCard.mp hs).2]
      omega
  have hc : ∀ a ∈ D ∪ L.image g, x ∈ a := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact (mem_filter.mp ha).2
    · obtain ⟨s,_,rfl⟩ := mem_image.mp ha
      exact mem_insert_self ..
  have hb := star_bound (r := r) x (fun a : ↥(D ∪ L.image g) => a.val)
    Subtype.val_injective (fun a => hsize a a.property) (fun a => hc a a.property)
  rw [Fintype.card_coe, card_union_of_disjoint hdis, card_image_iff.mpr hg,
    show L.card = T.card.choose (r-1) from card_powersetCard ..] at hb
  exact le_trans (Nat.add_le_add_left (Nat.choose_le_choose _ ht) _) hb

end KneserGrundy.Pairs
