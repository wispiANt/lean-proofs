module
public import FractionalLooms.Board

@[expose] public section
namespace Loom
open Finset

@[simp] theorem mem_block {x : Cell} {i : T} : x ∈ block i ↔ x.1 = i := by
  constructor
  · intro h
    obtain ⟨y, _, rfl⟩ := mem_image.mp h
    rfl
  · cases x with
    | mk j y =>
      intro h
      change j = i at h
      subst i
      exact mem_image_of_mem _ (mem_univ y)

@[simp] theorem mem_fill {x : Cell} {s : Finset T} : x ∈ fill s ↔ x.1 ∈ s := by
  simp [fill]

theorem card_block (i : T) : (block i).card = size i := by
  rw [block, card_image_of_injective _ (by intro a b h; simpa using h), card_univ, Fintype.card_fin]

theorem card_fill (s : Finset T) : (fill s).card = ∑ i ∈ s, size i := by
  unfold fill
  rw [card_biUnion, show size = fun i => (block i).card from funext fun i => (card_block i).symm]
  intro i _ j _ hij
  exact disjoint_left.mpr fun x hi hj => hij ((mem_block.mp hi).symm.trans (mem_block.mp hj))

set_option maxRecDepth 4000 in
theorem card_star (p : P) : (star p).card = 8 := by
  revert p
  decide +kernel

def full (s : Finset Cell) := univ.filter fun i => block i ⊆ s

theorem spans_full {s : Finset Cell} (h : Hits B s) : Spans (full s) := by
  classical
  intro p
  by_contra hn
  have pick : ∀ i : T, ∃ x : Cell, x.1 = i ∧ (i ∈ star p → x ∉ s) := by
    intro i
    by_cases hi : i ∈ star p
    · have hb : ¬block i ⊆ s := fun hs => hn ⟨i, mem_filter.mpr ⟨mem_univ _,hs⟩,
        (mem_filter.mp hi).2⟩
      obtain ⟨x,hx,hy⟩ := not_subset.mp hb
      exact ⟨x,mem_block.mp hx,fun _ => hy⟩
    · exact ⟨⟨i,⟨0,by unfold size; split <;> decide⟩⟩, rfl, fun hh => (hi hh).elim⟩
  choose f hf hg using pick
  have hm : (star p).image f ∈ B := by
    refine ⟨p, ?_, ?_⟩
    · rw [image_image, show Sigma.fst ∘ f = id from funext hf, image_id]
    · exact (card_image_of_injective _ (Function.LeftInverse.injective (g := Sigma.fst) hf)).trans
        (card_star p)
  obtain ⟨x,hx,hs⟩ := h _ hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact hg i hi hs

theorem counts (s : Finset T) :
    (∑ i ∈ s, size i) = 2 * s.card + (s.filter fun i => i.val < 15).card ∧
    (∑ i ∈ s, (pts i).card) = s.card + (s.filter fun i => i.val < 15).card := by
  have h : ∀ i : T, (pts i).card = 1 + if i.val < 15 then 1 else 0 := by decide +kernel
  have g : ∀ i : T, size i = 2 + if i.val < 15 then 1 else 0 := by decide +kernel
  simp_rw [h,g,sum_add_distrib]
  simp [mul_comm]

theorem incidence {s : Finset T} (h : Spans s) :
    5 ≤ ∑ i ∈ s, (pts i).card := by
  have : (univ : Finset P) ⊆ s.biUnion pts := fun p _ => mem_biUnion.mpr (h p)
  exact le_trans (by simpa [P] using card_le_card this) card_biUnion_le

theorem span_bound {s : Finset T} (h : Spans s) :
    8 ≤ ∑ i ∈ s, size i := by
  have := incidence h
  have := card_filter_le s fun i => i.val < 15
  obtain ⟨_,_⟩ := counts s
  omega

theorem link_count {s : Finset T} (h : Spans s) (hc : (∑ i ∈ s, size i) = 8) :
    (s.filter fun i => i.val < 15).card = 2 := by
  have := incidence h
  have := card_filter_le s fun i => i.val < 15
  obtain ⟨_,_⟩ := counts s
  omega
end Loom
