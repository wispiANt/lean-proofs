module

public import PachTardos.Trades

@[expose] public section
noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I E F : Finset α} {a : α} {w : α → ℝ}
  {P M D H L : Finset (Finset α)} {r k : ℕ} {B : ℝ}

variable {C Z : Finset (Finset α)}

structure Middle (P M : Finset (Finset α)) (r : ℕ) (C Z : Finset (Finset α)) : Prop where
  upper : ∀ E ∈ C, E ∈ P \ M ∧ 2*E.card = r
  lower : ∀ E ∈ Z, E ∈ P \ M ∧ 2*E.card = r
  cover : ∀ E ∈ P \ M, 2*E.card = r → E ∈ C ∪ Z
  separate : Disjoint C Z
  meet : ∀ E ∈ Z, ∀ F ∈ Z, ¬Disjoint E F

lemma odd_middle (P M : Finset (Finset α)) (k : ℕ) :
    Middle P M (2*k+1) ∅ ∅ := by
  constructor <;> simp
  intros
  omega

def containing (I : Finset α) (a : α) (k : ℕ) (P M : Finset (Finset α)) :=
  (lowerPiv I a k P M).image (insert a)

lemma even_middle (ha : a ∉ I) (h : Feasible (insert a I) (2*(k+1)) P M) :
    Middle P M (2*(k+1)) (upperPiv I k P M) (containing I a k P M) := by
  have has (E) (e : E ∈ containing I a k P M) : a ∈ E := by
    obtain ⟨F,_,rfl⟩ := mem_image.mp e
    exact mem_insert_self _ _
  constructor
  · intro E he
    obtain ⟨he,hh⟩ := mem_filter.mp he
    exact ⟨hh,by rw [(mem_powersetCard.mp he).2]⟩
  · intro E he
    obtain ⟨F,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hf,hh⟩ := mem_filter.mp hf
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hf
    exact ⟨hh,by rw [card_insert_of_notMem (fun e => ha (hs e)),hc]⟩
  · intro E he hc
    have hs := h.ground E (mem_sdiff.mp he).1
    by_cases e : a ∈ E
    · refine mem_union_right _ (mem_image.mpr ⟨E.erase a,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem e];omega⟩,by rwa [insert_erase e]⟩,
        insert_erase e⟩)
      exact fun x hx => (mem_insert.mp (hs (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
    exact mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun x hx => (mem_insert.mp (hs hx)).resolve_left (fun eq => e (eq ▸ hx)),by omega⟩,he⟩)
  · exact disjoint_left.mpr fun E he hf =>
      ha ((mem_powersetCard.mp (mem_filter.mp he).1).1 (has E hf))
  · exact fun E he F hf hd => disjoint_left.mp hd (has E he) (has F hf)

def projected (P M : Finset (Finset α)) (r : ℕ) (Z : Finset (Finset α)) :=
  M ∪ (high P M r ∪ Z)

namespace Trade
variable (h : Trade w B I r P M) (hm : Middle P M r C Z)
include h hm

lemma projection :
    projected P M r Z ⊆ I.powerset ∧
      admissible (r-1) (projected P M r Z) (projected P M r Z) := by
  refine h.project (union_subset (filter_subset _ _) (fun E e => (hm.lower E e).1)) ?_
  intro E he F hf hc hd
  rcases mem_union.mp he with e | e <;> rcases mem_union.mp hf with f | f
  · have := (mem_filter.mp e).2;have := (mem_filter.mp f).2;omega
  · have := (mem_filter.mp e).2;have := (hm.lower F f).2;omega
  · have := (hm.lower E e).2;have := (mem_filter.mp f).2;omega
  exact hm.meet E e F f hd

lemma parts : P = projected P M r Z ∪ (low P M r ∪ C) := by
  ext E
  simp only [projected,high,low,mem_union,mem_filter]
  constructor
  · intro he
    by_cases e : E ∈ M
    · exact .inl (.inl e)
    have hh := mem_sdiff.mpr ⟨he,e⟩
    rcases lt_trichotomy (2*E.card) r with hl | hl | hl
    · exact .inr (.inl ⟨hh,hl⟩)
    · have := mem_union.mp (hm.cover E hh hl)
      tauto
    exact .inl (.inr (.inl ⟨hh,hl⟩))
  rintro ((e | (⟨e,_⟩ | e)) | (⟨e,_⟩ | e))
  · exact h.sub e
  · exact (mem_sdiff.mp e).1
  · exact (mem_sdiff.mp (hm.lower E e).1).1
  · exact (mem_sdiff.mp e).1
  · exact (mem_sdiff.mp (hm.upper E e).1).1

lemma cost : weight w P + B*weight w M =
    (1+B)*weight w (projected P M r Z) + (weight w C - B*weight w Z) := by
  have hn (D : Finset (Finset α)) (hs : D ⊆ P \ M) : Disjoint M D :=
    disjoint_left.mpr fun _ e f => (mem_sdiff.mp (hs f)).2 e
  have hc : C ⊆ P \ M := fun E e => (hm.upper E e).1
  have hz : Z ⊆ P \ M := fun E e => (hm.lower E e).1
  have hd : Disjoint (projected P M r Z) (low P M r ∪ C) := by
    refine disjoint_union_left.mpr ⟨hn _ (union_subset (filter_subset _ _) hc),?_⟩
    refine disjoint_left.mpr fun E e f => ?_
    rcases mem_union.mp e with e | e <;> rcases mem_union.mp f with f | f
    · exact (mem_filter.mp e).2.not_gt (mem_filter.mp f).2
    · exact (mem_filter.mp e).2.ne (hm.upper E f).2.symm
    · exact (mem_filter.mp f).2.ne (hm.lower E e).2
    exact disjoint_left.mp hm.separate f e
  have hD : weight w P = weight w (projected P M r Z) + weight w (low P M r ∪ C) :=
    (congrArg (weight w) (h.parts hm)).trans (sum_union hd)
  have hL : weight w (low P M r ∪ C) = weight w (low P M r) + weight w C :=
    sum_union (disjoint_left.mpr fun E e f => (mem_filter.mp e).2.ne (hm.upper E f).2)
  have hZ : weight w (high P M r ∪ Z) = weight w (high P M r) + weight w Z :=
    sum_union (disjoint_left.mpr fun E e f => (mem_filter.mp e).2.ne (hm.lower E f).2.symm)
  have hM : weight w (projected P M r Z) = weight w M + weight w (high P M r ∪ Z) :=
    sum_union (hn _ (union_subset (filter_subset _ _) hz))
  rw [hD,hM,hL,hZ,← h.trades.1]
  ring

lemma empty_of_high (hc : C = ∅) (hz : Z = ∅) (hh : high P M r = ∅) : P = M := by
  have he := h.trades.1
  rw [hh,show weight w ∅ = 0 by simp [weight],mul_zero] at he
  have hl : low P M r = ∅ := by
    by_contra hn
    exact (sum_pos (fun E e => wt_pos h.unit
      (h.ground E (mem_sdiff.mp (mem_filter.mp e).1).1)) (nonempty_iff_ne_empty.mpr hn)).ne he
  simpa [projected,hc,hz,hh,hl] using h.parts hm
end Trade
end PT.Rank
