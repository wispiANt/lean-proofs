module

public import PachTardos.Solo

@[expose] public section
noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I E F : Finset α} {a : α} {w : α → ℝ}
  {P M D H L : Finset (Finset α)} {r k : ℕ} {B : ℝ}

structure Trade (w : α → ℝ) (B : ℝ) (I : Finset α) (r : ℕ)
    (P M : Finset (Finset α)) : Prop extends Feasible I r P M where
  last : ∀ E ∈ P, ∀ x ∈ E, E.erase x ∈ M
  optimal : Optimal w B I r P M
  unit : ∀ i ∈ I, 1 ≤ w i
  large : 1 ≤ B

def high (P M : Finset (Finset α)) (r : ℕ) := (P \ M).filter fun E => r < 2*E.card
def low (P M : Finset (Finset α)) (r : ℕ) := (P \ M).filter fun E => 2*E.card < r

namespace Trade
variable (h : Trade w B I r P M)
include h

lemma conflict (he : E ∈ P) (hf : F ∈ P) (hc : (E ∪ F).card = r) :
    E ∈ P \ M ∧ F ∈ P \ M ∧ E.card + F.card = r ∧ Disjoint E F := by
  have hd : Disjoint E F := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have hh := h.minus _ (h.last E he x hx) _ hf
    have hu : E.erase x ∪ F = E ∪ F := by
      ext y
      by_cases hy : y = x
      · simp [hy,hx']
      simp [hy]
    rw [hu,hc] at hh
    exact lt_irrefl _ hh
  refine ⟨mem_sdiff.mpr ⟨he,fun hm => (h.minus _ hm _ hf).ne hc⟩,
    mem_sdiff.mpr ⟨hf,fun hm => (h.minus _ hm _ he).ne (by rwa [union_comm])⟩,?_,hd⟩
  rwa [card_union_of_disjoint hd] at hc

lemma trade_le (hh : H ⊆ P \ M) (hl : L ⊆ P \ M) (hd : Disjoint H L)
    (hc : ∀ E ∈ H, ∀ F ∈ P \ M, E.card + F.card = r → F ∈ L) :
    B * weight w H ≤ weight w L := by
  have hs : L ⊆ P := hl.trans sdiff_subset
  have hm : Disjoint M H := disjoint_left.mpr fun _ e f => (mem_sdiff.mp (hh f)).2 e
  have hv : Feasible I r (P \ L) (M ∪ H) := by
    refine ⟨fun E he => h.ground E (mem_sdiff.mp he).1,?_,
      fun _ e _ f => h.plus _ (mem_sdiff.mp e).1 _ (mem_sdiff.mp f).1,?_⟩
    · intro E he
      rcases mem_union.mp he with e | e
      · exact mem_sdiff.mpr ⟨h.sub e,fun l => (mem_sdiff.mp (hl l)).2 e⟩
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hh e)).1,disjoint_left.mp hd e⟩
    intro E he F hf
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
    rcases mem_union.mp he with e | e
    · exact h.minus _ e _ hf
    have hep := (mem_sdiff.mp (hh e)).1
    refine lt_of_le_of_ne (h.plus E hep F hf) fun eq => ?_
    obtain ⟨_,f,hc',_⟩ := h.conflict hep hf eq
    exact hn (hc E e F f hc')
  have h1 : weight w (P \ L) + weight w L = weight w P := sum_sdiff hs
  have h2 : weight w (M ∪ H) = weight w M + weight w H := sum_union hm
  have h3 := h.optimal _ _ hv
  rw [h2,mul_add] at h3
  linarith only [h1,h3]

lemma trades :
    B * weight w (high P M r) = weight w (low P M r) ∧
    (1 < B → high P M r = ∅ ∧ low P M r = ∅) := by
  have hd : Disjoint (high P M r) (low P M r) := by
    refine disjoint_left.mpr fun E e f => ?_
    exact (mem_filter.mp e).2.not_gt (mem_filter.mp f).2
  have hh : high P M r ⊆ P \ M := filter_subset _ _
  have hl : low P M r ⊆ P \ M := filter_subset _ _
  have h1 := h.trade_le hh hl hd fun E e F f he =>
    mem_filter.mpr ⟨f,by have := (mem_filter.mp e).2; omega⟩
  have h2 := h.trade_le hl hh hd.symm fun E e F f he =>
    mem_filter.mpr ⟨f,by have := (mem_filter.mp e).2; omega⟩
  have hn (D : Finset (Finset α)) (hs : D ⊆ P \ M) :
      0 ≤ weight w D ∧ (weight w D = 0 → D = ∅) := by
    have hp (E) (e : E ∈ D) := wt_pos h.unit (h.ground E (mem_sdiff.mp (hs e)).1)
    refine ⟨sum_nonneg fun E e => (hp E e).le,fun he => ?_⟩
    exact not_nonempty_iff_eq_empty.mp fun hne => (sum_pos hp hne).ne he.symm
  obtain ⟨hp,hp'⟩ := hn _ hh
  obtain ⟨lp,lp'⟩ := hn _ hl
  have h3 := le_mul_of_one_le_left hp h.large
  have h4 := le_mul_of_one_le_left lp h.large
  refine ⟨le_antisymm h1 (h4.trans (h2.trans h3)),fun hB => ?_⟩
  have he : weight w (high P M r) = 0 := by
    by_contra e
    exact (lt_mul_of_one_lt_left (lt_of_le_of_ne hp (Ne.symm e)) hB).not_ge
      (h1.trans (h4.trans h2))
  exact ⟨hp' he,lp' (by linarith)⟩

lemma project (hh : H ⊆ P \ M)
    (hc : ∀ E ∈ H, ∀ F ∈ H, E.card + F.card = r → Disjoint E F → False) :
    M ∪ H ⊆ I.powerset ∧ admissible (r-1) (M ∪ H) (M ∪ H) := by
  have hs : M ∪ H ⊆ P := union_subset h.sub (hh.trans sdiff_subset)
  refine ⟨fun E he => mem_powerset.mpr (h.ground E (hs he)),?_⟩
  intro E he F hf
  have e := hs he
  have f := hs hf
  rcases (h.plus E e F f).eq_or_lt with ht | ht
  · obtain ⟨h1,h2,h3,h4⟩ := h.conflict e f ht
    exact (hc E ((mem_union.mp he).resolve_left (mem_sdiff.mp h1).2)
      F ((mem_union.mp hf).resolve_left (mem_sdiff.mp h2).2) h3 h4).elim
  omega
end Trade
end PT.Rank
