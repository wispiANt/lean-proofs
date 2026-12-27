module

public import PachTardos.Projected

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

namespace Ready
lemma trade (hp : capped p) (hb : b ∉ I) (hm : ∀ j ∈ I, j < b)
    (h : Ready p (insert b I) r A) :
    Trade (odds p) (odds p b) I r (plus b A) (minus b A) := by
  have hd := h.down hp
  have hh := split_pair h.ground h.ground hd hd h.budget
  refine ⟨⟨hh.left,hh.subLeft,hh.budget,hh.strictLeft⟩,?_,h.optimal hb,
    fun j _ => odds_unit hp j,odds_unit hp b⟩
  intro E he j hj
  have h1 := hm j (hh.left E he hj)
  obtain ⟨he,hn⟩ := mem_filter.mp he
  exact minus_iff.mpr ⟨fun e => hn (mem_of_mem_erase e),
    h.shift E he j hj b (mem_insert_self _ _) h1 hn⟩

lemma shift_plus (hb : b ∉ I) (h : Ready p (insert b I) r A) :
    Height.shifted I (plus b A) := by
  intro E he x hx y hy hxy hn
  obtain ⟨he,hb'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h.shift E he x hx y (mem_insert_of_mem hy) hxy hn,
    by simp [hb',show b ≠ y from fun e => hb (e.symm ▸ hy)]⟩

lemma shifted (hp : capped p) (hb : b ∉ insert a I)
    (hm : ∀ j ∈ insert a I, j < b) (hn : ∀ j ∈ I, j < a)
    (h : Ready p (insert b (insert a I)) (2*(k+1)) A) :
    Shifted I a k (plus b A) (minus b A) := by
  have hh := h.trade hp hb hm
  refine ⟨hh.toFeasible,hh.last,?_⟩
  intro E he he' x hx
  have hx' := (mem_insert.mp (hh.ground E he hx)).resolve_left (fun e => he' (e ▸ hx))
  exact h.shift_plus hb E he x hx a (mem_insert_self _ _) (hn x hx') he'

lemma full (hp : capped p) (hb : b ∉ I) (hm : ∀ j ∈ I, j < b)
    (hsize : 2*r+1 ≤ (insert b I).card) (h : Ready p (insert b I) (2*r) A)
    (hall : ∀ E ∈ I.powersetCard r, E ∈ plus b A) : A = Height.cap (insert b I) r := by
  have hd := h.down hp
  have hh : ∀ E ⊆ insert b I, E.card = r → E ∈ A := by
    intro E he hc
    by_cases e : b ∈ E
    · have hs : E.erase b ⊆ I :=
        fun x hx => (mem_insert.mp (he (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
      have hn : ¬ I ⊆ E := by
        intro h'
        rw [card_insert_of_notMem hb] at hsize
        have := card_le_card (insert_subset e h')
        rw [card_insert_of_notMem hb] at this
        omega
      obtain ⟨x,hx,hxe⟩ := not_subset.mp hn
      have hx' : x ∉ E.erase b := fun f => hxe (mem_of_mem_erase f)
      have hv := hall (insert x (E.erase b)) (mem_powersetCard.mpr
        ⟨insert_subset hx hs,by rw [card_insert_of_notMem hx',card_erase_add_one e,hc]⟩)
      obtain ⟨hv,hn'⟩ := mem_filter.mp hv
      have hw := h.shift _ hv x (mem_insert_self _ _) b (mem_insert_self _ _) (hm x hx) hn'
      rwa [erase_insert hx',insert_erase e] at hw
    exact (mem_filter.mp (hall E (mem_powersetCard.mpr ⟨fun j hj =>
      (mem_insert.mp (he hj)).resolve_left (fun f => e (f ▸ hj)),hc⟩))).1
  ext E
  rw [Height.cap_iff]
  constructor
  · intro he
    have hs := mem_powerset.mp (h.ground he)
    refine ⟨hs,?_⟩
    by_contra! hgt
    obtain ⟨F,hf,hc⟩ := exists_subset_card_eq (show r+1 ≤ E.card by omega)
    have hn : r ≤ (insert b I \ F).card := by
      rw [card_sdiff_of_subset (hf.trans hs)]
      omega
    obtain ⟨D,hd',he'⟩ := exists_subset_card_eq hn
    have hv := h.budget F (hd E he F hf) D (hh D (hd'.trans sdiff_subset) he')
    have hdis : Disjoint F D := disjoint_left.mpr fun _ f g => (mem_sdiff.mp (hd' g)).2 f
    rw [card_union_of_disjoint hdis] at hv
    omega
  rintro ⟨hs,hc⟩
  obtain ⟨D,hD,hD',he⟩ := exists_subsuperset_card_eq hs hc (by omega : r ≤ (insert b I).card)
  exact hd D (hh D hD' he) E hD

lemma middle_full (hp : capped p) (ha : a ∉ I) (hb : b ∉ insert a I)
    (hm : ∀ j ∈ insert a I, j < b) (hsize : 2*(k+1)+1 ≤ (insert b (insert a I)).card)
    (h : Ready p (insert b (insert a I)) (2*(k+1)) A)
    (hc : upperPiv I k (plus b A) (minus b A) = I.powersetCard (k+1))
    (hl : lowerPiv I a k (plus b A) (minus b A) = I.powersetCard k) :
    A = Height.cap (insert b (insert a I)) (k+1) := by
  apply h.full hp hb hm hsize
  intro E he
  rw [powersetCard_succ_insert ha] at he
  rcases mem_union.mp he with e | e
  · rw [← hc] at e
    exact (mem_sdiff.mp (mem_filter.mp e).2).1
  obtain ⟨F,hf,rfl⟩ := mem_image.mp e
  rw [← hl] at hf
  exact (mem_sdiff.mp (mem_filter.mp hf).2).1
end Ready
end PT
