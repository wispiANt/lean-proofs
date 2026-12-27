module

public import PachTardos.Full

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

namespace Ready
lemma project_score (hp : capped p) (hb : b ∉ I) (hm : ∀ j ∈ I, j < b)
    (h : Ready p (insert b I) r A) {C Z : Family n}
    (hm' : Middle (plus b A) (minus b A) r C Z) :
    score p (insert b I) A =
    score p I (projected (plus b A) (minus b A) r Z) +
      factor p (insert b I) * (weight (odds p) C - odds p b * weight (odds p) Z) := by
  rw [score,split_weight _ b A,(h.trade hp hb hm).cost hm',mul_add,← mul_assoc,
    factor_step hp hb,score]

lemma odd (hp : capped p) (hb : b ∉ I) (hm : ∀ j ∈ I, j < b)
    (h : Ready p (insert b I) (2*k+1) A) :
    ∃ D, Solo I (2*k) D ∧ Height.shifted I D ∧ score p (insert b I) A = score p I D ∧
    ((odds p b = 1 → ∀ E ∈ D, E.card ≤ k) → plus b A = minus b A) := by
  have g := h.trade hp hb hm
  have md := odd_middle (plus b A) (minus b A) k
  obtain ⟨hs,hc⟩ := g.projection md
  refine ⟨_,⟨hs,hc⟩,?_,?_,?_⟩
  · intro E he x hx y hy hxy hn
    have hyb : b ≠ y := fun e => hb (e.symm ▸ hy)
    rcases mem_union.mp he with he | he
    · obtain ⟨he,hE⟩ := minus_iff.mp he
      have hh := h.shift _ hE x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
        hxy (by simp [hn,hyb.symm])
      rw [erase_insert_of_ne (show b ≠ x by rintro rfl;contradiction),insert_comm] at hh
      exact mem_union_left _ (minus_iff.mpr ⟨by simp [he,hyb],hh⟩)
    rw [union_empty] at he
    obtain ⟨he,hsize⟩ := mem_filter.mp he
    have hh := h.shift_plus hb _ (mem_sdiff.mp he).1 x hx y hy hxy hn
    by_cases e : insert y (E.erase x) ∈ minus b A
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hh,e⟩,by
      rwa [card_insert_of_notMem (by simp [hn]),card_erase_add_one hx]⟩))
  · simpa [weight] using h.project_score hp hb hm md
  · intro hh
    refine g.empty_of_high md rfl rfl ?_
    rcases g.large.eq_or_lt with e | e
    · refine eq_empty_iff_forall_notMem.mpr fun E he => ?_
      have h1 := hh e.symm E (mem_union_right _ (mem_union_left _ he))
      have h2 := (mem_filter.mp he).2
      omega
    exact (g.trades.2 e).1

lemma even (hp : capped p) (ha : a ∉ I) (hb : b ∉ insert a I)
    (hm : ∀ j ∈ insert a I, j < b) (hn : ∀ j ∈ I, j < a)
    (hsize : 2*k+2 ≤ I.card)
    (h : Ready p (insert b (insert a I)) (2*(k+1)) A) :
    let J := insert a I
    let K := insert b J
    let delta := mass p (cut K (k+1)) - mass p (cut I k)
    ∃ D, Solo J (2*k+1) D ∧ score p K A ≤ score p J D + max 0 delta ∧
      (score p K A = score p J D + max 0 delta →
        A = Height.cap K (k+1) ∨ plus b A = minus b A) := by
  dsimp only
  have g := h.trade hp hb hm
  have md := even_middle ha g.toFeasible
  obtain ⟨hs,hc⟩ := g.projection md
  have hw := fun (j : Fin n) (_ : j ∈ I) => odds_unit hp j
  have hh : ∀ j ∈ I, odds p j ≤ odds p a :=
    fun j hj => odds_mono hp (hp.1 (hn j hj).le)
  have hab := odds_mono hp (hp.1 (hm a (mem_insert_self _ _)).le)
  obtain ⟨hl,he⟩ := cost_of_projection ha (h.shifted hp hb hm hn) g.optimal
    hw hh (odds_unit hp a) hab (by omega)
  have hh' := h.project_score hp hb hm md
  unfold containing at hh'
  rw [removed_weight ha _ (show lowerPiv I a k (plus b A) (minus b A) ⊆ I.powersetCard k from
    fun _ e => (mem_filter.mp e).1),← mul_assoc (odds p b),mul_comm (odds p b)] at hh'
  have hf := factor_pos hp (insert b (insert a I))
  rw [cut_change hp ha hb,← mul_zero (factor p (insert b (insert a I))),
    ← mul_max_of_nonneg _ _ hf.le]
  refine ⟨_,⟨hs,by convert hc using 1 <;> omega⟩,?_,?_⟩
  · rw [hh']
    exact add_le_add_right (mul_le_mul_of_nonneg_left hl hf.le) _
  intro eq
  rw [hh'] at eq
  rcases he (.inr (by omega)) (mul_left_cancel₀ hf.ne' (add_left_cancel eq)) with
    ⟨hu,hl',_⟩ | ⟨hu,hl',hd⟩
  · left
    apply h.middle_full hp ha hb hm _ hu hl'
    rw [card_insert_of_notMem hb,card_insert_of_notMem ha]
    omega
  right
  have hB : 1 < odds p b := by
    by_contra! hle
    have ha' := le_antisymm (hab.trans hle) (odds_unit hp a)
    have hb' := le_antisymm hle (odds_unit hp b)
    rw [ha',hb',one_mul,one_mul,sub_nonpos] at hd
    exact (rank_gt hw hh hsize).not_ge hd
  exact g.empty_of_high md hu (by simp [containing,hl']) (g.trades.2 hB).1
end Ready
end PT
