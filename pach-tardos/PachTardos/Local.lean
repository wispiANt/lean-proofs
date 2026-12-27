module

public import PachTardos.Neighbors
public import PachTardos.Single

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma split_length (h : t ≤ m) : (∃ s, m = t+2*s) ∨ (∃ s, m = t+2*s+1) := by
  by_cases e : (m-t)%2 = 0
  · exact .inl ⟨(m-t)/2,by omega⟩
  exact .inr ⟨(m-t)/2,by omega⟩

lemma pair_exists (p : Prob n) (hn : t ≤ n) : ∃ m, winsPair p t m := by
  let L := (range (n+1)).filter fun m => t ≤ m
  obtain ⟨m,hm,hh⟩ := exists_max_image L (P p t) ⟨t,by simp [L];omega⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  exact ⟨m,h2,Nat.le_of_lt_succ (mem_range.mp h1),fun j hj hj' =>
    hh j (mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩)⟩

lemma winsPair.eq (hm : winsPair p t m) (hk : winsPair p t k) : P p t m = P p t k :=
  le_antisymm (hk.2.2 _ hm.1 hm.2.1) (hm.2.2 _ hk.1 hk.2.1)

lemma winsPair.single (hp : capped p) (h : winsPair p t (t+2*s)) : wins p t s := by
  refine ⟨h.2.1,fun r hr => ?_⟩
  have hh := h.2.2 _ (by omega) hr
  rw [P_even,P_even] at hh
  nlinarith [G_pos hp t s]

lemma Dominates.decrease (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s)
    (hn : t+2*(s+2) ≤ n) : G p t (s+2) < G p t (s+1) := by
  let i : Fin n := ⟨t+2*(s+1),by omega⟩
  let j : Fin n := ⟨t+2*(s+1)+1,by omega⟩
  have hh := h.next hp ht (a := i) rfl
  rw [← sub_neg,G_change (a := i) (b := j) hp rfl rfl]
  refine mul_neg_of_pos_of_neg (factor_pos hp _) (sub_neg.mpr (hh.trans_le ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (odds_order hp (Nat.le_succ _))
    (zero_le_one.trans (odds_unit hp i)))
    (total_pos (fun i _ => odds_unit hp i) (by rw [first_card (by omega)];omega)).le

lemma Dominates.after (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s)
    (hr : s+1 < r) (hn : t+2*r ≤ n) : G p t r < G p t (s+1) := by
  have hh := h.decrease hp ht (by omega)
  suffices ∀ j, s+1 ≤ j → t+2*(j+1) ≤ n →
      G p t (j+1) < G p t j ∧ G p t (j+1) < G p t (s+1) by
    simpa [Nat.sub_add_cancel (show 1 ≤ r by omega)] using
      (this (r-1) (by omega) (by omega)).2
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact fun _ => ⟨hh,hh⟩
  | succ j _ ih =>
    intro hn'
    obtain ⟨hl,hu⟩ := ih (by omega)
    have hv := G_turn hp ht hn' hl.le
    exact ⟨hv,hv.trans hu⟩

lemma Dominates.unique (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s)
    (h' : Dominates p t r) : s = r := by
  have aux {u v} (hu : Dominates p t u) (hv : Dominates p t v) : v ≤ u := by
    by_contra! e
    have hn := hv.1
    rcases (Nat.succ_le_of_lt e).eq_or_lt with eq | hl
    · subst v
      let i : Fin n := ⟨t+2*(u+1),hn⟩
      exact (hu.next hp ht (a := i) rfl).not_ge (left_high hp ht (a := i) rfl hv.2.1).le
    exact (hv.before hp ht hl).not_ge (hu.after hp ht hl (by omega)).le
  exact le_antisymm (aux h' h) (aux h h')

lemma Dominates.bounds (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s)
    (hw : winsPair p t m) : t+2*s ≤ m ∧ m ≤ t+2*(s+1) := by
  rcases split_length hw.1 with ⟨r,rfl⟩ | ⟨r,rfl⟩
  · have hh := hw.single hp
    have hn := h.1
    have h1 : s ≤ r := by
      by_contra! e
      exact (h.before hp ht e).not_ge (hh.2 s (by omega))
    have h2 : r ≤ s+1 := by
      by_contra! e
      exact (h.after hp ht e hh.1).not_ge (hh.2 (s+1) (by have := hh.1;omega))
    omega
  have := h.unique hp ht hw.dominates
  omega

lemma Dominates.win (hp : capped p) (ht : 2 ≤ t) (h : Dominates p t s) :
    winsPair p t (t+2*s+1) := by
  obtain ⟨j,hj⟩ := pair_exists p (show t ≤ n by have := h.1;omega)
  have hh := h.bounds hp ht hj
  have he : P p t j ≤ P p t (t+2*s+1) := by
    rcases (show j = t+2*s ∨ j = t+2*s+1 ∨ j = t+2*(s+1) by omega) with rfl | rfl | rfl
    · exact h.2.1
    · exact le_rfl
    exact h.2.2 hj.2.1
  exact ⟨by omega,h.1,fun k hk hn => (hj.2.2 k hk hn).trans he⟩
end PT
