module

public import PachTardos.Support

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

namespace Extension
variable {q : Prob n} (h : Extension p q)
include h

lemma prefix_sub (hm : m ≤ (support p).card) : first n m ⊆ support p :=
  (first_sub hm).trans h.base.initial.ge

lemma candidate (hm : t+2*s ≤ (support p).card) : G p t s = G q t s :=
  ((depends_cut _ _).mono (h.prefix_sub hm)).mass_eq h.same

lemma dec (ht : 1 ≤ t) (hn : t+2*(k+1) ≤ n) (hs : (support p).card < t+2*(k+1)) :
    G q t (k+1) < G q t k := by
  let a : Fin n := ⟨t+2*k,by omega⟩
  let b : Fin n := ⟨t+2*k+1,by omega⟩
  let I := first n (t+2*k)
  have hb : b ∉ support p := by
    rw [h.base.initial,first_mem]
    dsimp [b];omega
  have hh := (h.tiny b hb).1
  have ha := odds_unit h.cap a
  have hw (i) (_ : i ∈ I) := odds_unit h.cap i
  have he : I.card = t+2*k := first_card (by omega)
  have hk : k ≤ I.card := by omega
  have hl := (S_bounds hw (fun i hi => odds_order h.cap
    (show i.val ≤ a.val from (first_mem.mp hi).le)) hk).2
  have h1 : (I.card : ℝ)-k < odds q b :=
    lt_of_le_of_lt ((sub_le_self _ (Nat.cast_nonneg k)).trans (by exact_mod_cast (show I.card ≤ n by omega))) hh
  have h2 : S (odds q) I k < odds q a * odds q b := by
    rw [mul_comm (odds q a)]
    exact hl.trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_one.trans_le ha))
  rw [S,div_lt_iff₀ (total_pos hw hk)] at h2
  rw [← sub_neg,G_change (a := a) (b := b) h.cap rfl rfl]
  exact mul_neg_of_pos_of_neg (factor_pos h.cap _) (sub_neg.mpr
    ((le_mul_of_one_le_left (total_pos hw (show k+1 ≤ I.card by omega)).le
      (by exact_mod_cast Nat.succ_pos k)).trans_lt h2))

lemma supported (ht1 : 1 ≤ t) (ht : t ≤ (support p).card) (hw : wins q t s) : t+2*s ≤ (support p).card := by
  cases s with
  | zero => simpa
  | succ k =>
    by_contra! hs
    exact (h.dec ht1 hw.1 hs).not_ge (hw.2 k (by have := hw.1;omega))

lemma best (hs : m ≤ (support p).card) (hb : PT.best q I m) :
    I ⊆ support p ∧ PT.best p I m := by
  have hI : I ⊆ support p := by
    intro i hi
    by_contra e
    have hh : support p ⊆ I := fun j hj => by
      by_contra hj'
      exact (h.less j hj i e).not_ge (hb.2 i hi j hj')
    exact e ((eq_of_subset_of_card_le hh (hb.1.le.trans hs)).ge hi)
  refine ⟨hI,hb.1,?_⟩
  intro i hi j hj
  by_cases he : j ∈ support p
  · rw [h.same j he,h.same i (hI hi)]
    exact hb.2 i hi j hj
  rw [h.base.zero he]
  exact (h.base.range i).1

lemma winner_top (hs : (support p).Nonempty) (hi : top q a) :
    a ∈ support p ∧ top p a := by
  obtain ⟨j,hj⟩ := hs
  have ha : a ∈ support p := by
    by_contra e
    exact (h.less j hj a e).not_ge (hi j)
  refine ⟨ha,fun i => ?_⟩
  by_cases e : i ∈ support p
  · rw [h.same i e,h.same a ha];exact hi i
  rw [h.base.zero e]
  exact (h.base.range a).1

lemma same_fair : fair p = fair q := by
  ext j
  rw [mem_fair,mem_fair]
  by_cases e : j ∈ support p
  · rw [h.same j e]
  rw [h.base.zero e]
  exact iff_of_false (by norm_num) (h.tiny j e).2.ne
end Extension
end PT
