module

public import PachTardos.Score

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma first_two (ha : a.val = m) (hb : b.val = m+1) :
    first n (m+2) = insert b (insert a (first n m)) := by
  have h1 := first_step a
  have h2 := first_step b
  rw [ha] at h1
  rw [hb,h1] at h2
  exact h2

lemma G_change (hp : capped p) (ha : a.val = t+2*k) (hb : b.val = t+2*k+1) :
    G p t (k+1) - G p t k = factor p (first n (t+2*(k+1))) *
      (total (odds p) (first n (t+2*k)) (k+1) -
        odds p a * odds p b * total (odds p) (first n (t+2*k)) k) := by
  unfold G H
  rw [show t+2*(k+1) = t+2*k+2 by omega,first_two ha hb]
  exact cut_change hp (by simp [ha]) (by simp [hb,show b ≠ a by omega]) k

lemma odds_order (hp : capped p) {x y : Fin n} (h : x.val ≤ y.val) :
    odds p x ≤ odds p y := odds_mono hp (hp.1 (Fin.le_def.mpr h))

lemma G_turn (hp : capped p) (ht : 2 ≤ t) (hn : t+2*(k+2) ≤ n)
    (h : G p t (k+1) ≤ G p t k) : G p t (k+2) < G p t (k+1) := by
  let a : Fin n := ⟨t+2*k,by omega⟩
  let b : Fin n := ⟨t+2*k+1,by omega⟩
  let c : Fin n := ⟨t+2*(k+1),by omega⟩
  let d : Fin n := ⟨t+2*(k+1)+1,by omega⟩
  let I := first n (t+2*k)
  have ha : a ∉ I := by simp [I,a]
  have hb : b ∉ insert a I := by simp [I,b,a]
  have hl := sub_nonpos.mpr h
  rw [G_change (a := a) (b := b) hp rfl rfl] at hl
  have h0 := sub_nonpos.mp (nonpos_of_mul_nonpos_right hl (factor_pos hp _))
  have hw : ∀ j ∈ I, 1 ≤ odds p j := fun j _ => odds_unit hp j
  have hh : ∀ j ∈ I, odds p j ≤ odds p b :=
    fun j hj => odds_order hp (by have := first_mem.mp hj; dsimp [b]; omega)
  have h1 := turn ha hb hw hh (odds_unit hp a) (odds_order hp (Nat.le_succ _))
    (by rw [first_card (by omega)];omega) h0
  have he : first n (t+2*(k+1)) = insert b (insert a I) := by
    rw [show t+2*(k+1) = t+2*k+2 by omega]
    exact first_two rfl rfl
  rw [← he] at h1
  have h2 := mul_le_mul (odds_order hp (x := b) (y := c) (by simp [b,c]))
    (odds_order hp (x := b) (y := d) (by simp [b,d]))
    (zero_le_one.trans (odds_unit hp b)) (zero_le_one.trans (odds_unit hp c))
  have h3 := total_pos (I := first n (t+2*(k+1))) (k := k+1)
    (fun j _ => odds_unit hp j) (by rw [first_card (by omega)];omega)
  rw [← sub_neg,G_change (a := c) (b := d) hp rfl rfl]
  exact mul_neg_of_pos_of_neg (factor_pos hp _) (sub_neg.mpr
    (h1.trans_le (mul_le_mul_of_nonneg_right h2 h3.le)))

lemma G_earlier (hp : capped p) (ht : 2 ≤ t) (hn : t+2*(k+1) ≤ n)
    (h : G p t k ≤ G p t (k+1)) (hr : r ≤ k) :
    G p t r ≤ G p t k ∧ (r < k → G p t r < G p t k) := by
  induction k with
  | zero => simp [show r = 0 by omega]
  | succ k ih =>
    rcases hr.eq_or_lt with rfl | hlt
    · simp
    have hs : G p t k < G p t (k+1) :=
      lt_of_not_ge fun e => h.not_gt (G_turn hp ht hn e)
    have hl := (ih (by omega) hs.le (by omega)).1.trans_lt hs
    exact ⟨hl.le,fun _ => hl⟩

theorem singleTies_proof : SingleTies := by
  intro n p t hp ht _ s r hs hr
  by_contra! h
  cases s with
  | zero => omega
  | succ k =>
    have hh := G_earlier hp ht hs.1 (hs.2 k (by have := hs.1; omega))
      (show r ≤ k by omega)
    exact (hr.2 k (by have := hs.1; omega)).not_gt (hh.2 (by omega))
end PT
