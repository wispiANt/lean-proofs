module

public import ThreeWise.BallStats
public import ThreeWise.Scalars

@[expose] public section

open Finset
noncomputable section
namespace ThreeWise
variable {n u d a b c m : ℕ} {E F G : Family n} {p : Fin n}

theorem relative_nn (E : Family n) (a : ℕ) : 0 ≤ relative E a := by
  unfold relative
  positivity

theorem S_mono (n : ℕ) : Monotone (S n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [S_succ]
  omega

theorem balls_le (hu : u ≤ n) (h : a+b+c ≤ u) : S n a*S n b*S n c ≤ M n u := by
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (S_mono n (show a ≤ u-b-c by omega))))
    (balanced_max hu (show u-b-c+b+c = u by omega)).1

theorem budget (hu : u < n) (hs : a+b+c < u) (hm : m = min a (min b c))
    (hp : M n u ≤ E.card*F.card*G.card) :
    1-z n m ≤ z n (m+1)*relative E a*relative F b*relative G c := by
  have h (x y w : ℕ) (he : x+y+w < u) :
      (1-z n x)*S n x*S n y*S n w ≤ z n (x+1)*M n u := by
    rw [← z_identity (by omega),mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      rw [← mul_assoc]
      exact_mod_cast balls_le hu.le (show x+1+y+w ≤ u by omega)) (z_nonneg _ _)
  have h1 : (1-z n m)*S n a*S n b*S n c ≤ z n (m+1)*M n u := by
    rcases (show m = a ∨ m = b ∨ m = c by omega) with e|e|e
    · rw [e]; exact h a b c hs
    · rw [e]; linarith only [h b a c (by omega)]
    · rw [e]; linarith only [h c a b (by omega)]
  have h2 : (M n u:ℝ) ≤ (E.card:ℝ)*F.card*G.card := by exact_mod_cast hp
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (z_nonneg _ _))
  have ha := S_pos n a
  have hb := S_pos n b
  have hc := S_pos n c
  unfold relative
  field_simp
  linarith only [h3]

structure Small (E : Family n) (p : Fin n) (d a : ℕ) : Prop where
  right : Right E
  rare : Rare E p
  cap : Cap E d a
  valid : d ≤ 4
  rank : d*a < n

theorem Small.bound (h : Small E p d a) (hp : ∀ i, i ≤ p) (hm : m ≤ a) :
    relative E a ≤ W d (z n m) :=
  (shadow h.right hp h.rare h.cap h.valid h.rank).trans
    (W_anti h.valid (z_mono (Nat.zero_lt_of_lt p.isLt) hm))

theorem Small.zero (h : Small E p d 0) (hp : ∀ i, i ≤ p) : relative E 0 ≤ 1 := by
  have ht := h.bound hp (le_refl 0)
  have hd : (d:ℝ) ≤ 4 := by exact_mod_cast h.valid
  have le : (E.card:ℝ) ≤ 1/(1-d*(191/1000:ℝ)) := by
    simpa [relative,W,S] using ht
  have hs : (E.card:ℝ) < 5 := le.trans_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have h5 : E.card < 5 := by exact_mod_cast hs
  have hr := h.rare
  unfold Rare at hr
  have hz : degree E p = 0 := by omega
  have sub : E ⊆ {∅} := by
    intro X hx
    have hh := total_degree h.right hp
    rw [hz,mul_zero] at hh
    rw [mem_singleton,← card_eq_zero]
    have := single_le_sum (f := fun A : Finset (Fin n) => A.card)
      (fun _ _ => Nat.zero_le _) hx
    omega
  have := card_le_card sub
  simp only [card_singleton] at this
  simpa [relative,S] using (show (E.card:ℝ) ≤ 1 by exact_mod_cast this)

private theorem Small.at_one (h : Small E p d a) (hp : ∀ i, i ≤ p) :
    relative E a ≤ max 1 (W d (z n 1)) := by
  obtain _|a := a
  · exact (h.zero hp).trans (le_max_left _ _)
  exact (h.bound hp (by omega)).trans (le_max_right _ _)

theorem prod_le {x y A B C P Q : ℝ}
    (hy : 0 ≤ y) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : 1-x ≤ y*A*B*C) (hp : A ≤ P) (hq : B ≤ Q) (hr : C ≤ Q) :
    1-x ≤ y*P*Q^2 := by
  rw [sq,← mul_assoc]
  exact h.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp hy) hq hb
    (mul_nonneg hy (ha.trans hp))) hr hc (mul_nonneg (mul_nonneg hy (ha.trans hp)) (hb.trans hq)))

theorem budget_pos (hu : u < n) (hs : a+b+c < u)
    (hE : Small E p d a) (hd : d = 3 ∨ d = 4) (hF : Small F p 3 b) (hG : Small G p 3 c)
    (hmax : ∀ i, i ≤ p) (hp : M n u ≤ E.card*F.card*G.card) :
    0 < min a (min b c) := by
  by_contra! hz
  have h := budget hu hs (show 0 = min a (min b c) by omega) hp
  rw [z_zero,sub_zero] at h
  have he := hE.at_one hmax
  have hf := hF.at_one hmax
  have hg := hG.at_one hmax
  have hm := prod_le (x := 0) (z_nonneg _ _) (relative_nn _ _) (relative_nn _ _)
    (relative_nn _ _) (by rw [sub_zero]; exact h) he hf hg
  rw [sub_zero] at hm
  by_cases h1 : z n 1 ≤ 191/1000
  · have ha : max 1 (W d (z n 1)) ≤ W 4 (z n 1) := by
      rcases hd with rfl|rfl <;> apply max_le <;> unfold W <;> norm_num <;> linarith
    have hb : max 1 (W 3 (z n 1)) = W 3 (z n 1) := by
      apply max_eq_right; unfold W; norm_num; linarith
    rw [hb] at hm
    have hh := hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (z_nonneg _ _)) (sq_nonneg _))
    linarith only [hh,scalar43 (z n 1),z_nonneg n 1]
  · have ha : max 1 (W d (z n 1)) = 1 := by
      rcases hd with rfl|rfl <;> apply max_eq_left <;> unfold W <;> norm_num <;> linarith
    have hb : max 1 (W 3 (z n 1)) = 1 := by
      apply max_eq_left; unfold W; norm_num; linarith
    rw [ha,hb,one_pow,mul_one,mul_one] at hm
    exact (z_lt (show 1 < n by omega)).not_ge hm

end ThreeWise
