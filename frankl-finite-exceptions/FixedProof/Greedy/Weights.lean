module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic
public import Joined.LastTools.Esymm

@[expose] public section

/-! Lemma 33: symmetric sums of the weights of the tilt (Lemma 27 applied). -/
open Finset
open scoped BigOperators

namespace Last.Greedy
open LastTools
variable {α : Type*} [DecidableEq α] {I A : Finset α} {w : α → ℝ} {k D : ℕ} {W β s : ℝ}

theorem es_mono {A B : Finset α} (hAB : A ⊆ B) (hw : ∀ x ∈ B, 0 ≤ w x) (k : ℕ) : es A w k ≤ es B w k :=
  sum_le_sum_of_subset_of_nonneg (powersetCard_mono hAB) fun _ hS _ => prod_nonneg fun x hx => hw x ((mem_powersetCard.mp hS).1 hx)

/-- an exchange changes the symmetric sum little -/
theorem es_exchange (hw : ∀ x ∈ I, 0 ≤ w x) (hA : A ⊆ I) {x y : α} (hx : x ∈ A) (hy : y ∈ I \ A) (hW : ∀ x ∈ A, w x ≤ W)
    (hs : 0 < s) (h : s ≤ ∑ x ∈ A, w x - k * W) :
    |es (insert y (A.erase x)) w (k + 1) - es A w (k + 1)| ≤ (k + 1) / s * |w x - w y| * es A w (k + 1) := by
  obtain ⟨yI, yA⟩ := mem_sdiff.mp hy
  have hwA : ∀ z ∈ A, 0 ≤ w z := fun z hz => hw z (hA hz)
  have h1 : y ∉ A.erase x := fun h => yA (mem_of_mem_erase h)
  rw [es_insert h1, es_erase hx, show es (A.erase x) w (k + 1) + w y * es (A.erase x) w k - (es (A.erase x) w (k + 1) + w x * es (A.erase x) w k) =
    -((w x - w y) * es (A.erase x) w k) by ring, abs_neg, abs_mul, abs_of_nonneg (es_nonneg (fun z hz => hwA z (mem_of_mem_erase hz)) k),
    ← es_erase hx, mul_comm (_ / _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h2 := es_mono (erase_subset x A) hwA k
  have h3 := le_es_succ hwA hW k
  have h4 : s * es A w k ≤ (k + 1) * es A w (k + 1) := (mul_le_mul_of_nonneg_right h (es_nonneg hwA k)).trans h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  nlinarith

/-- double counting: the mean of the symmetric sum over the `a`-subsets -/
theorem sum_es {a : ℕ} (haI : a ≤ I.card) (hD : D ≤ a) : ∑ A ∈ powersetCard a I, es A w D = (I.card - D).choose (a - D) * es I w D := by
  unfold es
  have e := sum_comm' (s := powersetCard a I) (t := fun A => powersetCard D A) (t' := powersetCard D I)
    (s' := fun S => (powersetCard a I).filter fun A => S ⊆ A) (fun A S => by
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h3.trans h1, h4⟩, fun ⟨⟨⟨h1, h2⟩, h3⟩, _, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩)
    (f := fun _ S => ∏ x ∈ S, w x)
  rw [mul_sum, e]
  · refine sum_congr rfl fun S hS => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hS
    rw [sum_const, nsmul_eq_mul]
    congr 2
    rw [← h2, ← card_sdiff_of_subset h1, ← card_powersetCard]
    refine card_bij' (fun A _ => A \ S) (fun T _ => T ∪ S) (fun A hA => ?_) (fun T hT => ?_) (fun A hA => ?_) (fun T hT => ?_)
    · obtain ⟨h3, h4⟩ := mem_filter.mp hA; obtain ⟨h3, h5⟩ := mem_powersetCard.mp h3
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff h3 le_rfl, by rw [card_sdiff_of_subset h4, h5]⟩
    · obtain ⟨h3, h4⟩ := mem_powersetCard.mp hT
      have : Disjoint T S := disjoint_of_subset_left h3 sdiff_disjoint
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (h3.trans sdiff_subset) h1, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint this, h4]; omega
    · exact sdiff_union_of_subset (mem_filter.mp hA).2
    · obtain ⟨h3, _⟩ := mem_powersetCard.mp hT
      have : Disjoint T S := disjoint_of_subset_left h3 sdiff_disjoint
      exact union_sdiff_cancel_right this

/-! ## Inclusion probabilities -/

/-- the weights are close to one on average, and none is large -/
structure Mild (I : Finset α) (w : α → ℝ) (D : ℕ) (W β : ℝ) : Prop where
  pos : ∀ x ∈ I, 0 < w x
  le : ∀ x ∈ I, w x ≤ W
  hD : 1 ≤ D
  hI : 0 < I.card
  sum : |∑ x ∈ I, w x - I.card| ≤ β * I.card
  small : D * W ≤ β * I.card
  hβ : β ≤ 1 / 8

namespace Mild
variable (g : Mild I w D W β)
include g

theorem M0 : (0 : ℝ) < I.card := by exact_mod_cast g.hI
theorem W0 : 0 < W := by obtain ⟨x, hx⟩ := card_pos.mp g.hI; exact (g.pos x hx).trans_le (g.le x hx)
theorem β0 : 0 ≤ β := by
  have := (abs_nonneg _).trans g.sum; have := g.M0
  by_contra h; push Not at h; nlinarith

/-- removing one label -/
theorem erase_ge {J : Finset α} (hJ : J ⊆ I) (hs : (1 - β) * I.card - 2 * W ≤ ∑ x ∈ J, w x) {x : α} (hx : x ∈ J) (hk : k + 1 ≤ D) (h2 : (∑ x ∈ J, w x) - w x ≥ (1 - β) * I.card - 2 * W) :
    es J w k ≤ (1 + 2 * β) * es (J.erase x) w k := by
  have M0 := g.M0; have W0 := g.W0; have b0 := g.β0
  have hw : ∀ z ∈ J, 0 ≤ w z := fun z hz => (g.pos z (hJ hz)).le
  have hw' : ∀ z ∈ J.erase x, 0 ≤ w z := fun z hz => hw z (mem_of_mem_erase hz)
  rcases k with _ | k
  · rw [es_zero, es_zero]; linarith
  have e0 := es_nonneg hw' k
  have h3 := le_es_succ hw' (fun z hz => g.le z (hJ (mem_of_mem_erase hz))) k
  have h4 : ∑ z ∈ J.erase x, w z = (∑ z ∈ J, w z) - w x := by rw [← sum_erase_add J w hx]; ring
  rw [h4] at h3
  have hk' : ((k : ℝ) + 2) ≤ D := by exact_mod_cast hk
  have h5 : (k + 2) * W ≤ β * I.card := (mul_le_mul_of_nonneg_right hk' W0.le).trans g.small
  have h6 : (1 - 2 * β) * I.card * es (J.erase x) w k ≤ (k + 1) * es (J.erase x) w (k + 1) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ e0) h3
    linarith
  rw [es_erase hx]
  have h7 : w x * es (J.erase x) w k ≤ W * es (J.erase x) w k := mul_le_mul_of_nonneg_right (g.le x (hJ hx)) e0
  have e1 := es_nonneg hw' (k + 1)
  have h8 : (1 - 2 * β) * I.card * (W * es (J.erase x) w k) ≤ β * I.card * es (J.erase x) w (k + 1) := by
    calc _ = W * ((1 - 2 * β) * I.card * es (J.erase x) w k) := by ring
      _ ≤ W * ((k + 1) * es (J.erase x) w (k + 1)) := by gcongr
      _ = (k + 1) * W * es (J.erase x) w (k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) e1
  have hβ := g.hβ
  have h9 : W * es (J.erase x) w k ≤ 2 * β * es (J.erase x) w (k + 1) := by
    have p : 0 < (1 - 2 * β) * I.card := mul_pos (by linarith) M0
    refine le_of_mul_le_mul_left (h8.trans ?_) p
    have : β * I.card * es (J.erase x) w (k + 1) * (2 * (1 - 2 * β) - 1) ≥ 0 := mul_nonneg (by positivity) (by linarith)
    nlinarith
  linarith

/-- the quotient in Lemma 27 (b) is `D/M` up to a factor `1 + O(β)` -/
theorem quot {x y : α} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    |es ((I.erase x).erase y) w (D - 1) / es I w D - D / I.card| ≤ 8 * β * (D / I.card) := by
  have M0 := g.M0; have W0 := g.W0; have b0 := g.β0; have hβ := g.hβ
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by have := g.hD; omega⟩
  rw [Nat.add_sub_cancel]
  have hs := abs_le.mp g.sum
  have sm := g.small
  push_cast at sm ⊢
  have hw : ∀ z ∈ I, 0 ≤ w z := fun z hz => (g.pos z hz).le
  have wx := g.le x hx; have wy := g.le y hy
  have wx0 := hw x hx; have wy0 := hw y hy
  have s1 : ∑ z ∈ I.erase x, w z = ∑ z ∈ I, w z - w x := by rw [← sum_erase_add I w hx]; ring
  have a1 := g.erase_ge (k := k) le_rfl (by linarith) hx le_rfl (by linarith)
  have a2 := g.erase_ge (k := k) (erase_subset x I) (by rw [s1]; linarith) (mem_erase.mpr ⟨hxy.symm, hy⟩) le_rfl (by rw [s1]; linarith)
  have a3 := es_mono ((erase_subset y _).trans (erase_subset x I)) hw k
  have b1 := le_es_succ hw g.le k
  have b2 := es_succ_le hw k
  set E' := es ((I.erase x).erase y) w k
  set E0 := es I w k
  set E1 := es I w (k + 1)
  have E'0 : 0 ≤ E' := es_nonneg (fun z hz => hw z (mem_of_mem_erase (mem_of_mem_erase hz))) k
  have E00 : 0 ≤ E0 := es_nonneg hw k
  have E10 : 0 ≤ E1 := es_nonneg hw _
  have k0 : (0 : ℝ) < k + 1 := by positivity
  have c1 : (1 - 2 * β) * I.card * E0 ≤ (k + 1) * E1 := (mul_le_mul_of_nonneg_right (by nlinarith) E00).trans b1
  have c2 : (k + 1) * E1 ≤ (1 + β) * I.card * E0 := b2.trans (mul_le_mul_of_nonneg_right (by linarith) E00)
  have c3 : E0 ≤ (1 + 2 * β) ^ 2 * E' := by
    refine a1.trans ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans_eq (by ring))
  have E1p : 0 < E1 := by
    rcases E10.eq_or_lt with h | h
    · exfalso
      rw [← h, mul_zero] at c1
      have p : 0 < (1 - 2 * β) * I.card := mul_pos (by linarith) M0
      have z : E0 = 0 := le_antisymm (by by_contra h'; push Not at h'; nlinarith [mul_pos p h']) E00
      have hc : k + 1 ≤ I.card := by
        have w1 : (k + 1 : ℝ) * W ≤ 1 / 8 * I.card := sm.trans (by gcongr)
        have w2 : (∑ z ∈ I, w z) ≤ I.card * W := (sum_le_sum g.le).trans_eq (by rw [sum_const, nsmul_eq_mul])
        have w3 : 7 / 8 ≤ W := by
          have : 7 / 8 * (I.card : ℝ) ≤ I.card * W := by nlinarith
          nlinarith
        have : (k + 1 : ℝ) ≤ I.card := by nlinarith
        exact_mod_cast this
      exact (es_pos g.pos hc).ne h
    · exact h
  have M1 : (0 : ℝ) < I.card := M0
  have u1 : E' * I.card ≤ (1 + 8 * β) * ((k + 1) * E1) := by
    have : (1 - 2 * β) * (E' * I.card) ≤ (k + 1) * E1 := by
      calc _ = (1 - 2 * β) * I.card * E' := by ring
        _ ≤ (1 - 2 * β) * I.card * E0 := mul_le_mul_of_nonneg_left a3 (mul_nonneg (by linarith) M0.le)
        _ ≤ _ := c1
    have q : 1 ≤ (1 + 8 * β) * (1 - 2 * β) := by nlinarith
    have : E' * I.card ≤ (1 + 8 * β) * (1 - 2 * β) * (E' * I.card) := le_mul_of_one_le_left (by positivity) q
    nlinarith
  have u2 : (1 - 8 * β) * ((k + 1) * E1) ≤ E' * I.card := by
    have t1 : (k + 1) * E1 ≤ (1 + β) * (1 + 2 * β) ^ 2 * (E' * I.card) := by
      refine c2.trans ((mul_le_mul_of_nonneg_left c3 (by positivity)).trans_eq (by ring))
    have q : (1 - 8 * β) * ((1 + β) * (1 + 2 * β) ^ 2) ≤ 1 := by
      have : 0 ≤ β ^ 2 := sq_nonneg _
      have : 0 ≤ β ^ 3 := by positivity
      have : 0 ≤ β ^ 4 := by positivity
      nlinarith
    calc _ ≤ (1 - 8 * β) * ((1 + β) * (1 + 2 * β) ^ 2 * (E' * I.card)) := mul_le_mul_of_nonneg_left t1 (by linarith)
      _ = (1 - 8 * β) * ((1 + β) * (1 + 2 * β) ^ 2) * (E' * I.card) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) q
  rw [show E' / E1 - (k + 1) / (I.card : ℝ) = (E' * I.card - (k + 1) * E1) / (E1 * I.card) by field_simp, abs_div, abs_of_pos (mul_pos E1p M0),
    div_le_iff₀ (mul_pos E1p M0), abs_le]
  have : 8 * β * ((k + 1) / (I.card : ℝ)) * (E1 * I.card) = 8 * β * ((k + 1) * E1) := by field_simp
  rw [this]
  constructor <;> linarith

/-- the mean of a centred linear function of the weighted set -/
theorem mean {c : α → ℝ} (hc : ∑ x ∈ I, c x = 0) :
    |∑ x ∈ I, c x * wincl I w D {x} - D / I.card * ∑ x ∈ I, c x * (w x - 1)| ≤
      8 * β * (D / I.card) * √(∑ x ∈ I, c x ^ 2) * √(∑ x ∈ I, (w x - 1) ^ 2) := by
  have M0 := g.M0; have b0 := g.β0
  -- the pair form
  have pair : ∀ f : α → ℝ, ∑ x ∈ I, ∑ y ∈ I, (c x - c y) * (f x - f y) = 2 * I.card * ∑ x ∈ I, c x * f x := fun f => by
    have e : ∀ x ∈ I, ∑ y ∈ I, (c x - c y) * (f x - f y) = I.card * (c x * f x) - c x * ∑ y ∈ I, f y + ∑ y ∈ I, c y * f y := fun x _ => by
      calc _ = ∑ y ∈ I, (c x * f x - c x * f y - f x * c y + c y * f y) := sum_congr rfl fun y _ => by ring
        _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, ← mul_sum, ← mul_sum, hc, nsmul_eq_mul]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hc, sum_const, nsmul_eq_mul]; ring
  obtain ⟨k, hk⟩ : ∃ k, D = k + 1 := ⟨D - 1, by have := g.hD; omega⟩
  have q : ∀ x ∈ I, ∀ y ∈ I, |(c x - c y) * (wincl I w D {x} - wincl I w D {y}) - D / I.card * ((c x - c y) * ((w x - 1) - (w y - 1)))| ≤
      8 * β * (D / I.card) * (|c x - c y| * |(w x - 1) - (w y - 1)|) := fun x hx y hy => by
    by_cases hxy : x = y
    · rw [hxy]; simp
    have h1 := g.quot hx hy hxy
    have h2 : wincl I w D {x} - wincl I w D {y} = (w x - w y) * (es ((I.erase x).erase y) w (D - 1) / es I w D) := by
      rw [hk, Nat.add_sub_cancel, wincl_sub_wincl hx hy hxy, mul_div_assoc]
    rw [h2, show (c x - c y) * ((w x - w y) * (es ((I.erase x).erase y) w (D - 1) / es I w D)) - D / I.card * ((c x - c y) * ((w x - 1) - (w y - 1))) =
      (c x - c y) * ((w x - 1) - (w y - 1)) * (es ((I.erase x).erase y) w (D - 1) / es I w D - D / I.card) by ring, abs_mul, abs_mul, mul_comm (8 * β * _)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have cs : ∑ x ∈ I, ∑ y ∈ I, |c x - c y| * |(w x - 1) - (w y - 1)| ≤ 2 * I.card * (√(∑ x ∈ I, c x ^ 2) * √(∑ x ∈ I, (w x - 1) ^ 2)) := by
    rw [← sum_product']
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [sq_abs]
    have sq2 : ∀ f : α → ℝ, ∑ p ∈ I ×ˢ I, (f p.1 - f p.2) ^ 2 ≤ 2 * I.card * ∑ x ∈ I, f x ^ 2 := fun f => by
      rw [sum_product]
      have e : ∀ x ∈ I, ∑ y ∈ I, (f x - f y) ^ 2 = I.card * f x ^ 2 - 2 * f x * ∑ y ∈ I, f y + ∑ y ∈ I, f y ^ 2 := fun x _ => by
        calc _ = ∑ y ∈ I, (f x ^ 2 - 2 * f x * f y + f y ^ 2) := sum_congr rfl fun y _ => by ring
          _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum, nsmul_eq_mul]
      rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
      nlinarith [sq_nonneg (∑ y ∈ I, f y)]
    have h1 := Real.sqrt_le_sqrt (sq2 c)
    have h2 := Real.sqrt_le_sqrt (sq2 fun x => w x - 1)
    refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    have p0 : (0 : ℝ) ≤ 2 * I.card := by positivity
    rw [Real.sqrt_mul p0 (∑ x ∈ I, c x ^ 2), Real.sqrt_mul p0 (∑ x ∈ I, (w x - 1) ^ 2)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * I.card by positivity)
    linear_combination (√(∑ x ∈ I, c x ^ 2) * √(∑ x ∈ I, (w x - 1) ^ 2)) * this
  have M2 : (0 : ℝ) < 2 * I.card := by linarith
  refine le_of_mul_le_mul_left ?_ M2
  rw [← abs_of_pos M2, ← abs_mul, abs_of_pos M2, mul_sub, ← pair, mul_left_comm, ← pair, mul_sum, ← sum_sub_distrib]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => q x hx y hy)).trans ?_)
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left cs (by positivity)).trans_eq (by ring)

end Mild
end Last.Greedy
