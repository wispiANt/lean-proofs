module

public import LargeN.FracDefs2
public import LargeN.OneLevel

@[expose] public section

/-! # 3.5, steps (b) and (c): the classes `W⁺(x)`, `W⁻(x)` of one good vertex -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} [Fintype V] {Q G : V → V → Prop} {K : ℝ}

/-! ### Real inequalities -/

/-- `|r - 1| ≤ ρ/2 + 2g(r)/ρ`, cleared of denominators. -/
lemma local_abs {r ρ : ℝ} (hr : 0 < r) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) :
    ρ * r * |r - 1| ≤ ρ ^ 2 * r / 2 + (r - 1) ^ 2 := by
  rw [← sq_abs (r - 1)]
  have hs := abs_nonneg (r - 1)
  by_cases h : r ≤ 2
  · have : 0 ≤ ρ ^ 2 * (r * (2 - r)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hr.le (by linarith))
    nlinarith [sq_nonneg (|r - 1| - ρ * r / 2)]
  · rw [abs_of_pos (by linarith : 0 < r - 1)]
    have h2 : ρ * r ≤ r - 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ r - 1)
    have : 0 ≤ ρ ^ 2 * r / 2 := by positivity
    nlinarith

/-- The deviation of `r` from `1` in terms of the defect `T`. -/
lemma local_dev {r ρ T : ℝ} (hr : 0 < r) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) (hT : 0 ≤ T)
    (h : (r - ρ ^ 2 + (1 - ρ ^ 2) / r) / 2 - 1 ≤ T) : |r - 1| ≤ 4 * ρ + 3 * T / ρ := by
  have a := local_abs hr h0 h1
  have t1 : ρ ^ 2 ≤ 1 / 4000000 := by nlinarith
  have h' : (r - 1) ^ 2 ≤ r * (2 * T + ρ ^ 2) + ρ ^ 2 := by
    have e : (1 - ρ ^ 2) / r * r = 1 - ρ ^ 2 := div_mul_cancel₀ _ hr.ne'
    nlinarith [mul_le_mul_of_nonneg_right h hr.le]
  have h2 : (r - 1) ^ 2 ≤ r * (3 * T + 7 / 2 * ρ ^ 2) := by
    by_cases hr2 : 1 / 2 ≤ r
    · nlinarith [mul_nonneg hr.le hT, mul_le_mul_of_nonneg_left hr2 (sq_nonneg ρ)]
    · have : 1 / 4 ≤ (r - 1) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hr.le hT, mul_nonneg hr.le (sq_nonneg ρ)]
  have h3 : ρ * |r - 1| ≤ 4 * ρ ^ 2 + 3 * T := by
    refine le_of_mul_le_mul_left ?_ hr
    nlinarith
  have e : 4 * ρ + 3 * T / ρ = (4 * ρ ^ 2 + 3 * T) / ρ := by field_simp
  rw [e, le_div_iff₀ h0]; linarith

/-- Markov's inequality for a filtered sum. -/
lemma local_markov (p : V → Prop) (f : V → ℝ) {c B : ℝ} (hc : 0 < c) (hf : ∀ v, 0 ≤ f v)
    (h : ∑ v with p v, f v ≤ B) : (#{v | p v ∧ c < f v} : ℝ) ≤ B / c := by
  rw [le_div_iff₀ hc, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ f c fun v hv => (mem_filter.1 hv).2.2.le).trans
    ((sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hf v).trans h)
  intro v hv; simp only [mem_filter] at hv ⊢; tauto

/-! ### Symmetry -/

lemma ww_flip (x x' : V) : ww (fun x y => Q y x) K x x' = ww Q K x x' := by
  unfold ww; rw [add_comm]; rfl

lemma GoodV.flip {θ μ : ℝ} {z : V → V → ℝ} {x : V} (h : GoodV G Q K θ z μ x) :
    GoodV G (fun x y => Q y x) K θ z μ x where
  v1 := by simp only [ww_flip]; exact h.v1
  v2 := (sum_congr rfl fun _ _ => abs_sub_comm _ _).trans_le h.v2
  v3 := (sum_congr rfl fun _ _ => add_comm _ _).trans_le h.v3
  v4 := by simp only [tt_flip]; rw [add_comm]; exact h.v4

/-! ### Step (b) -/

lemma ww_le_add (hK : 0 < K) (x x' : V) : ww Q K x x' ≤ wp Q K x x' + wm Q K x x' := by
  have a := div_nonneg (jp_nonneg (Q := Q) x x') hK.le
  have b := div_nonneg (jm_nonneg (Q := Q) x x') hK.le
  unfold ww wp wm; rw [add_div]
  rcases min_cases 1 (jp Q x x' / K) with h | h <;>
  rcases min_cases 1 (jm Q x x' / K) with h' | h' <;>
  rcases min_cases 1 (jp Q x x' / K + jm Q x x' / K) with h'' | h'' <;> linarith

/-- The facts about `α = α(x) ≥ K/ρ²`. -/
lemma local_al {ρ : ℝ} {x : V} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (ha : K / ρ ^ 2 ≤ al Q x) :
    0 < al Q x ∧ K ≤ ρ ^ 2 * al Q x ∧ K ≤ (1 - ρ) * al Q x ∧ LargeN.ha Q K x = al Q x := by
  have a1 : K ≤ ρ ^ 2 * al Q x := by rwa [div_le_iff₀' (by positivity)] at ha
  have a0 : 0 < al Q x := lt_of_lt_of_le (by positivity) ha
  have t1 : ρ ^ 2 ≤ 1 / 4000000 := by nlinarith
  have a2 : K ≤ (1 - ρ) * al Q x := a1.trans (mul_le_mul_of_nonneg_right (by linarith) a0.le)
  exact ⟨a0, a1, a2, max_eq_left (a2.trans (by nlinarith))⟩

/-- Large `w⁺` and small `e⁺` give a large `j⁺`. -/
lemma local_mem {ρ : ℝ} {x v : V} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (ha : K / ρ ^ 2 ≤ al Q x) (hw : 1 / 8 ≤ wp Q K x v) (he : ep Q K x v ≤ ρ / 16) :
    (1 - ρ) * al Q x ≤ jp Q x v := by
  obtain ⟨a0, a1, -, a3⟩ := local_al h0 h1 hK ha
  have K0 : 0 < K := by linarith
  have t1 : ρ ^ 2 ≤ 1 / 4000000 := by nlinarith
  unfold ep at he
  rw [a3] at he
  by_cases hj : jp Q x v < K
  · have w : wp Q K x v = jp Q x v / K := min_eq_right ((div_le_one K0).2 hj.le)
    have : jp Q x v / al Q x ≤ ρ ^ 2 * (jp Q x v / K) := by
      rw [div_le_iff₀ a0]
      have := mul_le_mul_of_nonneg_left a1 (div_nonneg (jp_nonneg (Q := Q) x v) K0.le)
      rw [div_mul_cancel₀ _ K0.ne'] at this
      linarith
    rw [w] at he hw
    nlinarith
  · have w : wp Q K x v = 1 := min_eq_left ((one_le_div K0).2 (not_lt.1 hj))
    rw [w] at he
    have : 1 - ρ ≤ jp Q x v / al Q x := by linarith
    rwa [le_div_iff₀ a0] at this

/-- The exceptions in (V2) and (V3). -/
def Bad (G Q : V → V → Prop) (K ρ : ℝ) (x : V) : Finset V :=
  ({v | G x v ∧ 1 / 8 < |wp Q K x v - wm Q K x v|} : Finset V) ∪
    ({v | G x v ∧ ρ / 16 < ep Q K x v + em Q K x v} : Finset V)

lemma card_Bad {ρ μ : ℝ} {z : V → V → ℝ} {x : V} (h0 : 0 < ρ) (hK : 3 ≤ K)
    (h : GoodV G Q K (ρ ^ 2) z μ x) :
    (#(Bad G Q K ρ x) : ℝ) ≤ 8 * ρ ^ 2 * Fintype.card V + 16 * ρ * Fintype.card V := by
  have K0 : 0 < K := by linarith
  have a := local_markov (G x) (fun v => |wp Q K x v - wm Q K x v|) (c := 1 / 8) (by norm_num)
    (fun _ => abs_nonneg _) h.v2
  have b := local_markov (G x) (fun v => ep Q K x v + em Q K x v) (c := ρ / 16) (by positivity)
    (fun _ => add_nonneg (ep_nonneg K0 _ _) (em_nonneg K0 _ _)) h.v3
  have c : (#(Bad G Q K ρ x) : ℝ) ≤ _ := Nat.cast_le.2 (card_union_le _ _)
  rw [Nat.cast_add] at c
  have e : ρ ^ 2 * (Fintype.card V : ℝ) / (ρ / 16) = 16 * ρ * Fintype.card V := by field_simp
  rw [e] at b
  linarith

lemma not_Bad {ρ : ℝ} {x v : V} (hK : 0 < K) (hG : G x v) (h : v ∉ Bad G Q K ρ x) :
    |wp Q K x v - wm Q K x v| ≤ 1 / 8 ∧ ep Q K x v ≤ ρ / 16 ∧ em Q K x v ≤ ρ / 16 := by
  simp only [Bad, mem_union, mem_filter, mem_univ, true_and, not_or, not_and, not_lt] at h
  have := h.2 hG
  exact ⟨h.1 hG, by linarith [em_nonneg (Q := Q) hK x v], by linarith [ep_nonneg (Q := Q) hK x v]⟩

/-- Step (b) for `W⁺`. -/
lemma local_b {ρ μ : ℝ} {z : V → V → ℝ} {x : V} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (h : GoodV G Q K (ρ ^ 2) z μ x) (ha : K / ρ ^ 2 ≤ al Q x) :
    (#{v | G x v ∧ z x v < -2 * μ ∧ v ∉ Wp G Q ρ x} : ℝ) ≤ 17 * ρ * Fintype.card V := by
  have K0 : 0 < K := by linarith
  have sub : ({v | G x v ∧ z x v < -2 * μ ∧ v ∉ Wp G Q ρ x} : Finset V) ⊆
      ({v | G x v ∧ z x v < -2 * μ ∧ ww Q K x v < 1 / 2} : Finset V) ∪ Bad G Q K ρ x := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨g, hz, hn⟩ := hv
    by_contra hc
    rw [mem_union, not_or] at hc
    obtain ⟨c1, c2⟩ := hc
    simp only [mem_filter, mem_univ, true_and, not_and, not_lt] at c1
    obtain ⟨b1, b2, -⟩ := not_Bad K0 g c2
    have := ww_le_add (Q := Q) K0 x v
    refine hn (mem_filter.2 ⟨mem_univ _, g, local_mem h0 h1 hK ha ?_ b2⟩)
    linarith [c1 g hz, (abs_le.1 b1).1]
  have c : (#{v | G x v ∧ z x v < -2 * μ ∧ v ∉ Wp G Q ρ x} : ℝ) ≤ _ :=
    Nat.cast_le.2 ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at c
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have : ρ ^ 2 * (Fintype.card V : ℝ) ≤ ρ / 2000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right (by nlinarith) n0
  nlinarith [h.v1, card_Bad h0 hK h, mul_nonneg h0.le n0]

/-- `W⁺ \ W⁻` is small. -/
lemma local_diff {ρ μ : ℝ} {z : V → V → ℝ} {x : V} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000)
    (hK : 3 ≤ K) (h : GoodV G Q K (ρ ^ 2) z μ x) (ha : K / ρ ^ 2 ≤ al Q x)
    (hb : K / ρ ^ 2 ≤ be Q x) :
    (#(Wp G Q ρ x \ Wm G Q ρ x) : ℝ) ≤ 17 * ρ * Fintype.card V := by
  have K0 : 0 < K := by linarith
  have sub : Wp G Q ρ x \ Wm G Q ρ x ⊆ Bad G Q K ρ x := by
    intro v hv
    obtain ⟨hp, hm⟩ := mem_sdiff.1 hv
    obtain ⟨g, hj⟩ := (mem_filter.1 hp).2
    by_contra hc
    obtain ⟨b1, -, b2⟩ := not_Bad K0 g hc
    have w : wp Q K x v = 1 :=
      min_eq_left ((one_le_div K0).2 ((local_al h0 h1 hK ha).2.2.1.trans hj))
    refine hm (mem_filter.2 ⟨mem_univ _, g,
      local_mem (Q := fun x y => Q y x) h0 h1 hK hb ?_ b2⟩)
    change 1 / 8 ≤ wm Q K x v
    rw [w] at b1
    linarith [(abs_le.1 b1).2]
  have c : (#(Wp G Q ρ x \ Wm G Q ρ x) : ℝ) ≤ _ := Nat.cast_le.2 (card_le_card sub)
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have : ρ ^ 2 * (Fintype.card V : ℝ) ≤ ρ / 2000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right (by nlinarith) n0
  nlinarith [card_Bad h0 hK h, mul_nonneg h0.le n0]

/-! ### Step (c) -/

/-- Double counting of the paths `x → y ← x'` at one vertex `x`. -/
lemma sum_jp_row (x : V) : ∑ x' with x' ≠ x, jp Q x x' = ∑ y with Q x y, (be Q y - 1) := by
  have e : ∑ x', jp Q x x' = ∑ y with Q x y, be Q y := by
    have e1 : ∀ x', jp Q x x' = ∑ y with Q x y, if Q x' y then 1 else 0 := fun x' => by
      rw [← sum_filter, filter_filter]; simp [jp]
    have e2 : ∀ y, be Q y = ∑ x', if Q x' y then 1 else 0 := fun y => by simp [be]
    rw [sum_congr rfl fun x' _ => e1 x', sum_congr rfl fun y _ => e2 y, sum_comm]
  have s : jp Q x x = al Q x := by simp [jp, al]
  have f : ∑ x' with x' ≠ x, jp Q x x' + jp Q x x = ∑ x', jp Q x x' := by
    rw [filter_ne', sum_erase_add _ _ (mem_univ x)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← e, ← f, s]
  change _ = _ - al Q x
  ring

/-- One out-neighbour `y` in the second count of `S`. -/
lemma local_term {ρ : ℝ} {x y : V} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (ha : K / ρ ^ 2 ≤ al Q x) (hq : Q x y) :
    |(be Q y - 1) / al Q x - 1| ≤ 5 * ρ + 3 * max 0 (tt Q K x y / 2 - 1) / ρ := by
  obtain ⟨a0, a1, -, a3⟩ := local_al h0 h1 hK ha
  have B0 : 0 < hb Q K y := hb_pos (by linarith) y
  have hb1 := one_le_be hq
  have d1 : be Q y - 1 ≤ hb Q K y := by linarith [be_le_hb (Q := Q) (K := K) y]
  have d2 : hb Q K y - K ≤ be Q y - 1 := by
    rcases max_cases (be Q y) K with h | h <;> unfold hb <;> linarith
  have r1 : (be Q y - 1) / al Q x ≤ hb Q K y / al Q x := div_le_div_of_nonneg_right d1 a0.le
  have r2 : hb Q K y / al Q x - ρ ^ 2 ≤ (be Q y - 1) / al Q x := by
    rw [le_div_iff₀ a0, sub_mul, div_mul_cancel₀ _ a0.ne']; linarith
  have r3 : (1 - ρ ^ 2) / (hb Q K y / al Q x) ≤ (al Q x - 1) / hb Q K y := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) B0.le
  have key := local_dev (div_pos B0 a0) h0 h1 (le_max_left 0 (tt Q K x y / 2 - 1)) (by
    refine le_trans ?_ (le_max_right _ _)
    unfold tt; rw [a3]; linarith)
  have t : ρ ^ 2 ≤ ρ := by nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

/-- The second count of `S`. -/
lemma local_S {ρ μ : ℝ} {z : V → V → ℝ} {x : V} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (h : GoodV G Q K (ρ ^ 2) z μ x) (ha : K / ρ ^ 2 ≤ al Q x) :
    |∑ x' with x' ≠ x, jp Q x x' / al Q x - al Q x| ≤ 8 * ρ * Fintype.card V := by
  have e : ∑ x' with x' ≠ x, jp Q x x' / al Q x - al Q x =
      ∑ y with Q x y, ((be Q y - 1) / al Q x - 1) := by
    rw [← sum_div, sum_jp_row, sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; rfl
  have v4 : ∑ y with Q x y, max 0 (tt Q K x y / 2 - 1) ≤ ρ ^ 2 * Fintype.card V :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _)).trans h.v4
  have an : al Q x ≤ Fintype.card V := Nat.cast_le.2 (card_le_univ _)
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y hy =>
    local_term h0 h1 hK ha (mem_filter.1 hy).2).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum]
  change al Q x * (5 * ρ) + _ ≤ _
  have : 3 * ∑ y with Q x y, max 0 (tt Q K x y / 2 - 1) ≤ 3 * ρ * Fintype.card V * ρ := by
    nlinarith
  have := (div_le_iff₀ h0).2 this
  nlinarith

/-- `G`-pairs outside `W⁺` are paid for by `e⁺`. -/
lemma local_out {ρ : ℝ} {x v : V} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (ha : K / ρ ^ 2 ≤ al Q x) (hj : jp Q x v < (1 - ρ) * al Q x) :
    jp Q x v / al Q x ≤ ep Q K x v / ρ := by
  obtain ⟨a0, a1, -, a3⟩ := local_al h0 h1 hK ha
  have K0 : 0 < K := by linarith
  have j0 := jp_nonneg (Q := Q) x v
  have q0 : 0 ≤ jp Q x v / al Q x := div_nonneg j0 a0.le
  have q1 : jp Q x v / al Q x < 1 - ρ := (div_lt_iff₀ a0).2 hj
  rw [le_div_iff₀ h0]
  unfold ep
  rw [a3]
  by_cases hjK : jp Q x v < K
  · have w : wp Q K x v = jp Q x v / K := min_eq_right ((div_le_one K0).2 hjK.le)
    have : 2 * (jp Q x v / al Q x) ≤ jp Q x v / K := by
      rw [← mul_div_assoc, div_le_div_iff₀ a0 K0]
      have : 2 * K ≤ al Q x := by nlinarith
      nlinarith
    rw [w]; nlinarith
  · have w : wp Q K x v = 1 := min_eq_left ((one_le_div K0).2 (not_lt.1 hjK))
    rw [w]; nlinarith

/-- The first count of `S`. -/
lemma local_W {ρ μ : ℝ} {z : V → V → ℝ} {x : V} (hG : ∀ x, ¬ G x x) (h0 : 0 < ρ)
    (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (hH : (#{u | u ≠ x ∧ ¬ G x u} : ℝ) ≤ ρ ^ 2 * Fintype.card V / 100)
    (h : GoodV G Q K (ρ ^ 2) z μ x) (ha : K / ρ ^ 2 ≤ al Q x) :
    |(#(Wp G Q ρ x) : ℝ) - ∑ x' with x' ≠ x, jp Q x x' / al Q x| ≤ 2 * ρ * Fintype.card V := by
  obtain ⟨a0, -, -, -⟩ := local_al h0 h1 hK ha
  have K0 : 0 < K := by linarith
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have q0 : ∀ v, 0 ≤ jp Q x v / al Q x := fun v => div_nonneg (jp_nonneg x v) a0.le
  have q1 : ∀ v, jp Q x v / al Q x ≤ 1 := fun v => (div_le_one a0).2 (jp_le_al x v)
  -- the lower bound
  have lo : (1 - ρ) * #(Wp G Q ρ x) ≤ ∑ x' with x' ≠ x, jp Q x x' / al Q x := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun v => jp Q x v / al Q x) _ fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => q0 v)
    · exact (le_div_iff₀ a0).2 (mem_filter.1 hv).2.2
    · intro v hv
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rintro rfl
      exact hG _ (mem_filter.1 hv).2.1
  -- the upper bound, term by term
  have up : ∑ x' with x' ≠ x, jp Q x x' / al Q x ≤ ∑ v, ((if v ∈ Wp G Q ρ x then 1 else 0) +
      (if G x v then (ep Q K x v + em Q K x v) / ρ else 0) +
      if v ≠ x ∧ ¬ G x v then 1 else 0) := by
    rw [sum_filter]
    refine sum_le_sum fun v _ => ?_
    have E : 0 ≤ (ep Q K x v + em Q K x v) / ρ :=
      div_nonneg (add_nonneg (ep_nonneg K0 _ _) (em_nonneg K0 _ _)) h0.le
    by_cases hv : v = x
    · subst hv
      simp only [ne_eq, not_true_eq_false, if_false, false_and, hG, add_zero]
      split_ifs <;> norm_num
    by_cases g : G x v
    · by_cases w : v ∈ Wp G Q ρ x
      · simp only [ne_eq, hv, not_false_eq_true, if_true, g, w, not_true_eq_false, and_false,
          if_false]
        linarith [q1 v]
      · have hj : jp Q x v < (1 - ρ) * al Q x := by
          by_contra hc; exact w (mem_filter.2 ⟨mem_univ _, g, not_lt.1 hc⟩)
        have o := local_out h0 h1 hK ha hj
        have : ep Q K x v / ρ ≤ (ep Q K x v + em Q K x v) / ρ :=
          div_le_div_of_nonneg_right (by linarith [em_nonneg (Q := Q) K0 x v]) h0.le
        simp only [ne_eq, hv, not_false_eq_true, if_true, g, w, not_true_eq_false, and_false,
          if_false]
        linarith
    · have w : v ∉ Wp G Q ρ x := fun w => g (mem_filter.1 w).2.1
      simp only [ne_eq, hv, not_false_eq_true, if_true, g, w, and_self, if_false]
      linarith [q1 v]
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, filter_mem_eq_inter,
    univ_inter] at up
  have v3 : ∑ v with G x v, (ep Q K x v + em Q K x v) / ρ ≤ ρ * Fintype.card V := by
    rw [← sum_div, div_le_iff₀ h0]; linarith [h.v3]
  have wn : (#(Wp G Q ρ x) : ℝ) ≤ Fintype.card V := Nat.cast_le.2 (card_le_univ _)
  have t : ρ ^ 2 * (Fintype.card V : ℝ) ≤ ρ * Fintype.card V :=
    mul_le_mul_of_nonneg_right (by nlinarith) n0
  have := mul_le_mul_of_nonneg_left wn h0.le
  have := mul_nonneg h0.le n0
  rw [abs_le]
  constructor <;> linarith

/-- Step (c) for `W⁺`. -/
lemma local_c {ρ μ : ℝ} {z : V → V → ℝ} {x : V} (hG : ∀ x, ¬ G x x) (h0 : 0 < ρ)
    (h1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    (hH : (#{u | u ≠ x ∧ ¬ G x u} : ℝ) ≤ ρ ^ 2 * Fintype.card V / 100)
    (h : GoodV G Q K (ρ ^ 2) z μ x) (ha : K / ρ ^ 2 ≤ al Q x) :
    |(#(Wp G Q ρ x) : ℝ) - al Q x| ≤ 11 * ρ * Fintype.card V := by
  have := mul_nonneg h0.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  refine (abs_sub_le _ (∑ x' with x' ≠ x, jp Q x x' / al Q x) _).trans ?_
  linarith [local_W hG h0 h1 hK hH h ha, local_S h0 h1 hK h ha]

/-- 3.5, steps (b) and (c). The claims for `W⁻` follow by reversing all arcs. -/
theorem localStructure : LocalStmt := by
  intro V _ adj G Q K ρ z μ x _ _ hG _ h0 h1 hK _ hH h
  exact ⟨fun ha => ⟨local_b h0 h1 hK h ha, local_c hG h0 h1 hK hH h ha⟩,
    fun hb => ⟨local_b (Q := fun x y => Q y x) h0 h1 hK h.flip hb,
      local_c (Q := fun x y => Q y x) hG h0 h1 hK hH h.flip hb⟩,
    fun ha hb => ⟨local_diff h0 h1 hK h ha hb,
      local_diff (Q := fun x y => Q y x) h0 h1 hK h.flip hb ha⟩⟩


end LargeN
