module

public import LargeN.FracDefs

@[expose] public section

/-! # One level: "Counting" and "Loss" in Lemma 3.3, and Lemma 3.5 -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} [Fintype V] {Q G : V → V → Prop} {K : ℝ}

/-! ### Basic bounds -/

lemma jp_nonneg (x x' : V) : 0 ≤ jp Q x x' := Nat.cast_nonneg _
lemma jm_nonneg (x x' : V) : 0 ≤ jm Q x x' := Nat.cast_nonneg _
lemma al_nonneg (x : V) : 0 ≤ al Q x := Nat.cast_nonneg _
lemma be_nonneg (x : V) : 0 ≤ be Q x := Nat.cast_nonneg _
lemma al_le_ha (x : V) : al Q x ≤ ha Q K x := le_max_left _ _
lemma be_le_hb (x : V) : be Q x ≤ hb Q K x := le_max_left _ _
lemma K_le_ha (x : V) : K ≤ ha Q K x := le_max_right _ _
lemma K_le_hb (x : V) : K ≤ hb Q K x := le_max_right _ _
lemma ha_pos (hK : 0 < K) (x : V) : 0 < ha Q K x := hK.trans_le (K_le_ha x)
lemma hb_pos (hK : 0 < K) (x : V) : 0 < hb Q K x := hK.trans_le (K_le_hb x)

lemma jp_le_al (x x' : V) : jp Q x x' ≤ al Q x :=
  Nat.cast_le.2 (card_le_card fun y hy => by simp only [mem_filter] at hy ⊢; tauto)
lemma jm_le_be (x x' : V) : jm Q x x' ≤ be Q x :=
  Nat.cast_le.2 (card_le_card fun y hy => by simp only [mem_filter] at hy ⊢; tauto)

lemma one_le_al {x y : V} (h : Q x y) : 1 ≤ al Q x := by
  unfold al; exact_mod_cast card_pos.2 ⟨y, by simpa using h⟩
lemma one_le_be {x y : V} (h : Q x y) : 1 ≤ be Q y := by
  unfold be; exact_mod_cast card_pos.2 ⟨x, by simpa using h⟩

lemma wp_nonneg (hK : 0 < K) (x x' : V) : 0 ≤ wp Q K x x' :=
  le_min zero_le_one (div_nonneg (jp_nonneg x x') hK.le)
lemma wm_nonneg (hK : 0 < K) (x x' : V) : 0 ≤ wm Q K x x' :=
  le_min zero_le_one (div_nonneg (jm_nonneg x x') hK.le)
lemma ww_nonneg (hK : 0 < K) (x x' : V) : 0 ≤ ww Q K x x' :=
  le_min zero_le_one (div_nonneg (add_nonneg (jp_nonneg x x') (jm_nonneg x x')) hK.le)
lemma wp_le_one (x x' : V) : wp Q K x x' ≤ 1 := min_le_left _ _
lemma wm_le_one (x x' : V) : wm Q K x x' ≤ 1 := min_le_left _ _
lemma ww_le_one (x x' : V) : ww Q K x x' ≤ 1 := min_le_left _ _
lemma ww_le_div (x x' : V) : ww Q K x x' ≤ (jp Q x x' + jm Q x x') / K := min_le_right _ _
lemma wp_le_ww (hK : 0 < K) (x x' : V) : wp Q K x x' ≤ ww Q K x x' :=
  min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith [jm_nonneg (Q := Q) x x']) hK.le)
lemma wm_le_ww (hK : 0 < K) (x x' : V) : wm Q K x x' ≤ ww Q K x x' :=
  min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith [jp_nonneg (Q := Q) x x']) hK.le)

lemma ep_nonneg (hK : 0 < K) (x x' : V) : 0 ≤ ep Q K x x' :=
  sub_nonneg.2 (le_min ((div_le_one (ha_pos hK x)).2 ((jp_le_al x x').trans (al_le_ha x)))
    (div_le_div_of_nonneg_left (jp_nonneg x x') hK (K_le_ha x)))
lemma em_nonneg (hK : 0 < K) (x x' : V) : 0 ≤ em Q K x x' :=
  sub_nonneg.2 (le_min ((div_le_one (hb_pos hK x)).2 ((jm_le_be x x').trans (be_le_hb x)))
    (div_le_div_of_nonneg_left (jm_nonneg x x') hK (K_le_hb x)))

lemma s2_nonneg : 0 ≤ s2 Q G K := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) two_pos.le
lemma s3_nonneg (hK : 0 < K) : 0 ≤ s3 Q G K :=
  div_nonneg (sum_nonneg fun _ _ => add_nonneg (ep_nonneg hK _ _) (em_nonneg hK _ _)) two_pos.le
lemma s4_nonneg : 0 ≤ s4 Q K := sum_nonneg fun _ _ => le_max_left _ _
lemma sH_nonneg (hK : 0 < K) : 0 ≤ sH Q G K :=
  div_nonneg (sum_nonneg fun _ _ => add_nonneg (div_nonneg (jp_nonneg _ _) (ha_pos hK _).le)
    (div_nonneg (jm_nonneg _ _) (hb_pos hK _).le)) two_pos.le

lemma tt_nonneg (hK : 0 < K) {x y : V} (h : Q x y) : 0 ≤ tt Q K x y :=
  add_nonneg (div_nonneg (sub_nonneg.2 (one_le_be h)) (ha_pos hK _).le)
    (div_nonneg (sub_nonneg.2 (one_le_al h)) (hb_pos hK _).le)

/-! ### Double counting -/

/-- A filtered sum over pairs as an iterated sum. -/
lemma sum_pairs (R : V → V → Prop) (f : V → V → ℝ) :
    ∑ p : V × V with R p.1 p.2, f p.1 p.2 = ∑ x, ∑ y, if R x y then f x y else 0 := by
  rw [sum_filter, Fintype.sum_prod_type]

lemma sum_Qp (f : V → V → ℝ) :
    ∑ p ∈ Qp Q, f p.1 p.2 = ∑ x, ∑ y, if Q x y then f x y else 0 := sum_pairs Q f

/-- Reversing all arcs. -/
lemma sum_Qp_flip (f : V → V → ℝ) :
    ∑ p ∈ Qp (fun x y => Q y x), f p.1 p.2 = ∑ p ∈ Qp Q, f p.2 p.1 := by
  rw [sum_Qp, sum_Qp (Q := Q) (fun x y => f y x), sum_comm]

lemma card_Qp : (#(Qp Q) : ℝ) = ∑ p ∈ Qp Q, 1 := by simp

/-- Common out-neighbours over the pairs in `R`, counted from the middle vertex. -/
lemma sum_jp (R : V → V → Prop) :
    ∑ p : V × V with R p.1 p.2, jp Q p.1 p.2 / ha Q K p.1 =
      ∑ p ∈ Qp Q, (#{x' | Q x' p.2 ∧ R p.1 x'} : ℝ) / ha Q K p.1 := by
  rw [sum_pairs R (fun x x' => jp Q x x' / ha Q K x),
    sum_Qp (fun x y => (#{x' | Q x' y ∧ R x x'} : ℝ) / ha Q K x)]
  refine sum_congr rfl fun x _ => ?_
  have e1 : ∀ x', (if R x x' then jp Q x x' / ha Q K x else 0) =
      ∑ y, if Q x y ∧ Q x' y ∧ R x x' then 1 / ha Q K x else 0 := by
    intro x'
    by_cases h : R x x' <;> simp [h, jp, ← sum_filter, div_eq_mul_inv]
  have e2 : ∀ y, (if Q x y then (#{x' | Q x' y ∧ R x x'} : ℝ) / ha Q K x else 0) =
      ∑ x', if Q x y ∧ Q x' y ∧ R x x' then 1 / ha Q K x else 0 := by
    intro y
    by_cases h : Q x y <;> simp [h, ← sum_filter, div_eq_mul_inv]
  rw [sum_congr rfl fun x' _ => e1 x', sum_congr rfl fun y _ => e2 y, sum_comm]

lemma sum_jp_ne : ∑ p : V × V with p.1 ≠ p.2, jp Q p.1 p.2 / ha Q K p.1 =
    ∑ p ∈ Qp Q, (be Q p.2 - 1) / ha Q K p.1 := by
  refine (Eq.trans (by congr!) (sum_jp (fun x x' => x ≠ x'))).trans ?_
  refine sum_congr rfl fun p hp => ?_
  have hq : Q p.1 p.2 := (mem_filter.1 hp).2
  have h1 : 1 ≤ #{x' | Q x' p.2} := card_pos.2 ⟨p.1, by simpa using hq⟩
  rw [be, ← Nat.cast_one, ← Nat.cast_sub h1, ← card_erase_of_mem (a := p.1) (by simpa using hq)]
  congr 3
  ext a; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto

lemma sum_jm_ne : ∑ p : V × V with p.1 ≠ p.2, jm Q p.1 p.2 / hb Q K p.1 =
    ∑ p ∈ Qp Q, (al Q p.1 - 1) / hb Q K p.2 :=
  (sum_jp_ne (Q := fun x y => Q y x)).trans
    (sum_Qp_flip (fun x y => (al Q y - 1) / hb Q K x))

/-- The double counting identity. -/
lemma sum_ne_eq_sum_tt :
    ∑ p : V × V with p.1 ≠ p.2, (jp Q p.1 p.2 / ha Q K p.1 + jm Q p.1 p.2 / hb Q K p.1) =
      ∑ p ∈ Qp Q, tt Q K p.1 p.2 := by
  rw [sum_add_distrib, sum_jp_ne, sum_jm_ne, ← sum_add_distrib]; rfl

/-- The pairs `x ≠ x'` split into `G`-pairs and `H`-pairs. -/
lemma sum_Gp_add_Hp (hG : ∀ x, ¬ G x x) (f : V × V → ℝ) :
    ∑ p ∈ Gp G, f p + ∑ p ∈ Hp G, f p = ∑ p : V × V with p.1 ≠ p.2, f p := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext ⟨x, y⟩
    simp only [Gp, Hp, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h)
      · rintro rfl; exact hG _ h
      · exact h.1
    · tauto
  · rw [disjoint_left]; intro p a b
    exact (mem_filter.1 b).2.2 (mem_filter.1 a).2

/-! ### Loss -/

/-- The loss of an arc whose tail has large out-degree. -/
lemma loss_arc (hK : 3 ≤ K) {x y : V} (h : Q x y) (ha4 : 4 * K < al Q x) :
    max 0 (1 - tt Q K x y / 2) ≤ 5 / (2 * al Q x) := by
  have hb1 := one_le_be h
  have hx : ha Q K x = al Q x := max_eq_left (by linarith)
  unfold tt
  rw [hx]
  set a := al Q x
  set b := be Q y with hb'
  have a0 : 0 < a := by linarith
  have h0 : 0 ≤ (b - 1) / a := div_nonneg (by linarith) a0.le
  have h5 : 0 ≤ 5 / (2 * a) := by positivity
  refine max_le h5 ?_
  by_cases hba : b < a / 4
  · have B0 : 0 < hb Q K y := hb_pos (by linarith) y
    have hB : hb Q K y ≤ a / 4 := max_le hba.le (by linarith)
    have : 2 ≤ (a - 1) / hb Q K y := by rw [le_div_iff₀ B0]; linarith
    linarith
  · have hB : hb Q K y = b := max_eq_left (by linarith)
    have b0 : 0 < b := by linarith
    rw [hB]
    have e : 5 / (2 * a) - (1 - ((b - 1) / a + (a - 1) / b) / 2) =
        ((a - b) ^ 2 + (4 * b - a)) / (2 * a * b) := by field_simp; ring
    have : 0 ≤ ((a - b) ^ 2 + (4 * b - a)) / (2 * a * b) :=
      div_nonneg (by nlinarith [sq_nonneg (a - b)]) (by positivity)
    linarith

/-- The arcs leaving one vertex lose at most `4K`. -/
lemma loss_row (hK : 3 ≤ K) (x : V) :
    ∑ y with Q x y, max 0 (1 - tt Q K x y / 2) ≤ 4 * K := by
  by_cases h4 : 4 * K < al Q x
  · have a0 : 0 < al Q x := by linarith
    have := sum_le_card_nsmul ({y | Q x y} : Finset V) _ _
      fun y hy => loss_arc hK (mem_filter.1 hy).2 h4
    rw [nsmul_eq_mul] at this
    refine this.trans ?_
    change al Q x * _ ≤ _
    have e : al Q x * (5 / (2 * al Q x)) = 5 / 2 := by field_simp
    rw [e]; linarith
  · have := sum_le_card_nsmul ({y | Q x y} : Finset V) (fun y => max 0 (1 - tt Q K x y / 2)) 1
      fun y hy => max_le zero_le_one
        (by linarith [tt_nonneg (K := K) (by linarith) (mem_filter.1 hy).2])
    rw [nsmul_eq_mul, mul_one] at this
    exact this.trans (not_lt.1 h4)

lemma tt_flip (x y : V) : tt (fun x y => Q y x) K y x = tt Q K x y := add_comm _ _

lemma loss_col (hK : 3 ≤ K) (y : V) :
    ∑ x with Q x y, max 0 (1 - tt Q K x y / 2) ≤ 4 * K := by
  have := loss_row (Q := fun x y => Q y x) hK y
  simpa only [tt_flip] using this

lemma sum_ite_mem_univ_aux (A : Finset V) (f : V → ℝ) :
    ∑ x, (if x ∈ A then f x else 0) = ∑ x ∈ A, f x := by simp

/-- "Loss" in the proof of Lemma 3.3. -/
lemma loss (hK : 3 ≤ K) (A B : Finset V) (hAB : ∀ x y, Q x y → x ∈ A ∨ y ∈ B) :
    ∑ p ∈ Qp Q, max 0 (1 - tt Q K p.1 p.2 / 2) ≤ 4 * K * (#A + #B) := by
  set f : V → V → ℝ := fun x y => max 0 (1 - tt Q K x y / 2)
  have f0 : ∀ x y, 0 ≤ f x y := fun _ _ => le_max_left _ _
  have h1 : ∑ x ∈ A, ∑ y with Q x y, f x y ≤ #A * (4 * K) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x _ => loss_row hK x
  have h2 : ∑ y ∈ B, ∑ x with Q x y, f x y ≤ #B * (4 * K) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x _ => loss_col hK x
  have e1 : ∑ x ∈ A, ∑ y with Q x y, f x y =
      ∑ x, ∑ y, if x ∈ A ∧ Q x y then f x y else 0 := by
    rw [← sum_ite_mem_univ_aux A]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A <;> simp [h, sum_filter]
  have e2 : ∑ y ∈ B, ∑ x with Q x y, f x y =
      ∑ x, ∑ y, if y ∈ B ∧ Q x y then f x y else 0 := by
    rw [sum_comm, ← sum_ite_mem_univ_aux B]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ B <;> simp [h, sum_filter]
  have : ∑ p ∈ Qp Q, f p.1 p.2 ≤ ∑ x ∈ A, ∑ y with Q x y, f x y +
      ∑ y ∈ B, ∑ x with Q x y, f x y := by
    rw [e1, e2, sum_Qp f, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have := f0 x y
    by_cases h : Q x y
    · rcases hAB x y h with h' | h' <;> simp only [h, h', and_true, if_true] <;>
        split_ifs <;> linarith
    · simp [h]
  linarith

/-! ### Counting -/

/-- `½ ∑ t = |Q| + s₄ - loss`. -/
lemma half_sum_tt : (∑ p ∈ Qp Q, tt Q K p.1 p.2) / 2 =
    #(Qp Q) + s4 Q K - ∑ p ∈ Qp Q, max 0 (1 - tt Q K p.1 p.2 / 2) := by
  rw [card_Qp, s4, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases le_total (tt Q K p.1 p.2 / 2) 1 with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- The sum of `w⁺ + w⁻` over `G`-pairs. -/
lemma counting (hG : ∀ x, ¬ G x x) :
    (∑ p ∈ Gp G, (wp Q K p.1 p.2 + wm Q K p.1 p.2)) / 2 =
      s3 Q G K - sH Q G K + (∑ p ∈ Qp Q, tt Q K p.1 p.2) / 2 := by
  rw [← sum_ne_eq_sum_tt, ← sum_Gp_add_Hp hG, s3, sH]
  have : ∑ p ∈ Gp G, (wp Q K p.1 p.2 + wm Q K p.1 p.2) =
      ∑ p ∈ Gp G, (ep Q K p.1 p.2 + em Q K p.1 p.2) +
      ∑ p ∈ Gp G, (jp Q p.1 p.2 / ha Q K p.1 + jm Q p.1 p.2 / hb Q K p.1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold ep em; ring
  rw [this]; ring

/-- `2w ≥ w⁺ + w⁻ + |w⁺ - w⁻|`, summed. -/
lemma sum_ww_ge (hK : 0 < K) :
    (∑ p ∈ Gp G, (wp Q K p.1 p.2 + wm Q K p.1 p.2)) / 2 + s2 Q G K ≤
      ∑ p ∈ Gp G, ww Q K p.1 p.2 := by
  rw [s2, ← add_div, ← sum_add_distrib, sum_div]
  refine sum_le_sum fun p _ => ?_
  have h1 := wp_le_ww (Q := Q) hK p.1 p.2
  have h2 := wm_le_ww (Q := Q) hK p.1 p.2
  rcases abs_cases (wp Q K p.1 p.2 - wm Q K p.1 p.2) with h | h <;> linarith

theorem oneLevel : OneLevelStmt := by
  intro V _ adj G Q K A B _ _ hG _ hK hAB
  have h1 := loss hK A B hAB
  have h2 := half_sum_tt (Q := Q) (K := K)
  have h3 := counting (Q := Q) (K := K) hG
  have h4 := sum_ww_ge (Q := Q) (G := G) (K := K) (by linarith)
  constructor <;> linarith

/-! ### Lemma 3.5 -/

/-- Few in-neighbours of `y` have many `H`-neighbours among them. -/
lemma few_bad {ζ k₀ : ℝ} (hk : 0 < k₀) (hs : SparseH G ζ k₀) (y : V) :
    (#{x | Q x y ∧ ζ * be Q y < #{x' | Q x' y ∧ x ≠ x' ∧ ¬ G x x'}} : ℝ) ≤ k₀ := by
  set X : Finset V := {x | Q x y ∧ ζ * be Q y < #{x' | Q x' y ∧ x ≠ x' ∧ ¬ G x x'}} with hX
  by_contra hc
  rw [not_le] at hc
  have hsub : (#X : ℝ) ≤ be Q y :=
    Nat.cast_le.2 (card_le_card fun x hx => by simp only [hX, mem_filter] at hx ⊢; tauto)
  have h := hs X {x | Q x y} hc.le (hc.le.trans hsub)
  have e : (#{p ∈ X ×ˢ ({x | Q x y} : Finset V) | p.1 ≠ p.2 ∧ ¬ G p.1 p.2} : ℝ) =
      ∑ x ∈ X, (#{x' | Q x' y ∧ x ≠ x' ∧ ¬ G x x'} : ℝ) := by
    rw [card_filter, sum_product, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter, filter_filter]
  have hne : X.Nonempty := card_pos.1 (by exact_mod_cast hk.trans hc)
  have h2 : ∑ x ∈ X, ζ * be Q y < ∑ x ∈ X, (#{x' | Q x' y ∧ x ≠ x' ∧ ¬ G x x'} : ℝ) :=
    sum_lt_sum_of_nonempty hne fun x hx => (mem_filter.1 hx).2.2
  rw [sum_const, nsmul_eq_mul, ← e] at h2
  have : ζ * #X * be Q y = #X * (ζ * be Q y) := by ring
  exact absurd (h2.trans_le h) (by change ¬ _ < ζ * #X * be Q y; rw [this]; exact lt_irrefl _)

/-- The first half of `s_H`. -/
lemma sH_half {ζ k₀ : ℝ} (hK : 0 < K) (hζ : 0 ≤ ζ) (hk : 0 < k₀) (hkK : k₀ ≤ ζ * K)
    (hs : SparseH G ζ k₀) : ∑ p ∈ Hp G, jp Q p.1 p.2 / ha Q K p.1 ≤
      ζ * ∑ p ∈ Qp Q, be Q p.2 / ha Q K p.1 + ζ * #(Qp Q) := by
  have e := sum_jp (Q := Q) (K := K) (fun x x' => x ≠ x' ∧ ¬ G x x')
  refine (Eq.trans (by unfold Hp; congr!) e).trans_le ?_
  set N : V → V → ℝ := fun x y => #{x' | Q x' y ∧ x ≠ x' ∧ ¬ G x x'} with hN
  have h1 : ∀ p ∈ Qp Q, N p.1 p.2 / ha Q K p.1 ≤ ζ * (be Q p.2 / ha Q K p.1) +
      if ζ * be Q p.2 < N p.1 p.2 then be Q p.2 / K else 0 := by
    intro p _
    have a0 := ha_pos (Q := Q) hK p.1
    have b0 := be_nonneg (Q := Q) p.2
    have hz : 0 ≤ ζ * (be Q p.2 / ha Q K p.1) := by positivity
    split_ifs with h
    · have : N p.1 p.2 ≤ be Q p.2 :=
        Nat.cast_le.2 (card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; tauto)
      have := div_le_div₀ b0 this hK (K_le_ha (Q := Q) p.1)
      linarith
    · rw [add_zero, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (not_lt.1 h) a0.le
  have h2 : ∑ p ∈ Qp Q, (if ζ * be Q p.2 < N p.1 p.2 then be Q p.2 / K else 0) ≤
      ζ * #(Qp Q) := by
    rw [card_Qp, sum_Qp (fun x y => if ζ * be Q y < N x y then be Q y / K else 0),
      sum_Qp (fun _ _ => (1 : ℝ)), sum_comm, sum_comm (f := fun x y => if Q x y then (1 : ℝ) else 0),
      mul_sum]
    refine sum_le_sum fun y _ => ?_
    have e1 : ∑ x, (if Q x y then (if ζ * be Q y < N x y then be Q y / K else 0) else 0) =
        #{x | Q x y ∧ ζ * be Q y < N x y} * (be Q y / K) := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : Q x y <;> simp [h]
    have e2 : ∑ x, (if Q x y then (1 : ℝ) else 0) = be Q y := by simp [be]
    rw [e1, e2]
    have b0 := be_nonneg (Q := Q) y
    calc _ ≤ ζ * K * (be Q y / K) :=
          mul_le_mul_of_nonneg_right ((few_bad hk hs y).trans hkK) (by positivity)
      _ = _ := by field_simp
  refine (le_of_eq ?_).trans ((sum_le_sum h1).trans ?_)
  · simp only [hN]; congr!
  rw [sum_add_distrib, ← mul_sum]
  linarith

theorem sHbound : SHStmt := by
  intro V _ adj G Q K ζ k₀ _ _ hG _ hK hζ hk hkK hs
  have K0 : 0 < K := by linarith
  have h1 := sH_half (Q := Q) K0 hζ hk hkK hs
  have h2 : ∑ p ∈ Hp G, jm Q p.1 p.2 / hb Q K p.1 ≤
      ζ * ∑ p ∈ Qp Q, al Q p.1 / hb Q K p.2 + ζ * #(Qp Q) := by
    have h := sH_half (Q := fun x y => Q y x) K0 hζ hk hkK hs
    rw [card_Qp, sum_Qp_flip (fun _ _ => (1 : ℝ)), ← card_Qp] at h
    rw [← sum_Qp_flip (fun x y => al Q y / hb Q K x)]
    exact h
  have h3 : ∑ p ∈ Qp Q, be Q p.2 / ha Q K p.1 + ∑ p ∈ Qp Q, al Q p.1 / hb Q K p.2 ≤
      ∑ p ∈ Qp Q, tt Q K p.1 p.2 + 2 / 3 * #(Qp Q) := by
    rw [card_Qp, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have a1 : 1 / ha Q K p.1 ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (hK.trans (K_le_ha _))
    have a2 : 1 / hb Q K p.2 ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (hK.trans (K_le_hb _))
    unfold tt
    rw [sub_div, sub_div]; linarith
  have h4 : ∑ p ∈ Qp Q, tt Q K p.1 p.2 ≤ 2 * #(Qp Q) + 2 * s4 Q K := by
    have := half_sum_tt (Q := Q) (K := K)
    have h0 : 0 ≤ ∑ p ∈ Qp Q, max 0 (1 - tt Q K p.1 p.2 / 2) :=
      sum_nonneg fun _ _ => le_max_left _ _
    linarith
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left h4 _)) hζ
  have h6 : 0 ≤ ζ * #(Qp Q) := by positivity
  rw [sH, sum_add_distrib]
  linarith


end LargeN
