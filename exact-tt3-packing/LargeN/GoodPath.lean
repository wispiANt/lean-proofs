module

public import LargeN.OneLevel
public import LargeN.FracDefs2

@[expose] public section

/-! # 3.4: a path of good arcs through good vertices -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} [Fintype V] {Q G A : V → V → Prop} {K : ℝ}

lemma gp_al_le (x : V) : al Q x ≤ Fintype.card V := Nat.cast_le.2 (card_le_univ _)

/-! ### The covering count -/

/-- Common out-neighbours at the vertices with property `O`. -/
lemma gp_out (hK : 0 < K) (hG : ∀ x, ¬ G x x) (O : V → Prop) :
    ∑ p ∈ Gp G, (if O p.1 then jp Q p.1 p.2 / ha Q K p.1 else 0) ≤
      ∑ p ∈ Qp Q, if O p.1 then (be Q p.2 - 1) / ha Q K p.1 else 0 := by
  have e := sum_jp (Q := Q) (K := K) (fun x x' => G x x' ∧ O x)
  rw [← sum_filter, Gp, filter_filter]
  refine (Eq.trans (by congr!) e).trans_le (sum_le_sum fun p hp => ?_)
  have hq : Q p.1 p.2 := (mem_filter.1 hp).2
  have h0 := ha_pos (Q := Q) hK p.1
  split_ifs with h
  · refine div_le_div_of_nonneg_right ?_ h0.le
    have h1 : #{x' | Q x' p.2 ∧ G p.1 x' ∧ O p.1} + 1 ≤ #{x' | Q x' p.2} := by
      refine card_lt_card ⟨fun a ha => ?_, fun hs => ?_⟩
      · simp only [mem_filter] at ha ⊢; tauto
      · have := @hs p.1 (by simpa using hq)
        simp only [mem_filter] at this; exact hG _ this.2.2.1
    have h2 : ((#{x' | Q x' p.2 ∧ G p.1 x' ∧ O p.1} : ℕ) : ℝ) + 1 ≤ be Q p.2 := by
      unfold be; exact_mod_cast h1
    exact le_trans (le_of_eq (by congr!)) (le_sub_iff_add_le.2 h2)
  · simp [h]

/-- Common in-neighbours at the vertices with property `O`. -/
lemma gp_in (hK : 0 < K) (hG : ∀ x, ¬ G x x) (O : V → Prop) :
    ∑ p ∈ Gp G, (if O p.1 then jm Q p.1 p.2 / hb Q K p.1 else 0) ≤
      ∑ p ∈ Qp Q, if O p.2 then (al Q p.1 - 1) / hb Q K p.2 else 0 :=
  (gp_out (Q := fun x y => Q y x) hK hG O).trans_eq
    (sum_Qp_flip (fun x y => if O x then (al Q y - 1) / hb Q K x else 0))

lemma gp_sum_fst (S : Finset (V × V)) (U : Finset V) :
    ∑ p ∈ S, (if p.1 ∈ U then (1 : ℝ) else 0) ≤ #U * Fintype.card V := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun _ _ _ => by split_ifs <;> norm_num).trans ?_
  rw [Fintype.sum_prod_type_right]; simp [mul_comm]

lemma gp_sum_snd (S : Finset (V × V)) (U : Finset V) :
    ∑ p ∈ S, (if p.2 ∈ U then (1 : ℝ) else 0) ≤ #U * Fintype.card V := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun _ _ _ => by split_ifs <;> norm_num).trans ?_
  rw [Fintype.sum_prod_type]; simp [mul_comm]

/-- Lemma 3.7, the upper bound: `U` meets every path of two arcs in `A`. -/
lemma gp_cover (hK : 0 < K) (hG : ∀ x, ¬ G x x) (U : Finset V)
    (hU : ∀ x y x', A x y → A y x' → x ∈ U ∨ y ∈ U ∨ x' ∈ U) :
    ∑ p ∈ Gp G, min (wp Q K p.1 p.2) (wm Q K p.1 p.2) ≤
      5 * (#U * Fintype.card V) + 2 * s3 Q G K + 2 * s4 Q K +
        2 * #{p ∈ Qp Q | ¬ A p.1 p.2} := by
  obtain ⟨O, hO⟩ : ∃ O : V → Prop, ∀ x, O x ↔ ∀ y, A x y → y ∈ U := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : V → Prop, ∀ x, I x ↔ ∀ y, A y x → y ∈ U := ⟨_, fun _ => Iff.rfl⟩
  have h1 : ∑ p ∈ Gp G, min (wp Q K p.1 p.2) (wm Q K p.1 p.2) ≤
      ∑ p ∈ Gp G, (if p.1 ∈ U then (1 : ℝ) else 0) +
      ∑ p ∈ Gp G, (ep Q K p.1 p.2 + em Q K p.1 p.2) +
      ∑ p ∈ Gp G, (if O p.1 then jp Q p.1 p.2 / ha Q K p.1 else 0) +
      ∑ p ∈ Gp G, (if I p.1 then jm Q p.1 p.2 / hb Q K p.1 else 0) := by
    simp only [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have a1 := ep_nonneg (Q := Q) hK p.1 p.2
    have a2 := em_nonneg (Q := Q) hK p.1 p.2
    have a3 := div_nonneg (jp_nonneg (Q := Q) p.1 p.2) (ha_pos (Q := Q) hK p.1).le
    have a4 := div_nonneg (jm_nonneg (Q := Q) p.1 p.2) (hb_pos (Q := Q) hK p.1).le
    have a5 := wp_le_one (Q := Q) (K := K) p.1 p.2
    have b1 := min_le_left (wp Q K p.1 p.2) (wm Q K p.1 p.2)
    have b2 := min_le_right (wp Q K p.1 p.2) (wm Q K p.1 p.2)
    have e1 : ep Q K p.1 p.2 = wp Q K p.1 p.2 - jp Q p.1 p.2 / ha Q K p.1 := rfl
    have e2 : em Q K p.1 p.2 = wm Q K p.1 p.2 - jm Q p.1 p.2 / hb Q K p.1 := rfl
    by_cases hu : p.1 ∈ U
    · rw [if_pos hu]; split_ifs <;> linarith
    · by_cases ho : O p.1
      · rw [if_pos ho]; split_ifs <;> linarith
      · have hi : I p.1 := by
          simp only [hO, not_forall] at ho
          obtain ⟨y, hy, hy'⟩ := ho
          refine (hI _).2 fun w hw => ?_
          rcases hU _ _ _ hw hy with h | h | h
          · exact h
          · exact absurd h hu
          · exact absurd h hy'
        rw [if_pos hi, if_neg hu, if_neg ho]; linarith
  have h2 : ∑ p ∈ Qp Q, (if O p.1 then (be Q p.2 - 1) / ha Q K p.1 else 0) +
      ∑ p ∈ Qp Q, (if I p.2 then (al Q p.1 - 1) / hb Q K p.2 else 0) ≤
      2 * ∑ p ∈ Qp Q, (if p.1 ∈ U then (1 : ℝ) else 0) +
      2 * ∑ p ∈ Qp Q, (if p.2 ∈ U then (1 : ℝ) else 0) +
      2 * ∑ p ∈ Qp Q, (if ¬ A p.1 p.2 then (1 : ℝ) else 0) + 2 * s4 Q K := by
    simp only [s4, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hq : Q p.1 p.2 := (mem_filter.1 hp).2
    have a1 := div_nonneg (sub_nonneg.2 (one_le_be hq)) (ha_pos (Q := Q) hK p.1).le
    have a2 := div_nonneg (sub_nonneg.2 (one_le_al hq)) (hb_pos (Q := Q) hK p.2).le
    have e : tt Q K p.1 p.2 = (be Q p.2 - 1) / ha Q K p.1 + (al Q p.1 - 1) / hb Q K p.2 := rfl
    have m1 := le_max_left 0 (tt Q K p.1 p.2 / 2 - 1)
    have m2 := le_max_right 0 (tt Q K p.1 p.2 / 2 - 1)
    by_cases hA : A p.1 p.2
    · by_cases u1 : p.1 ∈ U
      · rw [if_pos u1]; split_ifs <;> linarith
      · by_cases u2 : p.2 ∈ U
        · rw [if_pos u2]; split_ifs <;> linarith
        · rw [if_neg (fun h : O p.1 => u2 ((hO _).1 h _ hA)), if_neg (fun h : I p.2 => u1 ((hI _).1 h _ hA))]
          split_ifs <;> linarith
    · rw [if_pos hA]; split_ifs <;> linarith
  have h3 := gp_out (Q := Q) hK hG O
  have h4 := gp_in (Q := Q) hK hG I
  have h5 := gp_sum_fst (Gp G) U
  have h6 := gp_sum_fst (Qp Q) U
  have h7 := gp_sum_snd (Qp Q) U
  have h8 : ∑ p ∈ Qp Q, (if ¬ A p.1 p.2 then (1 : ℝ) else 0) = #{p ∈ Qp Q | ¬ A p.1 p.2} := by
    rw [← sum_filter]; simp
  have h9 : ∑ p ∈ Gp G, (ep Q K p.1 p.2 + em Q K p.1 p.2) = 2 * s3 Q G K := by
    unfold s3; ring
  linarith

/-- The lower bound for the same sum. -/
lemma gp_lower {adj : V → V → Prop} {ζ k₀ ν : ℝ} {a : V → ℝ} (hT : IsTour adj)
    (hs : ∀ x y, G x y → G y x) (hG : ∀ x, ¬ G x x)
    (hQ : ∀ x y, Q x y → adj x y ∧ G x y) (hK : 3 ≤ K) (hζ : 0 ≤ ζ) (hk : 0 < k₀)
    (hkK : k₀ ≤ ζ * K) (hH : SparseH G ζ k₀)
    (hA : ∀ x y, Q x y → ν / 2 < a x ∨ ν / 2 < a y) :
    #(Qp Q) - 4 * K * hh a ν - (3 * ζ * #(Qp Q) + ζ * s4 Q K) - s2 Q G K ≤
      ∑ p ∈ Gp G, min (wp Q K p.1 p.2) (wm Q K p.1 p.2) := by
  have K0 : 0 < K := by linarith
  have h1 := (oneLevel V adj G Q K {x | ν / 2 < a x} {x | ν / 2 < a x} hT hs hG hQ hK
    (by simpa using hA)).1
  have h2 := sHbound V adj G Q K ζ k₀ hT hs hG hQ hK hζ hk hkK hH
  have h3 := s3_nonneg (Q := Q) (G := G) K0
  have h4 := s4_nonneg (Q := Q) (K := K)
  have e : ∑ p ∈ Gp G, min (wp Q K p.1 p.2) (wm Q K p.1 p.2) =
      (∑ p ∈ Gp G, (wp Q K p.1 p.2 + wm Q K p.1 p.2)) / 2 - s2 Q G K := by
    rw [s2, ← sub_div, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (wp Q K p.1 p.2) (wm Q K p.1 p.2) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have e2 : (#{x | ν / 2 < a x} : ℝ) + #{x | ν / 2 < a x} = hh a ν := by unfold hh; ring
  rw [e2] at h1
  rw [e]; linarith

/-! ### Bad vertices -/

lemma gp_sum_Gp (f : V → V → ℝ) :
    ∑ p ∈ Gp G, f p.1 p.2 = ∑ x, ∑ x' with G x x', f x x' :=
  (sum_pairs G f).trans (sum_congr rfl fun _ _ => (sum_filter _ _).symm)

/-- (V1) to (V4) fail for few vertices. -/
lemma gp_badV (hK : 0 < K) {θ μ : ℝ} {z : V → V → ℝ} (hθ : 0 ≤ θ) (U : Finset V)
    (hU : ∀ x ∈ U, ¬ GoodV G Q K θ z μ x) :
    #U * (θ * Fintype.card V) ≤ 2 * s1 Q G K z μ + 2 * s2 Q G K + 2 * s3 Q G K + 2 * s4 Q K := by
  set f1 : V → ℝ := fun x => #{x' | G x x' ∧ z x x' < -2 * μ ∧ ww Q K x x' < 1 / 2}
  set f2 : V → ℝ := fun x => ∑ x' with G x x', |wp Q K x x' - wm Q K x x'|
  set f3 : V → ℝ := fun x => ∑ x' with G x x', (ep Q K x x' + em Q K x x')
  set f4 : V → ℝ := fun x =>
    ∑ y with Q x y, max 0 (tt Q K x y / 2 - 1) + ∑ y with Q y x, max 0 (tt Q K y x / 2 - 1)
  have p1 : ∀ x, 0 ≤ f1 x := fun x => Nat.cast_nonneg _
  have p2 : ∀ x, 0 ≤ f2 x := fun x => sum_nonneg fun _ _ => abs_nonneg _
  have p3 : ∀ x, 0 ≤ f3 x := fun x =>
    sum_nonneg fun _ _ => add_nonneg (ep_nonneg hK _ _) (em_nonneg hK _ _)
  have p4 : ∀ x, 0 ≤ f4 x := fun x =>
    add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (sum_nonneg fun _ _ => le_max_left _ _)
  have h : #U * (θ * Fintype.card V) ≤ ∑ x ∈ U, (f1 x + f2 x + f3 x + f4 x) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    by_contra hc
    rw [not_le] at hc
    have := p1 x; have := p2 x; have := p3 x; have := p4 x
    exact hU x hx ⟨show f1 x ≤ _ by linarith, show f2 x ≤ _ by linarith,
      show f3 x ≤ _ by linarith, show f4 x ≤ _ by linarith⟩
  have h' : ∑ x ∈ U, (f1 x + f2 x + f3 x + f4 x) ≤ ∑ x, (f1 x + f2 x + f3 x + f4 x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) fun x _ _ => by
      have := p1 x; have := p2 x; have := p3 x; have := p4 x; linarith
  simp only [sum_add_distrib] at h h'
  have e2 : ∑ x, f2 x = 2 * s2 Q G K := by
    rw [s2, gp_sum_Gp (fun x x' => |wp Q K x x' - wm Q K x x'|)]; ring
  have e3 : ∑ x, f3 x = 2 * s3 Q G K := by
    rw [s3, gp_sum_Gp (fun x x' => ep Q K x x' + em Q K x x')]; ring
  have e4 : ∑ x, f4 x = 2 * s4 Q K := by
    have a := sum_Qp (Q := Q) (fun x y => max 0 (tt Q K x y / 2 - 1))
    have b := a
    rw [sum_comm] at b
    simp only [f4, sum_add_distrib, sum_filter, s4]
    linarith
  have e1 : ∑ x, f1 x ≤ 2 * s1 Q G K z μ := by
    rw [s1, gp_sum_Gp (fun x x' => if z x x' < -2 * μ then 1 - ww Q K x x'
      else (jp Q x x' + jm Q x x') / K - ww Q K x x'), mul_sum]
    refine sum_le_sum fun x _ => ?_
    have : f1 x = ∑ x' with G x x', if z x x' < -2 * μ ∧ ww Q K x x' < 1 / 2 then 1 else 0 := by
      rw [← sum_filter, filter_filter]; simp [f1]
    rw [this, mul_sum]
    refine sum_le_sum fun x' _ => ?_
    have a1 := ww_le_one (Q := Q) (K := K) x x'
    have a2 := ww_le_div (Q := Q) (K := K) x x'
    by_cases c1 : z x x' < -2 * μ
    · by_cases c2 : ww Q K x x' < 1 / 2
      · rw [if_pos ⟨c1, c2⟩, if_pos c1]; linarith
      · rw [if_neg (fun h => c2 h.2), if_pos c1]; linarith
    · rw [if_neg (fun h => c1 h.1), if_neg c1]; linarith
  linarith

/-! ### Bad arcs -/

/-- (A1): the arcs in many members of `D`. -/
lemma gp_badA1 (D : Finset (Finset V)) (hD : ∀ T ∈ D, #T ≤ 3) (S : Finset (V × V)) (c : ℝ) :
    #{p ∈ S | c < #{v | ({p.1, p.2, v} : Finset V) ∈ D}} * c ≤ 27 * #D := by
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ (fun p => (#{v | ({p.1, p.2, v} : Finset V) ∈ D} : ℝ)) _
    fun p hp => (mem_filter.1 hp).2.le).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _).trans ?_
  have h : #{q : (V × V) × V | ({q.1.1, q.1.2, q.2} : Finset V) ∈ D} ≤ 27 * #D := by
    set f : (V × V) × V → Finset V := fun q => {q.1.1, q.1.2, q.2} with hf
    set X : Finset ((V × V) × V) := {q | f q ∈ D} with hX
    have hm : ∀ q ∈ X, f q ∈ D := fun q hq => (mem_filter.1 hq).2
    refine card_le_mul_card_image_of_maps_to hm 27 fun T hT => ?_
    have hs : ({q ∈ X | f q = T}) ⊆ (T ×ˢ T) ×ˢ T := by
      intro q hq
      have := (mem_filter.1 hq).2
      simp only [mem_product, ← this, hf]; simp
    refine (card_le_card hs).trans ?_
    rw [card_product, card_product]
    have := hD T hT
    calc #T * #T * #T ≤ 3 * 3 * 3 := by gcongr
      _ = 27 := by norm_num
  have e : ∑ p : V × V, #{v | ({p.1, p.2, v} : Finset V) ∈ D} =
      #{q : (V × V) × V | ({q.1.1, q.1.2, q.2} : Finset V) ∈ D} := by
    simp only [card_filter]; rw [Fintype.sum_prod_type (γ := ℕ) (α₁ := V × V)]
  rw [← Nat.cast_sum, e]; exact_mod_cast h

lemma gp_card_eq (R : V → V → Prop) [∀ x y, Decidable (R x y)] :
    (#{p ∈ Qp Q | R p.1 p.2} : ℝ) = ∑ p ∈ Qp Q, if R p.1 p.2 then 1 else 0 := by
  rw [← sum_filter]; simp

lemma gp_card_flip (R : V → V → Prop) [∀ x y, Decidable (R x y)] :
    (#{p ∈ Qp (fun x y => Q y x) | R p.1 p.2} : ℝ) = #{p ∈ Qp Q | R p.2 p.1} := by
  rw [gp_card_eq R, gp_card_eq (fun x y => R y x)]
  exact sum_Qp_flip (fun x y => if R x y then 1 else 0)

/-- Few arcs leave vertices of small out-degree in a small set. -/
lemma gp_few (R : V → Prop) {c : ℝ} (hc : 0 ≤ c) :
    (#{p ∈ Qp Q | R p.1 ∧ al Q p.1 < c} : ℝ) ≤ #{x | R x} * c := by
  rw [gp_card_eq (fun x _ => R x ∧ al Q x < c),
    sum_Qp (fun x _ => if R x ∧ al Q x < c then (1 : ℝ) else 0), ← nsmul_eq_mul, ← sum_const,
    sum_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases h : R x ∧ al Q x < c
  · rw [if_pos h.1]
    refine le_trans (le_of_eq ?_) h.2.le
    simp only [if_pos h]; rw [← sum_filter]; simp [al]
  · rw [sum_eq_zero fun y _ => by simp [h]]
    split_ifs <;> simp [hc]

/-- An arc from a large out-degree to a small in-degree has large `t`. -/
lemma gp_tt_big {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 100) (hK : 3 ≤ K) {x y : V} (h : Q x y)
    (h1 : 8 / θ * K ≤ al Q x) (h2 : be Q y < K / θ) : 1 ≤ max 0 (tt Q K x y / 2 - 1) := by
  have K0 : 0 < K := by linarith
  have a1 := div_nonneg (sub_nonneg.2 (one_le_be h)) (ha_pos (Q := Q) K0 x).le
  have hKθ : K ≤ K / θ := by rw [le_div_iff₀ hθ]; nlinarith
  have b1 : hb Q K y ≤ K / θ := max_le h2.le hKθ
  have b0 := hb_pos (Q := Q) K0 y
  have b2 : 4 ≤ (al Q x - 1) / hb Q K y := by
    rw [le_div_iff₀ b0]
    have : 8 / θ * K = 8 * (K / θ) := by ring
    linarith
  have e : tt Q K x y = (be Q y - 1) / ha Q K x + (al Q x - 1) / hb Q K y := rfl
  exact le_max_of_le_right (by linarith)

/-- (A2). -/
lemma gp_badA2 {P : V → V → Prop} {θ ν : ℝ} {a : V → ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 100)
    (hK : 3 ≤ K) (hPQ : ∀ x y, P x y → Q x y) (hA : ∀ x y, P x y → ν / 2 < a x ∨ ν / 2 < a y) :
    (#{p ∈ Qp P | ¬ (K / θ ≤ al Q p.1 ∧ K / θ ≤ be Q p.2)} : ℝ) ≤
      8 / θ * K * hh a ν + s4 P K := by
  have K0 : 0 < K := by linarith
  have c0 : 0 ≤ 8 / θ * K := by positivity
  have h1 := gp_few (Q := P) (fun x => ν / 2 < a x) c0
  have h2 := gp_few (Q := fun x y => P y x) (fun x => ν / 2 < a x) c0
  rw [gp_card_flip (Q := P) (fun x _ => ν / 2 < a x ∧ al (fun x y => P y x) x < 8 / θ * K)] at h2
  have h3 : (#{p ∈ Qp P | 1 ≤ max 0 (tt P K p.1 p.2 / 2 - 1)} : ℝ) ≤ s4 P K := by
    rw [gp_card_eq (fun x y => 1 ≤ max 0 (tt P K x y / 2 - 1)), s4]
    refine sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact h
    · exact le_max_left _ _
  have hal : ∀ x, al P x ≤ al Q x := fun x =>
    Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun y _ h => hPQ _ _ h))
  have hbe : ∀ x, be P x ≤ be Q x := fun x =>
    Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun y _ h => hPQ _ _ h))
  have hc : K / θ ≤ 8 / θ * K := by
    have : 0 < K / θ := by positivity
    have : 8 / θ * K = 8 * (K / θ) := by ring
    linarith
  have hs : ({p ∈ Qp P | ¬ (K / θ ≤ al Q p.1 ∧ K / θ ≤ be Q p.2)} : Finset (V × V)) ⊆
      ({p ∈ Qp P | ν / 2 < a p.1 ∧ al P p.1 < 8 / θ * K} ∪
        {p ∈ Qp P | ν / 2 < a p.2 ∧ al (fun x y => P y x) p.2 < 8 / θ * K}) ∪
        {p ∈ Qp P | 1 ≤ max 0 (tt P K p.1 p.2 / 2 - 1)} := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.1 hp
    have hq : P p.1 p.2 := (mem_filter.1 hp).2
    simp only [mem_union, mem_filter, hp, true_and]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    rcases hA _ _ hq with h | h
    · have d := c1 h
      refine absurd (gp_tt_big hθ hθ' hK hq d ((hbe _).trans_lt ?_)) (not_le.2 c3)
      by_contra hh
      exact hn ⟨hc.trans (d.trans (hal _)), not_lt.1 hh⟩
    · have d := c2 h
      have := gp_tt_big (Q := fun x y => P y x) hθ hθ' hK (x := p.2) (y := p.1) hq d
        ((hal _).trans_lt (by
          by_contra hh
          exact hn ⟨not_lt.1 hh, hc.trans (d.trans (hbe _))⟩))
      rw [tt_flip] at this
      exact absurd this (not_le.2 c3)
  have h4 := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h5 := (Nat.cast_le (α := ℝ)).2 h4
  push_cast at h5
  have e : 8 / θ * K * hh a ν = #{x | ν / 2 < a x} * (8 / θ * K) +
    #{x | ν / 2 < a x} * (8 / θ * K) := by unfold hh; ring
  linarith

/-- (A3). -/
lemma gp_badA3 {θ : ℝ} (hθ : 0 < θ) :
    (#{p ∈ Qp Q | ¬ tt Q K p.1 p.2 ≤ 2 + 2 * θ} : ℝ) * θ ≤ s4 Q K := by
  rw [gp_card_eq (fun x y => ¬ tt Q K x y ≤ 2 + 2 * θ), s4, sum_mul]
  refine sum_le_sum fun p _ => ?_
  by_cases h : tt Q K p.1 p.2 ≤ 2 + 2 * θ
  · rw [if_neg (not_not.2 h), zero_mul]; exact le_max_left _ _
  · rw [if_pos h, one_mul]; exact le_max_of_le_right (by linarith)

/-- Inequality (3.8). -/
lemma gp_deficient {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hK : 0 < K) {x x' : V}
    (h1 : K / r ^ 2 ≤ al Q x) (h2 : jp Q x x' < (1 - r) * al Q x) :
    r * (jp Q x x' / ha Q K x) ≤ ep Q K x x' := by
  have hK2 : 2 * K ≤ al Q x := by
    refine le_trans ?_ h1
    have : r ^ 2 ≤ 1 / 100 := by nlinarith
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have a0 : 0 < al Q x := by linarith
  have e : ha Q K x = al Q x := max_eq_left (by linarith)
  have j0 := jp_nonneg (Q := Q) x x'
  unfold ep wp
  rw [e]
  have d1 : jp Q x x' / al Q x < 1 - r := by rwa [div_lt_iff₀ a0]
  have d0 : 0 ≤ jp Q x x' / al Q x := by positivity
  rcases le_total 1 (jp Q x x' / K) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]
    have : 2 * (jp Q x x' / al Q x) ≤ jp Q x x' / K := by
      rw [← mul_div_assoc, div_le_div_iff₀ a0 hK]; nlinarith
    nlinarith

/-- (A4) for a set `B` of arcs. -/
lemma gp_badA4_aux {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hK : 0 < K) (R : V → V → Prop)
    (hR : ∀ x x', R x x' → G x x' ∧ K / r ^ 2 ≤ al Q x ∧ jp Q x x' < (1 - r) * al Q x)
    (B : Finset (V × V)) (hB : ∀ p ∈ B, Q p.1 p.2 ∧ K / r ^ 2 ≤ al Q p.1 ∧
      r ^ 2 * Fintype.card V / 2 ≤ #{x' | Q x' p.2 ∧ R p.1 x'}) :
    #B * (r ^ 2 / 2) * r ≤ ∑ p ∈ Gp G, ep Q K p.1 p.2 := by
  have e := sum_jp (Q := Q) (K := K) R
  have h1 : r * ∑ p : V × V with R p.1 p.2, jp Q p.1 p.2 / ha Q K p.1 ≤
      ∑ p ∈ Gp G, ep Q K p.1 p.2 := by
    rw [mul_sum]
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun p hp => ?_) fun p _ _ => ep_nonneg hK _ _)
    · have := hR _ _ (mem_filter.1 hp).2
      exact gp_deficient hr hr' hK this.2.1 this.2.2
    · have := hR _ _ (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, this.1⟩
  have h2 : #B * (r ^ 2 / 2) ≤
      ∑ p ∈ Qp Q, (#{x' | Q x' p.2 ∧ R p.1 x'} : ℝ) / ha Q K p.1 := by
    rw [← nsmul_eq_mul]
    refine le_trans (card_nsmul_le_sum B
      (fun p => (#{x' | Q x' p.2 ∧ R p.1 x'} : ℝ) / ha Q K p.1) _ fun p hp => ?_)
      (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.2 ⟨mem_univ _, (hB p hp).1⟩)
        fun p _ _ => div_nonneg (Nat.cast_nonneg _) (ha_pos hK _).le)
    obtain ⟨-, h2, h3⟩ := hB p hp
    have hKal : K ≤ al Q p.1 := by
      refine le_trans ?_ h2
      have : r ^ 2 ≤ 1 / 100 := by nlinarith
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h6 : ha Q K p.1 ≤ Fintype.card V := max_le (gp_al_le _) (hKal.trans (gp_al_le _))
    rw [le_div_iff₀ (ha_pos hK _)]
    have : r ^ 2 / 2 * ha Q K p.1 ≤ r ^ 2 / 2 * Fintype.card V :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  rw [← e] at h2
  have := mul_le_mul_of_nonneg_right h2 hr.le
  linarith

/-- (A4), first half. -/
lemma gp_badA4 {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hK : 0 < K)
    (hz : ∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ r ^ 2 * Fintype.card V / 2) :
    (#{p ∈ Qp Q | K / r ^ 2 ≤ al Q p.1 ∧ r ^ 2 * Fintype.card V <
      #{x' | Q x' p.2 ∧ x' ≠ p.1 ∧ jp Q p.1 x' < (1 - r) * al Q p.1}} : ℝ) * (r ^ 2 / 2) * r ≤
      ∑ p ∈ Gp G, ep Q K p.1 p.2 := by
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x x', R x x' ↔
    G x x' ∧ K / r ^ 2 ≤ al Q x ∧ jp Q x x' < (1 - r) * al Q x := ⟨_, fun _ _ => Iff.rfl⟩
  refine gp_badA4_aux hr hr' hK R (fun x x' => (hR x x').1) _ fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
  refine ⟨(mem_filter.1 h1).2, h2, ?_⟩
  have hs : ({x' | Q x' p.2 ∧ x' ≠ p.1 ∧ jp Q p.1 x' < (1 - r) * al Q p.1} : Finset V) ⊆
      ({x' | Q x' p.2 ∧ R p.1 x'} : Finset V) ∪ ({u | u ≠ p.1 ∧ ¬ G p.1 u} : Finset V) := by
    intro v hv
    simp only [hR, mem_union, mem_filter, mem_univ, true_and] at hv ⊢
    tauto
  have h4 := (Nat.cast_le (α := ℝ)).2 ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at h4
  linarith [hz p.1]

/-- (A4), second half. -/
lemma gp_badA4' {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hK : 0 < K)
    (hz : ∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ r ^ 2 * Fintype.card V / 2) :
    (#{p ∈ Qp Q | K / r ^ 2 ≤ be Q p.2 ∧ r ^ 2 * Fintype.card V <
      #{y' | Q p.1 y' ∧ y' ≠ p.2 ∧ jm Q p.2 y' < (1 - r) * be Q p.2}} : ℝ) * (r ^ 2 / 2) * r ≤
      ∑ p ∈ Gp G, em Q K p.1 p.2 := by
  have h := gp_badA4 (Q := fun x y => Q y x) hr hr' hK hz
  rw [gp_card_flip (Q := Q) (fun x y => K / r ^ 2 ≤ al (fun x y => Q y x) x ∧
    r ^ 2 * Fintype.card V < #{x' | Q y x' ∧ x' ≠ x ∧
      jp (fun x y => Q y x) x x' < (1 - r) * al (fun x y => Q y x) x})] at h
  exact h

/-- Lemma 3.8: few arcs of `P` are not good. -/
lemma gp_badA {adj P : V → V → Prop} {θ lam ν p : ℝ} {a : V → ℝ} {z : V → V → ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1 / 100) (hK : 3 ≤ K) (hKn : K ≤ θ * Fintype.card V / 9)
    (hG : ∀ x, ¬ G x x) (hz : ∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ θ * Fintype.card V / 2)
    (hPQ : ∀ x y, P x y → Q x y) (hA : ∀ x y, P x y → ν / 2 < a x ∨ ν / 2 < a y)
    (hlam : ∀ x y, P x y → lam / 2 < z x y) (hp : 0 ≤ p)
    (hhP : 8 / θ * K * hh a ν ≤ θ ^ 2 / 200 * p) (h4P : s4 P K ≤ 2 * (θ ^ 2 / 200) * p)
    (h3Q : s3 Q G K ≤ θ ^ 2 / 200 * p) (h4Q : s4 Q K ≤ 2 * (θ ^ 2 / 200) * p)
    (htri : (#{T ∈ trG adj G | lam / 4 < zT z T} : ℝ) ≤ θ ^ 2 / 200 * K * p) :
    (#{q ∈ Qp P | ¬ GoodA adj G Q K θ z lam q.1 q.2} : ℝ) ≤ p / 8 := by
  have K0 : 0 < K := by linarith
  have hn : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h] at hKn; norm_num at hKn; linarith
    · exact h
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  obtain ⟨r, hr, hr2, hrs⟩ : ∃ r : ℝ, 0 < r ∧ θ = r ^ 2 ∧ √θ = r :=
    ⟨√θ, Real.sqrt_pos.2 hθ, (Real.sq_sqrt hθ.le).symm, rfl⟩
  have hr' : r ≤ 1 / 10 := by nlinarith
  set D : Finset (Finset V) := {T ∈ trG adj G | lam / 4 < zT z T} with hD
  have b1 := gp_badA1 D (fun T hT => by
    obtain ⟨x, y, w, -, -, -, rfl⟩ := (mem_filter.1 (mem_filter.1 hT).1).2.1
    exact card_le_three) (Qp P) (θ * Fintype.card V)
  have b2 := gp_badA2 (Q := Q) hθ hθ' hK hPQ hA
  have b3 := gp_badA3 (Q := Q) (K := K) hθ
  rw [hr2] at hz
  have b4 := gp_badA4 (Q := Q) hr hr' K0 hz
  have b5 := gp_badA4' (Q := Q) hr hr' K0 hz
  have e3 : ∑ p ∈ Gp G, ep Q K p.1 p.2 + ∑ p ∈ Gp G, em Q K p.1 p.2 = 2 * s3 Q G K := by
    rw [← sum_add_distrib, s3]; ring
  rw [← hr2] at b4 b5
  set B1 : Finset (V × V) := {p ∈ Qp P | θ * Fintype.card V <
    #{v | ({p.1, p.2, v} : Finset V) ∈ D}} with hB1
  set B2 : Finset (V × V) := {p ∈ Qp P | ¬ (K / θ ≤ al Q p.1 ∧ K / θ ≤ be Q p.2)} with hB2
  set B3 : Finset (V × V) := {p ∈ Qp Q | ¬ tt Q K p.1 p.2 ≤ 2 + 2 * θ} with hB3
  set B4 : Finset (V × V) := {p ∈ Qp Q | K / θ ≤ al Q p.1 ∧ θ * Fintype.card V <
      #{x' | Q x' p.2 ∧ x' ≠ p.1 ∧ jp Q p.1 x' < (1 - r) * al Q p.1}} with hB4
  set B5 : Finset (V × V) := {p ∈ Qp Q | K / θ ≤ be Q p.2 ∧ θ * Fintype.card V <
      #{y' | Q p.1 y' ∧ y' ≠ p.2 ∧ jm Q p.2 y' < (1 - r) * be Q p.2}} with hB5
  have hs : ({q ∈ Qp P | ¬ GoodA adj G Q K θ z lam q.1 q.2} : Finset (V × V)) ⊆
      B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5))) := by
    intro q hq
    obtain ⟨hq, hbad⟩ := mem_filter.1 hq
    have hP : P q.1 q.2 := (mem_filter.1 hq).2
    have hq' : q ∈ Qp Q := mem_filter.2 ⟨mem_univ _, hPQ _ _ hP⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    have d2 : K / θ ≤ al Q q.1 ∧ K / θ ≤ be Q q.2 := by
      by_contra h; exact c2 (mem_filter.2 ⟨hq, h⟩)
    refine hbad ⟨hPQ _ _ hP, hlam _ _ hP, ?_, d2.1, d2.2, ?_, ?_, ?_⟩
    · by_contra h
      refine c1 (mem_filter.2 ⟨hq, ?_⟩)
      simpa only [hD, mem_filter, not_le] using h
    · by_contra h; exact c3 (mem_filter.2 ⟨hq', h⟩)
    · rw [hrs]; by_contra h; exact c4 (mem_filter.2 ⟨hq', d2.1, not_le.1 h⟩)
    · rw [hrs]; by_contra h; exact c5 (mem_filter.2 ⟨hq', d2.2, not_le.1 h⟩)
  have hc : #{q ∈ Qp P | ¬ GoodA adj G Q K θ z lam q.1 q.2} ≤
      #B1 + (#B2 + (#B3 + (#B4 + #B5))) := by
    refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  have hθ2 : θ ^ 2 ≤ 1 / 10000 := by nlinarith
  have f0 : θ ^ 2 * p ≤ p / 10000 := by nlinarith
  have f1 : (#B1 : ℝ) ≤ 3 * (θ ^ 2 / 200) * p := by
    have t : 0 < θ * Fintype.card V := by positivity
    refine le_of_mul_le_mul_right (b1.trans ?_) t
    have : θ ^ 2 / 200 * K * p ≤ θ ^ 2 / 200 * (θ * Fintype.card V / 9) * p := by gcongr
    linarith
  have f3 : (#B3 : ℝ) ≤ θ / 100 * p := by
    refine le_of_mul_le_mul_right (b3.trans (h4Q.trans (le_of_eq ?_))) hθ; ring
  have f4 : (#B4 : ℝ) + #B5 ≤ r / 50 * p := by
    have t : 0 < θ / 2 * r := by positivity
    refine le_of_mul_le_mul_right ?_ t
    have : r / 50 * p * (θ / 2 * r) = 2 * (θ ^ 2 / 200 * p) := by rw [hr2]; ring
    linarith
  have g3 : θ * p ≤ 1 / 100 * p := by gcongr
  have g4 : r * p ≤ 1 / 10 * p := by gcongr
  linarith

/-! ### The path -/

theorem goodPath : GoodPathStmt := by
  intro V _ adj G P Q K ζ k₀ θ a z lam ν μ hT hs hG hθ hθ' hK hKn hζ hk hkK hH hζθ hdeg _ hzs hza hL
  obtain ⟨lam0, hP, hQ, ν1, ν2, μ1, μ2, p0, s2P, s3P, s4P, hhP, s1Q, s2Q, s3Q, s4Q, tri⟩ := hL
  have K0 : 0 < K := by linarith
  set p : ℝ := ((#(Qp P) : ℕ) : ℝ) with hp
  have p0' : 0 < p := Nat.cast_pos.2 p0
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hPQ : ∀ x y, P x y → Q x y := by
    subst hP hQ; exact fun x y h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩
  have hPG : ∀ x y, P x y → adj x y ∧ G x y := by subst hP; exact fun x y h => ⟨h.1, h.2.1⟩
  have hPz : ∀ x y, P x y → ν < z x y := by subst hP; exact fun x y h => h.2.2
  have hA : ∀ x y, P x y → ν / 2 < a x ∨ ν / 2 < a y := by
    intro x y h
    have h1 := hza x y (hPG _ _ h).2
    have h2 := hPz x y h
    by_contra hc
    push Not at hc
    linarith [hc.1, hc.2]
  have hθ2 : θ ^ 2 ≤ θ / 100 := by nlinarith
  have hdeg' : ∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ θ * Fintype.card V / 2 := fun v =>
    (hdeg v).trans (by
      have : ζ * Fintype.card V ≤ θ / 2 * Fintype.card V :=
        mul_le_mul_of_nonneg_right (by linarith) n0
      linarith)
  have hbad := gp_badA (adj := adj) (lam := lam) (z := z) hθ hθ' hK hKn hG hdeg' hPQ hA
    (fun x y h => by linarith [hPz x y h]) p0'.le hhP s4P s3Q s4Q tri
  by_contra hcon
  set U : Finset V := {x | ¬ GoodV G Q K θ z μ x} with hU
  have hV := gp_badV (Q := Q) (G := G) (z := z) (μ := μ) K0 hθ.le U
    fun x hx => (mem_filter.1 hx).2
  have hmem : ∀ x, x ∉ U → GoodV G Q K θ z μ x := fun x hx => by
    by_contra h; exact hx (mem_filter.2 ⟨mem_univ _, h⟩)
  have hup := gp_cover (Q := P) (G := G) (A := GoodA adj G Q K θ z lam) K0 hG U
    fun x y x' h1 h2 => by
      by_contra hc
      push Not at hc
      exact hcon ⟨x, y, x', hmem _ hc.1, hmem _ hc.2.1, hmem _ hc.2.2, h1, h2⟩
  have hlo := gp_lower (a := a) (ν := ν) hT hs hG hPG hK hζ hk hkK hH hA
  rw [← hp] at hlo
  have hUn : (#U : ℝ) * Fintype.card V ≤ θ / 20 * p := by
    refine le_of_mul_le_mul_right ?_ hθ
    have : θ / 20 * p * θ = 10 * (θ ^ 2 / 200 * p) := by ring
    linarith
  have e0 : θ ^ 2 * p ≤ θ / 100 * p := mul_le_mul_of_nonneg_right hθ2 p0'.le
  have e1 : θ * p ≤ 1 / 100 * p := mul_le_mul_of_nonneg_right hθ' p0'.le
  have e2 : 4 * K * hh a ν ≤ 8 / θ * K * hh a ν := by
    have h0 : 0 ≤ K * hh a ν := by unfold hh; positivity
    have h1 : 4 ≤ 8 / θ := by rw [le_div_iff₀ hθ]; linarith
    have := mul_le_mul_of_nonneg_right h1 h0
    linarith
  have hζ1 : ζ ≤ θ ^ 2 / 200 := by linarith
  have e3 : ζ * p ≤ θ ^ 2 / 200 * p := mul_le_mul_of_nonneg_right hζ1 p0'.le
  have e4 : ζ * s4 P K ≤ 1 * s4 P K :=
    mul_le_mul_of_nonneg_right (by linarith) (s4_nonneg (Q := P) (K := K))
  linarith

end LargeN
