module

public import CancellativeFive.DegreeMoments
public import CancellativeFive.Charge16
public import CancellativeFive.Triples

@[expose] public section

namespace CancellativeFive.Weighted

open Finset CancellativeFive.Incidence

/-- Use the tangent to the square at -2/5. The resulting multiaffine
lower bound is a positive combination of the eight box weights. -/
private theorem box18 {a b c : ℝ} (ha : -18/25 ≤ a ∧ a ≤ 1)
    (hb : -18/25 ≤ b ∧ b ≤ 1) (hc : -18/25 ≤ c ∧ c ≤ 1) :
    0 ≤ 1/10 + (a+b+c)/8 + (a*b+a*c+b*c)/6 + a*b*c/4 + (a^2+b^2+c^2)/250 := by
  let l := fun t : ℝ => (25 - 25*t)/43
  let r := fun t : ℝ => (18 + 25*t)/43
  have al : 0 ≤ l a := by unfold l; linarith [ha.2]
  have ar : 0 ≤ r a := by unfold r; linarith [ha.1]
  have bl : 0 ≤ l b := by unfold l; linarith [hb.2]
  have br : 0 ≤ r b := by unfold r; linarith [hb.1]
  have cl : 0 ≤ l c := by unfold l; linarith [hc.2]
  have cr : 0 ≤ r c := by unfold r; linarith [hc.1]
  have e : 0 ≤
      11/12500 * (l a*l b*l c) +
      2561/125000 * (r a*l b*l c + l a*r b*l c + l a*l b*r c) +
      61/93750 * (l a*r b*r c + r a*l b*r c + r a*r b*l c) +
      30337/25000 * (r a*r b*r c) := by positivity
  unfold l r at e
  linarith only [e, sq_nonneg (a+2/5), sq_nonneg (b+2/5), sq_nonneg (c+2/5)]

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

private noncomputable def f18 (u : V → ℝ) (T : Finset V) : ℝ :=
  1/10 + esym T 1 u / 8 + esym T 2 u / 6 + esym T 3 u / 4

variable [Fintype V]

private theorem f18_lower {u : V → ℝ} (hb : ∀ i, -18/25 ≤ u i ∧ u i ≤ 1)
    {T : Finset V} (ht : T.card = 3) :
    0 ≤ f18 u T + (∑ i ∈ T, u i ^ 2) / 250 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp ht
  obtain ⟨h1,h2,h3⟩ := esym_three hab hac hbc u
  rw [f18, h1, h2, h3]
  simp only [sum_insert (show a ∉ ({b,c} : Finset V) by simp [hab,hac]),
    sum_insert (show b ∉ ({c} : Finset V) by simp [hbc]), sum_singleton]
  linarith only [box18 (hb a) (hb b) (hb c)]

private theorem degree18 (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (ht : Fintype.card V = 18) {T : Finset V} (hcT : T.card = 3) :
    ((H.filter (T ⊆ ·)).card : ℝ) ≤ 7 := by
  let y := fun i => if i ∈ T then (0 : ℝ) else 1
  have bd := deg_three_half hc hu y hcT
  have hd : deg H y T = ((H.filter (T ⊆ ·)).card : ℝ) := by
    have h1 : ∀ E : Finset V, (∏ i ∈ E \ T, y i) = 1 :=
      fun E => prod_eq_one fun i hi => ite_eq_right (mem_sdiff.mp hi).2
    simp [deg, h1]
  have sy : (∑ i, y i ^ 2) = 15 := by
    have hh := sum_sdiff (subset_univ T) (f := fun i => y i ^ 2)
    have h1 : (∑ i ∈ univ \ T, y i ^ 2) = 15 := by
      rw [sum_congr rfl (show ∀ i ∈ univ \ T, y i ^ 2 = 1 from
        fun i hi => by simp [y,(mem_sdiff.mp hi).2]), sum_const,
        card_sdiff_of_subset (subset_univ T), card_univ, ht, hcT]
      norm_num
    have h0 : (∑ i ∈ T, y i ^ 2) = 0 := sum_eq_zero fun i hi => by simp [y,hi]
    linarith
  rw [hd, sy] at bd
  have hn : 2 * (H.filter (T ⊆ ·)).card ≤ 15 := by exact_mod_cast bd
  exact_mod_cast (show (H.filter (T ⊆ ·)).card ≤ 7 by omega)

omit [Fintype V] in
private theorem f18_sum (u : V → ℝ) (S : Finset V) :
    ∑ T ∈ S.powersetCard 3, f18 u T =
      (S.card.choose 3 : ℝ) / 10 +
      ((S.card - 1).choose 2 : ℝ) * esym S 1 u / 8 +
      ((S.card - 2).choose 1 : ℝ) * esym S 2 u / 6 + esym S 3 u / 4 := by
  simp only [f18, sum_add_distrib, div_eq_mul_inv, ← sum_mul, sum_const, nsmul_eq_mul, card_powersetCard]
  unfold esym
  rw [nested S (show 1 ≤ 3 by decide), nested S (show 2 ≤ 3 by decide),
    nested S (show 3 ≤ 3 by decide)]
  norm_num

private theorem triple_total18 (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (ht : Fintype.card V = 18) {u : V → ℝ}
    (hb : ∀ i, -18/25 ≤ u i ∧ u i ≤ 1) (hz : ∑ i, u i = 0) :
    (∑ E ∈ H, ∑ T ∈ E.powersetCard 3, f18 u T) ≤
      2856/5 - 4 * ∑ i, u i ^ 2 := by
  have bd : (∑ E ∈ H, ∑ T ∈ E.powersetCard 3, f18 u T) ≤
      7 * (∑ T ∈ (univ : Finset V).powersetCard 3, (f18 u T + (∑ i ∈ T, u i ^ 2) / 250)) := by
    rw [← swap3 H (fun T _ => f18 u T), mul_sum]
    refine sum_le_sum fun T hT => ?_
    rw [sum_const, nsmul_eq_mul]
    have ct := (mem_powersetCard.mp hT).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (degree18 hc hu ht ct) (f18_lower hb ct))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  rw [sum_add_distrib, f18_sum, (newton univ u).1, hz] at bd
  simp only [div_eq_mul_inv, ← sum_mul] at bd
  rw [layer_one univ (show 1 ≤ 3 by decide), card_univ, ht] at bd
  have hc3 : (18 : ℕ).choose 3 = 816 := by decide
  have hc2 : (18 - 1 : ℕ).choose 2 = 136 := by decide
  have hc1 : (18 - 2 : ℕ).choose 1 = 16 := by decide
  rw [hc3, hc2, hc1] at bd
  norm_num at bd
  have hp : (∑ i, u i ^ 3) ≤ ∑ i, u i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (sq_nonneg (u i)) (sub_nonneg.mpr (hb i).2)]
  have hw : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [bd, hp, hw, e2_val univ u hz, e3_val univ u hz]

private theorem remainder18 (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (ht : Fintype.card V = 18) {u : V → ℝ} (hw : (∑ i, u i ^ 2) < 4.032) :
    -7 * (∑ i, u i ^ 2) ≤ poly H u := by
  let y := fun i => |u i|
  have y0 : ∀ i, 0 ≤ y i := fun i => abs_nonneg _
  have y2 : ∀ i, y i ^ 2 = u i ^ 2 := fun i => sq_abs _
  have sy : (∑ i, y i) ≤ 9 := by
    have c := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℝ)) y
    simp only [one_mul, one_pow, y2, sum_const, card_univ, ht, nsmul_eq_mul] at c
    norm_num at c
    nlinarith
  have sy0 : 0 ≤ ∑ i, y i := sum_nonneg fun i _ => y0 i
  have sy3 : (∑ i, y i ^ 3) ≤ (∑ i, y i) * (∑ i, y i ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi := single_le_sum (f := y) (fun i _ => y0 i) (mem_univ i)
    rw [pow_succ', pow_two]
    exact mul_le_mul_of_nonneg_right hi (mul_self_nonneg _)
  have e : esym univ 3 y ≤ 122 := by
    have p := pow_le_pow_left₀ sy0 sy 3
    have q : 0 ≤ ∑ i, y i ^ 3 := sum_nonneg fun i _ => pow_nonneg (y0 i) _
    linarith only [p,q,sy3,(newton univ y).2.2]
  have pq : |poly H u| ≤ poly H y := by
    unfold poly
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_prod,y,le_refl]
  have b : 2 * (10 * poly H y) ≤ esym univ 3 y * (∑ i, u i ^ 2) := by
    rw [← tsum_first hc.1 y, esym, mul_sum, sum_mul]
    refine sum_le_sum fun T hT => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => y0 i)
    have h := deg_three_half hc hu y (mem_powersetCard.mp hT).2
    simp only [y2] at h
    exact h
  have hw0 : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [neg_le_abs (poly H u), pq, b, mul_le_mul_of_nonneg_right e hw0, hw0]

omit [Fintype V] in
private theorem expansion18 (hc : Canc H) (u : V → ℝ)
    (hst : ∑ E ∈ H, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = 0) :
    (∑ E ∈ H, ∏ i ∈ E, (1 + u i)) =
      (∑ E ∈ H, ∑ T ∈ E.powersetCard 3, f18 u T) - poly H u / 4 := by
  have ht : ∀ E ∈ H, (∑ T ∈ E.powersetCard 3, f18 u T) =
      1 + 3/4 * esym E 1 u + 1/2 * esym E 2 u + 1/4 * esym E 3 u := by
    intro E he
    rw [f18_sum, hc.1 E he]
    norm_num [Nat.choose]
    ring
  have hl : ∀ j, (∑ E ∈ H, esym E j u) = Hj H u j := fun _ => rfl
  rw [sum_congr rfl ht, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum, hl, hl, hl]
  have h0 : Hj H u 0 = H.card := by simp [Hj]
  have h5 : Hj H u 5 = poly H u := by
    unfold Hj poly
    refine sum_congr rfl fun E he => ?_
    rw [← hc.1 E he, powersetCard_self, sum_singleton]
  rw [layers_prod hc.1]
  rw [layers_deriv hc.1] at hst
  simp only [sum_range_succ, sum_range_zero, h0, h5] at hst ⊢
  push_cast at hst
  linarith

private theorem stationary18 (hc : Canc H) {x u : V → ℝ}
    (hs : ∀ i, dpoly H x i = 5 * poly H x)
    (ho : ∀ i, 1 + u i = 18 * x i) (hz : ∑ i, u i = 0) :
    18 ^ 5 * poly H x = (∑ E ∈ H, ∑ T ∈ E.powersetCard 3, f18 u T) - poly H u / 4 := by
  have sw : ∑ E ∈ H, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, x k = ∑ i, u i * dpoly H x i := by
    unfold dpoly
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    rw [← sum_filter]
    congr 1
    ext i; simp
  have deriv : ∑ E ∈ H, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = 0 := by
    have e : ∀ E ∈ H, (∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k))
        = 18 ^ 4 * ∑ i ∈ E, u i * ∏ k ∈ E.erase i, x k := by
      intro E hE
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [ho]
      rw [prod_mul_distrib, prod_const, card_erase_of_mem hi, hc.1 E hE]
      ring
    rw [sum_congr rfl e, ← mul_sum, sw]
    simp only [hs, ← sum_mul, hz, zero_mul, mul_zero]
  rw [← expansion18 hc u deriv, poly, mul_sum]
  refine sum_congr rfl fun E he => ?_
  simp only [ho]
  rw [prod_mul_distrib, prod_const, hc.1 E he]

/-- Exclusion of a stationary eighteen-point vector in the remaining box. -/
theorem eighteen (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (ht : Fintype.card V = 18) {x : V → ℝ} (hx : x ∈ Simplex V)
    (hs : ∀ i, dpoly H x i = 5 * poly H x)
    (hb : ∀ i, 7/450 < x i ∧ x i < 1/9) (hw : (∑ i, x i ^ 2) < 0.068) :
    3125 * poly H x < 19/20 := by
  let u := fun i => 18 * x i - 1
  have ho : ∀ i, 1 + u i = 18 * x i := fun i => by unfold u; ring
  have hz : ∑ i, u i = 0 := by
    unfold u
    rw [sum_sub_distrib, ← mul_sum, hx.2, sum_const, card_univ, ht, nsmul_eq_mul]
    norm_num
  have hb' : ∀ i, -18/25 ≤ u i ∧ u i ≤ 1 := by
    intro i
    unfold u
    constructor <;> linarith [(hb i).1, (hb i).2]
  have hw' : (∑ i, u i ^ 2) < 4.032 := by
    have q : ∀ i, u i ^ 2 = 324 * x i ^ 2 - 36 * x i + 1 := fun i => by unfold u; ring
    simp only [q, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx.2, sum_const, card_univ,
      ht, nsmul_eq_mul]
    norm_num
    linarith
  have hw0 : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [stationary18 hc hs ho hz, triple_total18 hc hu ht hb' hz,
    remainder18 hc hu ht hw', hw0]

end CancellativeFive.Weighted
