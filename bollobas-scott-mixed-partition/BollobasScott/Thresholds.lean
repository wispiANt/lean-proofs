module

public import BollobasScott.Counterexample

@[expose] public section

/-! Heavy-vertex rounding following Lin and Zeng, §4, and sharp restricted thresholds. -/

/-! Supporting inequalities for the roots used in heavy vertex rounding. -/
namespace BollobasScott.Companion
open Finset

private lemma reflect_range (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, f (n-1-j)) = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', sum_range_succ f]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [← ih]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1
    omega

private lemma geom (z : ℝ) (d : ℕ) :
    (z-1) * (∑ j ∈ range d, z^j) = z^d-1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Pair complementary exponents in a geometric sum when the base is above one. -/
private lemma geom_upper {d h : ℕ} (hd : 1 ≤ d) (hu : d ≤ 2*h+1) {z : ℝ} (hz : 1 ≤ z) :
    z^d - 1 ≤ (z-1) * (d + (h : ℝ)*(z^d-1)) := by
  suffices ∑ j ∈ range d, z^j ≤ d + (h : ℝ)*(z^d-1) by
    exact (geom z d).symm.le.trans (mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hz))
  cases d with
  | zero => omega
  | succ n =>
    have hp : ∀ j ∈ range n, z^(j+1) + z^(n-1-j+1) ≤ 1 + z^(n+1) := by
      intro j hj
      have hj' := mem_range.mp hj
      have hm := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hz (n := j+1)))
        (sub_nonneg.mpr (one_le_pow₀ hz (n := n-1-j+1)))
      have he : z^(j+1) * z^(n-1-j+1) = z^(n+1) := by
        rw [← pow_add, show j+1+(n-1-j+1) = n+1 by omega]
      linarith
    have hs := sum_le_sum hp
    rw [sum_add_distrib, reflect_range (fun j => z^(j+1)), sum_const, card_range,
      nsmul_eq_mul] at hs
    have hn : (n : ℝ) ≤ 2*(h : ℝ) := by exact_mod_cast (show n ≤ 2*h by omega)
    rw [sum_range_succ', pow_zero, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr (one_le_pow₀ hz (n := n+1)))]

/-- Pair complementary exponents using arithmetic-geometric mean below one. -/
private lemma geom_lower {d h : ℕ} (hu : d ≤ 2*h+1) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    (1-z) * z^h * d ≤ 1 - z^d := by
  have hp : ∀ j ∈ range d, 2*z^h ≤ z^j + z^(d-1-j) := by
    intro j hj
    have hj' := mem_range.mp hj
    have he : (z^h)^2 ≤ z^j * z^(d-1-j) := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_of_le_one hz.le hz' (by omega)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith [sq_nonneg (z^j - z^(d-1-j))]
  have hs := sum_le_sum hp
  rw [sum_add_distrib, reflect_range (fun j => z^j), sum_const, card_range,
    nsmul_eq_mul] at hs
  linarith [geom z d, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hz')]

variable {E : Type*}

private lemma left_endpoint (S : Finset E) (a b : E → ℝ) (d : E → ℕ) {h : ℕ}
    {p t x : ℝ} (ha : ∀ e ∈ S, 0 ≤ a e) (hb : ∀ e ∈ S, 0 ≤ b e)
    (hd : ∀ e ∈ S, 1 ≤ d e ∧ d e ≤ 2*h+1) (hl : ∀ e ∈ S, b e ≠ 0 → h ≤ d e)
    (hp : 0 ≤ p) (ht : 0 < t) (hx : 0 < x)
    (eq : t + (∑ e ∈ S, (a e + p*b e)*t^d e) = x + (∑ e ∈ S, a e*x^d e)) :
    t * (p * ∑ e ∈ S, b e * t^d e) ≤
      (x-t) * (t + ∑ e ∈ S, (d e : ℝ) * ((a e + p*b e)*t^d e)) := by
  have htx : t ≤ x := by
    by_contra! hh
    have hs : ∑ e ∈ S, a e*x^d e ≤ ∑ e ∈ S, (a e + p*b e)*t^d e := by
      refine sum_le_sum fun e he => mul_le_mul ?_ (pow_le_pow_left₀ hx.le hh.le _) (by positivity) ?_
      · exact le_add_of_nonneg_right (mul_nonneg hp (hb e he))
      · exact add_nonneg (ha e he) (mul_nonneg hp (hb e he))
    linarith
  let z := x/t
  have hz : 1 ≤ z := (one_le_div ht).mpr htx
  have hzt : z*t = x := div_mul_cancel₀ _ ht.ne'
  have hdif : p * (∑ e ∈ S, b e * t^d e) = (x-t) +
      ∑ e ∈ S, (a e*x^d e - a e*t^d e) := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at eq
    rw [sum_sub_distrib]
    linarith
  have hu : ∑ e ∈ S, (a e*x^d e - a e*t^d e) ≤
      (z-1) * ∑ e ∈ S, ((d e : ℝ)*(a e*t^d e) + (h : ℝ)*(a e*x^d e - a e*t^d e)) := by
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    have hg := geom_upper (hd e he).1 (hd e he).2 hz
    have hg' := mul_le_mul_of_nonneg_right hg
      (mul_nonneg (ha e he) (pow_nonneg ht.le (d e)))
    rw [← hzt, mul_pow]
    linarith only [hg']
  have hw : (∑ e ∈ S, (d e : ℝ)*(a e*t^d e)) +
      (h : ℝ)*(p * ∑ e ∈ S, b e * t^d e) ≤
      ∑ e ∈ S, (d e : ℝ)*((a e + p*b e)*t^d e) := by
    rw [mul_sum S _ p, mul_sum S _ (h : ℝ), ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    by_cases h0 : b e = 0
    · simp [h0]
    · have hd' : (h : ℝ) ≤ (d e : ℝ) := Nat.cast_le.mpr (hl e he h0)
      have hn := mul_nonneg hp (mul_nonneg (hb e he) (pow_nonneg ht.le (d e)))
      linarith only [mul_le_mul_of_nonneg_right hd' hn]
  rw [sum_add_distrib, ← mul_sum] at hu
  have hz1 : (z-1)*t = x-t := by rw [sub_mul, hzt, one_mul]
  have hn := mul_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h) (sub_nonneg.mpr htx)
  rw [hdif] at hw
  have hw' := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hz)
  have hn' := mul_nonneg (sub_nonneg.mpr hz) hn
  have hl' : p * (∑ e ∈ S, b e * t^d e) ≤
      (z-1) * (t + ∑ e ∈ S, (d e : ℝ) * ((a e + p*b e)*t^d e)) := by
    linarith only [hw', hn', hz1, hu, hdif]
  rw [← hz1, mul_comm (z-1), mul_assoc]
  exact mul_le_mul_of_nonneg_left hl' ht.le

private lemma right_endpoint (S : Finset E) (a b : E → ℝ) (d : E → ℕ) {h : ℕ}
    {p t y : ℝ} (ha : ∀ e ∈ S, 0 ≤ a e) (hb : ∀ e ∈ S, 0 ≤ b e)
    (hd : ∀ e ∈ S, 1 ≤ d e ∧ d e ≤ 2*h+1) (hl : ∀ e ∈ S, b e ≠ 0 → h ≤ d e)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) (hy : 0 < y)
    (eq : t + (∑ e ∈ S, (a e + p*b e)*t^d e) = y + (∑ e ∈ S, (a e + b e)*y^d e)) :
    (t-y) * (t + ∑ e ∈ S, (d e : ℝ) * ((a e + p*b e)*t^d e)) ≤
      t * ((1-p) * ∑ e ∈ S, b e * t^d e) := by
  have hyt : y ≤ t := by
    by_contra! hh
    have hs : ∑ e ∈ S, (a e + p*b e)*t^d e ≤ ∑ e ∈ S, (a e + b e)*y^d e := by
      refine sum_le_sum fun e he => mul_le_mul ?_ (pow_le_pow_left₀ ht.le hh.le _) (by positivity) ?_
      · exact add_le_add_right (mul_le_of_le_one_left (hb e he) hp1) _
      · exact add_nonneg (ha e he) (hb e he)
    linarith
  let z := y/t
  have hz : 0 < z := div_pos hy ht
  have hz' : z ≤ 1 := (div_le_one ht).mpr hyt
  have hzt : z*t = y := div_mul_cancel₀ _ ht.ne'
  have hdif : (t-y) + ∑ e ∈ S, ((a e + p*b e)*t^d e - (a e + p*b e)*y^d e) =
      (1-p) * (∑ e ∈ S, b e * y^d e) := by
    rw [sum_sub_distrib]
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at eq ⊢
    linarith
  have hu : (1-z) * z^h * (∑ e ∈ S, (d e : ℝ)*((a e + p*b e)*t^d e)) ≤
      ∑ e ∈ S, ((a e + p*b e)*t^d e - (a e + p*b e)*y^d e) := by
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    have hg := geom_lower (hd e he).2 hz hz'
    have hg' := mul_le_mul_of_nonneg_right hg
      (mul_nonneg (add_nonneg (ha e he) (mul_nonneg hp (hb e he))) (pow_nonneg ht.le (d e)))
    rw [← hzt, mul_pow]
    linarith only [hg']
  have hw : (∑ e ∈ S, b e * y^d e) ≤ z^h * (∑ e ∈ S, b e * t^d e) := by
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    by_cases h0 : b e = 0
    · simp [h0]
    · have hh := pow_le_pow_of_le_one hz.le hz' (hl e he h0)
      rw [← hzt, mul_pow]
      linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (hb e he) (pow_nonneg ht.le (d e)))]
  have hz1 : (1-z)*t = t-y := by rw [sub_mul, hzt, one_mul]
  have hn : z^h * (t-y) ≤ t-y := mul_le_of_le_one_left (sub_nonneg.mpr hyt)
    (pow_le_one₀ hz.le hz')
  have hw' := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hp1)
  have hl' : (1-z) * (t + ∑ e ∈ S, (d e : ℝ) * ((a e + p*b e)*t^d e)) ≤
      (1-p) * (∑ e ∈ S, b e * t^d e) := by
    apply le_of_mul_le_mul_left _ (pow_pos hz h)
    linarith only [hw', hn, congrArg (fun x => z^h*x) hz1, hu, hdif]
  rw [← hz1, mul_comm (1-z), mul_assoc]
  exact mul_le_mul_of_nonneg_left hl' ht.le

/-- For the polynomial with coefficients `a e + p * b e` and a unit linear
term, the positive root at level `K` is below the chord of the endpoint roots.
The upper degree limit is twice the minimum varying degree plus one. -/
theorem root_jensen (S : Finset E) (a b : E → ℝ) (d : E → ℕ) {h : ℕ} {p t x y K : ℝ}
    (ha : ∀ e ∈ S, 0 ≤ a e) (hb : ∀ e ∈ S, 0 ≤ b e)
    (hd : ∀ e ∈ S, 1 ≤ d e ∧ d e ≤ 2*h+1) (hl : ∀ e ∈ S, b e ≠ 0 → h ≤ d e)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (et : t + (∑ e ∈ S, (a e + p*b e)*t^d e) = K)
    (ex : x + (∑ e ∈ S, a e*x^d e) = K) (ey : y + (∑ e ∈ S, (a e + b e)*y^d e) = K) :
    t ≤ (1-p)*x + p*y := by
  have hw : 0 < t + ∑ e ∈ S, (d e : ℝ) * ((a e + p*b e)*t^d e) :=
    add_pos_of_pos_of_nonneg ht (sum_nonneg fun e he => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (add_nonneg (ha e he) (mul_nonneg hp (hb e he))) (pow_nonneg ht.le _)))
  have h₀ := left_endpoint S a b d ha hb hd hl hp ht hx (et.trans ex.symm)
  have h₁ := right_endpoint S a b d ha hb hd hl hp hp1 ht hy (et.trans ey.symm)
  apply le_of_mul_le_mul_left _ hw
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp1),
    mul_le_mul_of_nonneg_left h₁ hp]

end BollobasScott.Companion

/-! Rounding the heavy coordinates by comparing positive roots.
A linear term ensures existence even when all heavy coefficients vanish. -/
namespace BollobasScott.Companion
open Finset
noncomputable section

private theorem root_exists_reg {E : Type*} (S : Finset E) (a : E → ℝ) (d : E → ℕ)
    {K : ℝ} (hK : 0 < K) (ha : ∀ e ∈ S, 0 ≤ a e) (hd : ∀ e ∈ S, 1 ≤ d e) :
    ∃ x : ℝ, 0 < x ∧ x + (∑ e ∈ S, a e*x^d e) = K := by
  let f (x : ℝ) := x + ∑ e ∈ S, a e*x^d e
  have hc : Continuous f := continuous_id.add
    (continuous_finsetSum S (f := fun e x => a e * x ^ d e)
      fun e _ => continuous_const.mul (continuous_id.pow _))
  have hz : f 0 = 0 := by
    unfold f
    rw [zero_add]
    exact sum_eq_zero fun e he => by rw [zero_pow (Nat.ne_of_gt (hd e he)), mul_zero]
  have hu : K ≤ f K :=
    le_add_of_nonneg_right (sum_nonneg fun e he => mul_nonneg (ha e he) (pow_nonneg hK.le _))
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hK.le hc.continuousOn
    (show K ∈ Set.Icc (f 0) (f K) from ⟨hz.le.trans hK.le, hu⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hfx⟩
  intro hx0
  rw [← hx0, hz] at hfx
  exact hK.ne hfx

private theorem choose_endpoint {k : ℕ} (hk : 2 ≤ k)
    (x y t : Fin k → ℝ) (p : ℝ) (hp : 0 ≤ p) (hpk : p * k = 1)
    (hj : ∀ i, t i ≤ (1-p)*x i + p*y i) :
    ∃ a : Fin k, ∑ i, t i ≤ ∑ i, (if a = i then y i else x i) := by
  obtain ⟨a, _, ha⟩ := exists_max_image (univ : Finset (Fin k)) (fun i => y i - x i)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨a, ?_⟩
  calc
    _ ≤ ∑ i, (x i + p * (y a - x a)) := by
      apply sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (ha i hi) hp
      linarith only [hj i, h]
    _ = ∑ i, (x i + (if a = i then y i - x i else 0)) := by
      rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm _ p, hpk, one_mul]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      split <;> ring

variable {V : Type} [DecidableEq V] {k : ℕ}

private def heavyCost (H : Hypergraph V) (D : Finset V) (u : V → ℝ) (x : ℝ) :=
  x + ∑ e ∈ H, (∏ w ∈ e ∩ D, u w) * x ^ (e \ D).card

private theorem heavy_endpoints (H : Hypergraph V) (D : Finset V) {h : ℕ}
    (hh : 1 ≤ h) (hd : ∀ e ∈ H, (h ≤ (e \ D).card ∨ (e ∩ D = ∅ ∧ 1 ≤ (e \ D).card)) ∧
      (e \ D).card ≤ 2*h+1)
    (v : V) (u : V → ℝ) (hu : ∀ w, 0 ≤ u w)
    {p K t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hv : u v = p)
    (hK : 0 < K) (ht : 0 < t) (heq : heavyCost H D u t = K) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      heavyCost H D (Function.update u v 0) x = K ∧
      heavyCost H D (Function.update u v 1) y = K ∧ t ≤ (1-p)*x + p*y := by
  let d (e : Finset V) := (e \ D).card
  let a (e : Finset V) := if v ∈ e ∩ D then 0 else ∏ w ∈ e ∩ D, u w
  let b (e : Finset V) := if v ∈ e ∩ D then ∏ w ∈ (e ∩ D).erase v, u w else 0
  have ha (e) (_ : e ∈ H) : 0 ≤ a e := by
    unfold a
    split
    · exact le_rfl
    · exact prod_nonneg fun w _ => hu w
  have hb (e) (_ : e ∈ H) : 0 ≤ b e := by
    unfold b
    split
    · exact prod_nonneg fun w _ => hu w
    · exact le_rfl
  have hdeg (e) (he : e ∈ H) : 1 ≤ d e :=
    (hd e he).1.elim hh.trans (fun hx => hx.2)
  have affine (z x : ℝ) : heavyCost H D (Function.update u v z) x =
      x + ∑ e ∈ H, (a e + z*b e)*x^d e := by
    unfold heavyCost
    congr 1
    apply sum_congr rfl
    intro e _
    apply congrArg (· * x ^ d e)
    by_cases hmem : v ∈ e ∩ D
    · rw [← mul_prod_erase _ _ hmem, Function.update_self]
      simp only [a, b, ite_eq_left hmem, zero_add]
      congr 1
      exact prod_congr rfl fun w hw => Function.update_of_ne (mem_erase.mp hw).1 _ _
    · simp only [a, b, ite_eq_right hmem, mul_zero, add_zero]
      apply prod_congr rfl
      intro w hw
      exact Function.update_of_ne (by rintro rfl; contradiction) _ _
  obtain ⟨x,hx,ex⟩ := root_exists_reg H a d hK ha hdeg
  obtain ⟨y,hy,ey⟩ := root_exists_reg H (fun e => a e + b e) d hK
    (fun e he => add_nonneg (ha e he) (hb e he)) hdeg
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · simpa only [affine, zero_mul, add_zero] using ex
  · simpa only [affine, one_mul] using ey
  · apply root_jensen H a b d (h := h) ha hb
      (fun e he => ⟨hdeg e he, (hd e he).2⟩) (fun e he hb0 => by
        rcases (hd e he).1 with hlo | ⟨hno,_⟩
        · exact hlo
        · exact (hb0 (by simp only [b, hno, notMem_empty, ite_false])).elim)
      hp hp1 ht hx hy _ ex ey
    rw [← affine, ← hv, Function.update_eq_self]
    exact heq

private theorem heavy_steps (H : Hypergraph V) (D : Finset V) {h : ℕ}
    (hh : 1 ≤ h) (hd : ∀ e ∈ H, (h ≤ (e \ D).card ∨ (e ∩ D = ∅ ∧ 1 ≤ (e \ D).card)) ∧
      (e \ D).card ≤ 2*h+1)
    (hk : 2 ≤ k) {p K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hpk : p * k = 1) (hK : 0 < K)
    (S : Finset V) (c : V → Fin k) (u : Fin k → V → ℝ) (t : Fin k → ℝ)
    (hu : ∀ i w, 0 ≤ u i w) (ht : ∀ i, 0 < t i)
    (hfree : ∀ i w, w ∈ S → u i w = p)
    (hfix : ∀ i w, w ∈ D → w ∉ S → u i w = if c w = i then 1 else 0)
    (heq : ∀ i, heavyCost H D (u i) (t i) = K) (hsum : 1 ≤ ∑ i, t i) :
    ∃ (a : V → Fin k) (z : Fin k → ℝ), (∀ i, 0 < z i) ∧ 1 ≤ ∑ i, z i ∧
      ∀ i, heavyCost H D (fun w => if a w = i then 1 else 0) (z i) = K := by
  induction S using Finset.induction_on generalizing c u t with
  | empty =>
    refine ⟨c, t, ht, hsum, ?_⟩
    intro i
    refine Eq.trans ?_ (heq i)
    unfold heavyCost
    congr 1
    apply sum_congr rfl
    intro e _
    congr 1
    apply prod_congr rfl
    intro w hw
    exact (hfix i w (mem_inter.mp hw).2 (notMem_empty _)).symm
  | @insert v S hv ih =>
    have step (i : Fin k) := heavy_endpoints H D hh hd v (u i) (hu i)
      hp hp1 (hfree i v (mem_insert_self ..)) hK (ht i) (heq i)
    choose x y hxy using step
    obtain ⟨a, ha⟩ := choose_endpoint hk x y t p hp hpk (fun i => (hxy i).2.2.2.2)
    refine ih (Function.update c v a)
      (fun i => Function.update (u i) v (if a = i then 1 else 0))
      (fun i => if a = i then y i else x i) ?_ ?_ ?_ ?_ ?_ (hsum.trans ha)
    · intro i w
      by_cases hw : w = v
      · subst w
        rw [Function.update_self]
        split <;> norm_num
      · rw [Function.update_of_ne hw]
        exact hu i w
    · intro i
      split
      · exact (hxy i).2.1
      · exact (hxy i).1
    · intro i w hw
      rw [Function.update_of_ne (show w ≠ v from fun e => hv (e ▸ hw))]
      exact hfree i w (mem_insert_of_mem hw)
    · intro i w hw hwS
      by_cases hwv : w = v
      · subst w
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]
        exact hfix i w hw (by simp [hwv, hwS])
    · intro i
      split
      · exact (hxy i).2.2.2.1
      · exact (hxy i).2.2.1

/-- Round the heavy vertices, then normalize the roots to a probability vector.
The extra unit covers the initial value of the linear regularizer. -/
theorem round_heavy {h : ℕ} (H : Hypergraph V) (D : Finset V)
    (hk : 2 ≤ k) (hh : 1 ≤ h)
    (hd : ∀ e ∈ H, (h ≤ (e \ D).card ∨ (e ∩ D = ∅ ∧ 1 ≤ (e \ D).card)) ∧
      (e \ D).card ≤ 2*h+1) :
    ∃ (c : V → Fin k) (q : Fin k → ℝ), (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧
      ∀ i, (∑ e ∈ H, (if ∀ v ∈ e ∩ D, c v = i then q i ^ (e \ D).card else 0)) ≤
        (∑ e ∈ H, (1 : ℝ) / (k : ℝ)^e.card) + 1 := by
  let p : ℝ := 1 / k
  let K : ℝ := p + ∑ e ∈ H, (1 : ℝ) / (k : ℝ)^e.card
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : 0 < (k : ℝ) := zero_lt_one.trans_le hk'
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := div_le_self zero_le_one hk'
  have hpk : p * k = 1 := one_div_mul_cancel hk0.ne'
  have hK : 0 < K := add_pos_of_pos_of_nonneg hp (sum_nonneg fun _ _ => by positivity)
  have heq : heavyCost H D (fun _ => p) p = K := by
    unfold heavyCost K
    congr 1
    apply sum_congr rfl
    intro e _
    rw [prod_const, ← pow_add, add_comm, card_sdiff_add_card_inter]
    simp only [p, div_pow, one_pow]
  obtain ⟨c,t,ht,hsum,het⟩ := heavy_steps H D hh hd hk
    hp.le hp1 hpk hK D (fun _ => ⟨0, by omega⟩) (fun _ _ => p) (fun _ => p)
    (fun _ _ => hp.le) (fun _ => hp) (fun _ _ _ => rfl)
    (fun _ _ hw hn => (hn hw).elim) (fun _ => heq) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, hpk])
  let T := ∑ i, t i
  have hT : 0 < T := zero_lt_one.trans_le hsum
  refine ⟨c, fun i => t i / T, fun i => div_pos (ht i) hT, ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hT.ne'
  intro i
  have hcost := het i
  unfold heavyCost at hcost
  simp only [prod_boole, ite_mul, one_mul, zero_mul] at hcost
  have hle : (∑ e ∈ H, if ∀ v ∈ e ∩ D, c v = i then (t i / T) ^ (e \ D).card else 0) ≤
      (∑ e ∈ H, if ∀ v ∈ e ∩ D, c v = i then t i ^ (e \ D).card else 0) := by
    apply sum_le_sum
    intro e _
    split
    · exact pow_le_pow_left₀ (div_pos (ht i) hT).le (div_le_self (ht i).le hsum) _
    · exact le_rfl
  unfold K at hcost
  exact hle.trans (by linarith only [ht i, hcost, hp1])

end
end BollobasScott.Companion

/-! Simultaneous rounding of the light vertices, using finite weighted sums. -/
namespace BollobasScott.Companion
open Finset
namespace Light

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

private def wt (q : Fin k → ℝ) (ω : V → Fin k) := ∏ v, q (ω v)

/-- The independent coloring has mass qᵢ^|s| on a prescribed monochromatic set. -/
private theorem forced (q : Fin k → ℝ) (hs : ∑ i, q i = 1) (i : Fin k) (s : Finset V) :
    (∑ ω : V → Fin k, wt q ω * (if ∀ v ∈ s, ω v = i then (1 : ℝ) else 0))
    = q i ^ s.card := by
  let g (v : V) (j : Fin k) := if v ∈ s then (if j = i then q j else 0) else q j
  have hg (v : V) : ∑ j, g v j = if v ∈ s then q i else 1 := by
    by_cases h : v ∈ s <;> simp [g, h, hs]
  calc
    _ = ∑ ω : V → Fin k, ∏ v, g v (ω v) := by
      refine sum_congr rfl ?_
      intro ω _
      by_cases h : ∀ v ∈ s, ω v = i
      · rw [ite_eq_left h, mul_one]
        apply prod_congr rfl
        intro v _
        by_cases hv : v ∈ s
        · simp [g, hv, h v hv]
        · simp [g, hv]
      · rw [ite_eq_right h, mul_zero]
        push Not at h
        obtain ⟨v,hv,hne⟩ := h
        exact (prod_eq_zero (mem_univ v) (by simp [g, hv, hne])).symm
    _ = ∏ v, ∑ j, g v j := (Fintype.prod_sum g).symm
    _ = _ := by simp only [hg, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

private def paint (D : Finset V) (a ω : V → Fin k) (v : V) :=
  if v ∈ D then a v else ω v

private def hit (c : V → Fin k) (i : Fin k) (e : Finset V) : ℝ :=
  if ∀ v ∈ e, c v = i then 1 else 0

private def mass (D : Finset V) (a : V → Fin k) (q : Fin k → ℝ) (i : Fin k) (e : Finset V) : ℝ :=
  if ∀ v ∈ e ∩ D, a v = i then q i ^ (e \ D).card else 0

variable (H : Hypergraph V) (D : Finset V) (a : V → Fin k) (q : Fin k → ℝ)
    (hs : ∑ i, q i = 1) (i : Fin k)

include hs in
private theorem avg_hit (e : Finset V) :
    (∑ ω, wt q ω * hit (paint D a ω) i e) = mass D a q i e := by
  have hp (ω : V → Fin k) : (∀ v ∈ e, paint D a ω v = i) ↔
      (∀ v ∈ e ∩ D, a v = i) ∧ (∀ v ∈ e \ D, ω v = i) := by
    constructor
    · intro h
      constructor
      · intro v hv
        obtain ⟨he,hd⟩ := mem_inter.mp hv
        simpa [paint, hd] using h v he
      · intro v hv
        obtain ⟨he,hd⟩ := mem_sdiff.mp hv
        simpa [paint, hd] using h v he
    · rintro ⟨h₁,h₂⟩ v hv
      by_cases hd : v ∈ D
      · exact (ite_eq_left hd).trans (h₁ v (mem_inter.mpr ⟨hv,hd⟩))
      · exact (ite_eq_right hd).trans (h₂ v (mem_sdiff.mpr ⟨hv,hd⟩))
  simp only [hit, mass, hp, ite_and]
  split
  · exact forced q hs i (e \ D)
  · simp

private theorem hit_mul (c : V → Fin k) (e f : Finset V) :
    hit c i e * hit c i f = hit c i (e ∪ f) := by
  simp only [hit, forall_mem_union, ite_and]
  split <;> simp

private def count (c : V → Fin k) (i : Fin k) : ℝ :=
  internal H (univ.filter fun v => c v = i)

private theorem count_eq (c : V → Fin k) : count H c i = ∑ e ∈ H, hit c i e := by
  unfold count internal
  rw [← sum_boole]
  simp [hit, Finset.subset_iff]

include hs in
private theorem total_weight : ∑ ω : V → Fin k, wt q ω = 1 := by
  simpa [wt, hs] using (Fintype.prod_sum (fun (_ : V) j => q j)).symm

theorem variance {Ω : Type} [Fintype Ω] (w Y : Ω → ℝ) (μ : ℝ)
    (hw : ∑ x, w x = 1) (hμ : ∑ x, w x * Y x = μ) :
    ∑ x, w x * (Y x - μ)^2 = (∑ x, w x * (Y x)^2) - μ^2 := by
  have h (x : Ω) : w x * (Y x - μ)^2 =
      w x * (Y x)^2 - w x * Y x * (2 * μ) + w x * μ^2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul, hw, hμ]
  ring

include hs in
private theorem var_eq :
    (∑ ω, wt q ω * (count H (paint D a ω) i - ∑ e ∈ H, mass D a q i e)^2) =
      ∑ e ∈ H, ∑ f ∈ H, (mass D a q i (e ∪ f) - mass D a q i e * mass D a q i f) := by
  have hμ : (∑ ω, wt q ω * count H (paint D a ω) i) = ∑ e ∈ H, mass D a q i e := by
    simp only [count_eq, mul_sum]
    rw [sum_comm]
    simp only [avg_hit D a q hs i]
  rw [variance _ _ _ (total_weight q hs) hμ]
  simp only [count_eq, sq, sum_mul_sum, sum_sub_distrib, hit_mul]
  simp only [mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [sum_comm]
  simp only [avg_hit D a q hs i]

include hs in
private theorem mass_range (hq : ∀ j, 0 < q j) (e : Finset V) :
    0 ≤ mass D a q i e ∧ mass D a q i e ≤ 1 := by
  have hi : q i ≤ 1 := hs ▸ single_le_sum (s := univ) (f := q)
    (fun j _ => (hq j).le) (mem_univ i)
  unfold mass
  split
  · exact ⟨pow_nonneg (hq i).le _, pow_le_one₀ (hq i).le hi⟩
  · exact ⟨le_rfl,zero_le_one⟩

include hs in
/-- Only intersections outside the already colored set can contribute. -/
private theorem covariance (hq : ∀ j, 0 < q j) (e f : Finset V) :
    mass D a q i (e ∪ f) - mass D a q i e * mass D a q i f ≤
      ∑ v ∈ e \ D, (if v ∈ f then (1 : ℝ) else 0) := by
  have hnn (v : V) (_ : v ∈ e \ D) : 0 ≤ (if v ∈ f then (1 : ℝ) else 0) := by
    split <;> simp
  by_cases h : Disjoint (e \ D) (f \ D)
  · have he : mass D a q i (e ∪ f) = mass D a q i e * mass D a q i f := by
      simp only [mass, union_inter_distrib_right, forall_mem_union, union_sdiff_distrib,
        card_union_of_disjoint h, pow_add, ite_and]
      split <;> simp
    rw [he, sub_self]
    exact sum_nonneg hnn
  · obtain ⟨v,he,hf⟩ := not_disjoint_iff.mp h
    have h₁ := single_le_sum hnn he
    rw [ite_eq_left (mem_sdiff.mp hf).1] at h₁
    exact (sub_le_self _ (mul_nonneg (mass_range D a q hs i hq e).1
      (mass_range D a q hs i hq f).1)).trans ((mass_range D a q hs i hq (e ∪ f)).2.trans h₁)

include hs in
private theorem var_le {r : ℕ} {d : ℝ} (hq : ∀ j, 0 < q j) (hd : 0 ≤ d)
    (hdeg : ∀ v ∉ D, ((H.filter fun e => v ∈ e).card : ℝ) ≤ d)
    (hr : ∀ e ∈ H, e.card ≤ r) :
    (∑ ω, wt q ω * (count H (paint D a ω) i - ∑ e ∈ H, mass D a q i e)^2)
      ≤ H.card * ((r : ℝ) * d) := by
  rw [var_eq H D a q hs i, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  refine (sum_le_sum fun f (_ : f ∈ H) => covariance D a q hs i hq e f).trans ?_
  rw [sum_comm]
  simp only [sum_boole]
  calc
    _ ≤ ∑ _v ∈ e \ D, d := sum_le_sum fun v hv => hdeg v (mem_sdiff.mp hv).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_le_card sdiff_subset).trans (hr e he))) hd

end Light
open Light

/-- Round independent light colors simultaneously. The bound sums one
variance estimate per color over the same finite sample space. -/
theorem light_round {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    (H : Hypergraph V) (D : Finset V) (a : V → Fin k) (q : Fin k → ℝ)
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    {d E : ℝ} (hd : 0 ≤ d)
    (hdeg : ∀ v ∉ D, ((H.filter fun e => v ∈ e).card : ℝ) ≤ d)
    (hr : ∀ e ∈ H, e.card ≤ r)
    (hE : 0 ≤ E) (hvar : (k : ℝ)*r*H.card*d ≤ E^2) :
    ∃ c : V → Fin k, ∀ i, (internal H (univ.filter fun v => c v = i) : ℝ) ≤
      (∑ e ∈ H, if ∀ v ∈ e ∩ D, a v = i then q i ^ (e \ D).card else 0) + E := by
  let dev (ω : V → Fin k) (i : Fin k) :=
    count H (paint D a ω) i - ∑ e ∈ H, mass D a q i e
  have hsum : (∑ ω, wt q ω * (∑ i, dev ω i ^ 2)) ≤ ∑ ω : V → Fin k, wt q ω * E^2 := by
    rw [← sum_mul, total_weight q hs, one_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (s := univ) fun i _ => var_le H D a q hs i hq hd hdeg hr).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    calc
      _ = (k : ℝ)*r*H.card*d := by ring
      _ ≤ _ := hvar
  obtain ⟨ω,_,hω⟩ := exists_le_of_sum_le ⟨a,mem_univ a⟩ hsum
  have hw : 0 < wt q ω := prod_pos fun v _ => hq (ω v)
  have hall := le_of_mul_le_mul_left hω hw
  refine ⟨paint D a ω, fun i => ?_⟩
  have hi : dev ω i ^ 2 ≤ E^2 :=
    (single_le_sum (f := fun j => dev ω j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hall
  have hu : dev ω i ≤ E := by nlinarith
  exact (sub_le_iff_le_add'.mp hu)

end BollobasScott.Companion

/-! The number of vertices above a relative degree cutoff is uniformly
bounded. Any discarded edge costs at most one when restored. -/
namespace BollobasScott.Companion
open Finset

section
variable {V : Type} [DecidableEq V] {H : Hypergraph V} {D : Finset V}

private theorem heavy_count {r : ℕ} {γ : ℝ}
    (hm : 0 < (H.card : ℝ)) (hγ : 0 < γ) (hr : ∀ e ∈ H, e.card ≤ r)
    (hd : ∀ v ∈ D, γ * H.card ≤ ((H.filter fun e => v ∈ e).card : ℝ)) :
    (D.card : ℝ) ≤ r / γ := by
  have hinc : ∑ v ∈ D, (H.filter fun e => v ∈ e).card ≤ r * H.card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm]
    refine le_trans (b := ∑ _e ∈ H, r) (sum_le_sum fun e he => ?_) (by simp)
    rw [← card_filter]
    exact (card_le_card fun v hv => (mem_filter.mp hv).2).trans (hr e he)
  apply (le_div_iff₀ hγ).mpr
  apply (mul_le_mul_iff_left₀ hm).mp
  calc
    _ = ∑ _v ∈ D, γ * H.card := by rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ v ∈ D, ((H.filter fun e => v ∈ e).card : ℝ) := sum_le_sum hd
    _ ≤ _ := by exact_mod_cast hinc

private theorem return_edges {G : Hypergraph V} (hG : G ⊆ H) (A : Finset V) :
    (internal H A : ℝ) ≤ (H \ G).card + (internal G A : ℝ) := by
  suffices internal H A ≤ (H \ G).card + internal G A by exact_mod_cast this
  unfold internal
  have h := card_union_le ((H \ G).filter fun e => e ⊆ A) (G.filter fun e => e ⊆ A)
  rw [← filter_union, sdiff_union_of_subset hG] at h
  exact h.trans (Nat.add_le_add_right (card_filter_le _ _) _)

end
end BollobasScott.Companion

namespace BollobasScott.Companion
open Finset

/-- The heavy set for a fixed relative degree cutoff. -/
noncomputable def heavy {V : Type} [Fintype V] [DecidableEq V] (H : Hypergraph V) (γ : ℝ) :=
  univ.filter fun v : V => γ * H.card < ((H.filter fun e => v ∈ e).card : ℝ)

/-- It suffices to find one coloring of D and one common distribution on
its complement, with expected loads below the target plus a unit. -/
def MeanBound {V : Type} [DecidableEq V] (k : ℕ) (G : Hypergraph V) (D : Finset V) : Prop :=
  ∃ (a : V → Fin k) (q : Fin k → ℝ), (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧
    ∀ i, (∑ e ∈ G, if ∀ v ∈ e ∩ D, a v = i then q i ^ (e \ D).card else 0) ≤
      target k G + 1

/-- Finish any expected-load bound with the same variance and deletion budgets. -/
theorem after_deletion {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    {H G : Hypergraph V} {ε : ℝ} (hk : 2 ≤ k) (hr : 0 < r) (hε : 0 < ε)
    (hG : G ⊆ H) (hGr : ∀ e ∈ G, e.card ≤ r)
    (hunit : 1 ≤ ε/3 * H.card) (hdel : ((H \ G).card : ℝ) ≤ ε/3 * H.card)
    (means : MeanBound k G (heavy H ((ε/3)^2 / ((k : ℝ)*r)))) :
    Feasible k H (ε * H.card) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let b := ε / 3
  let γ := b^2 / ((k : ℝ) * r)
  have hb : 0 < b := by unfold b; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  let D := heavy H γ
  have hl (v : V) (hv : v ∉ D) : ((G.filter fun e => v ∈ e).card : ℝ) ≤ γ * H.card := by
    have sub : (G.filter fun e => v ∈ e) ⊆ H.filter fun e => v ∈ e := by
      intro e he
      obtain ⟨he, hv⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hG he, hv⟩
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩))
  have hvar : (k : ℝ) * r * G.card * (γ * H.card) ≤ (b * H.card)^2 := by
    calc
      _ ≤ (k : ℝ) * r * H.card * (γ * H.card) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hG)) (by positivity))
        (by positivity)
      _ = (k : ℝ) * r * γ * (H.card : ℝ)^2 := by ring
      _ = _ := by
        unfold γ
        rw [mul_div_cancel₀ _ (by positivity), mul_pow]
  obtain ⟨a, q, hq, hsum, hmean⟩ := means
  obtain ⟨c, hc⟩ := light_round G D a q hq hsum (by positivity) hl
    hGr (by positivity) hvar
  have hT : (∑ e ∈ G, (1 : ℝ) / (k : ℝ)^e.card) ≤
      ∑ e ∈ H, (1 : ℝ) / (k : ℝ)^e.card :=
    sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => by positivity
  refine ⟨c, fun i => ?_⟩
  apply le_trans (return_edges hG _)
  have hmean₂ : (∑ e ∈ G, if ∀ v ∈ e ∩ D, a v = i then q i ^ (e \ D).card else 0) ≤
      (∑ e ∈ G, (1 : ℝ) / (k : ℝ)^e.card) + 1 := by
    apply le_trans _ (hmean i)
    refine le_of_eq (sum_congr rfl fun e _ => ?_)
    by_cases hx : ∀ v ∈ e ∩ D, a v = i
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
  refine (add_le_add hdel ((hc i).trans (add_le_add_left
    (hmean₂.trans (add_le_add hT hunit)) _))).trans ?_
  unfold b target
  exact le_of_eq (by ring)

end BollobasScott.Companion

namespace BollobasScott
open Finset

/-- Small pair codegree bounds every relevant extension count when the
minimum edge size is at least h+1. -/
theorem CoreGood.to_sparse {k s r h a : ℕ} (hg : CoreGood k s r h)
    (ha : s ≤ a) (hh : h+1 ≤ a) : Companion.Good k a r := by
  intro ε hε
  obtain ⟨δ,hδ,M,g⟩ := hg ε hε
  refine ⟨δ,hδ,M,fun V _ _ H hm hs hp => g V H hm
    (fun e he => ⟨ha.trans (hs e he).1, (hs e he).2⟩) ?_⟩
  intro T _
  by_cases hT : 1 < T.card
  · obtain ⟨v,hv,w,hw,hne⟩ := one_lt_card.mp hT
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hp v w hne)
    intro e he
    obtain ⟨he,sub,_⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, sub hv, sub hw⟩
  · have hz : extensions H h T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,sub,lt⟩ := mem_filter.mp he
      have := (hs e he).1
      rw [card_sdiff_of_subset sub] at lt
      omega
    rw [hz,card_empty,Nat.cast_zero]
    positivity

/-- A uniform bound on the number of edges discarded around a set D.
Each discarded edge has a unique nonempty trace on D. -/
private theorem count_short {V : Type} [DecidableEq V] {H : Hypergraph V} {h : ℕ}
    (D : Finset V) {x : ℝ} (hx : 0 ≤ x)
    (hp : ∀ T : Finset V, T.Nonempty → ((extensions H h T).card : ℝ) ≤ x) :
    ((H \ H.filter fun e => h ≤ (e \ D).card ∨ e ∩ D = ∅).card : ℝ) ≤
      (D.powerset.card : ℝ) * x := by
  let S := D.powerset.erase ∅
  have sub : H \ H.filter (fun e => h ≤ (e \ D).card ∨ e ∩ D = ∅) ⊆
      S.biUnion (extensions H h) := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have ne : e ∩ D ≠ ∅ := fun heq => hn (mem_filter.mpr ⟨he,Or.inr heq⟩)
    have lt : (e \ D).card < h := lt_of_not_ge fun hg => hn (mem_filter.mpr ⟨he,Or.inl hg⟩)
    have diff : e \ (e ∩ D) = e \ D := by ext; simp
    exact mem_biUnion.mpr ⟨e ∩ D, mem_erase.mpr ⟨ne,mem_powerset.mpr inter_subset_right⟩,
      mem_filter.mpr ⟨he,inter_subset_left,by rwa [diff]⟩⟩
  calc
    _ ≤ ∑ T ∈ S, ((extensions H h T).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _T ∈ S, x := sum_le_sum fun T hT =>
      hp T (nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) hx

/-- After discarding the short extensions, only this finite coloring
problem is needed. All remaining light-only edges are retained. -/
theorem core_of_means {k s r h : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (give : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Hypergraph V) (D : Finset V),
      (∀ e ∈ G, s ≤ e.card ∧ e.card ≤ r) →
      (∀ e ∈ G, h ≤ (e \ D).card ∨ e ∩ D = ∅) → Companion.MeanBound k G D) :
    CoreGood k s r h := by
  intro ε hε
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let b := ε / 3
  let γ := b^2 / ((k : ℝ) * r)
  have hb : 0 < b := by unfold b; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((r : ℝ) / γ)
  let δ := b / ((2^n : ℕ) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / b)
  refine ⟨δ, hδ, M, ?_⟩
  intro V _ _ H hm hsize hp
  have hmul : 1 / b < H.card := hM.trans_le (Nat.cast_le.mpr hm)
  have hm' : 0 < (H.card : ℝ) := lt_trans (by positivity) hmul
  have hunit : 1 ≤ b * H.card := by rw [mul_comm]; exact ((div_lt_iff₀ hb).mp hmul).le
  let D := Companion.heavy H γ
  let G := H.filter fun e => h ≤ (e \ D).card ∨ e ∩ D = ∅
  have hG : G ⊆ H := filter_subset _ _
  have hD : D.card ≤ n := Nat.cast_le.mp ((Companion.heavy_count hm' hγ
    (fun e he => (hsize e he).2) (D := D) (fun v hv => (mem_filter.mp hv).2.le)).trans hn.le)
  have hdel : ((H \ G).card : ℝ) ≤ b * H.card := by
    calc
      _ ≤ (D.powerset.card : ℝ) * (δ * H.card) := count_short D (by positivity) hp
      _ ≤ ((2^n : ℕ) : ℝ) * (δ * H.card) := by
        rw [card_powerset]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hD)) (by positivity)
      _ = _ := by unfold δ; rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact Companion.after_deletion hk (by omega : 0 < r) hε hG
    (fun e he => (hsize e (hG he)).2) hunit hdel
    (give V G D (fun e he => hsize e (hG he)) (fun e he => (mem_filter.mp he).2))

theorem core_positive {k s r h : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hh : 1 ≤ h) (hr : r ≤ 2*h+1) : CoreGood k s r h := by
  refine core_of_means hk hs hsr ?_
  intro V _ _ G D hsize hD
  refine Companion.round_heavy G D hk hh ?_
  intro e he
  have he' := hsize e he
  refine ⟨?_, (card_le_card sdiff_subset).trans (he'.2.trans hr)⟩
  rcases hD e he with hl | hno
  · exact Or.inl hl
  · refine Or.inr ⟨hno, ?_⟩
    have heq := card_sdiff_add_card_inter e D
    rw [hno,card_empty,add_zero] at heq
    exact (hs.trans he'.1).trans heq.ge

/-- Sharp for all lower endpoints up to h+1. -/
theorem core_boundary {k s r h : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hh : 2 ≤ h) (ha : s ≤ h+1) : CoreGood k s r h ↔ r < 2*(h+1) := by
  constructor
  · intro hg
    exact lt_of_not_ge fun hr => Companion.negative_succ hk hh hr (hg.to_sparse ha le_rfl)
  · intro hr
    exact core_positive hk hs hsr (by omega) (by omega)

end BollobasScott

namespace BollobasScott.Companion

theorem positive {k s r : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) (hsr : s ≤ r) (hr : r < 2*s) :
    Good k s r :=
  (core_positive (h := s-1) hk (by omega) hsr (by omega) (by omega)).to_sparse le_rfl (by omega)

/-- For fixed k and allowed edge sizes s through r, with vanishing relative
pair codegrees, every color can simultaneously attain its random internal
edge benchmark up to sublinear error exactly when r is below twice s. -/
theorem pair_boundary {k s r : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) (hsr : s ≤ r) :
    Good k s r ↔ r < 2*s := by
  constructor
  · exact fun h => lt_of_not_ge (fun hr => negative hk hs hr h)
  · exact positive hk hs hsr

/-- The last admissible rank and the first obstruction. -/
theorem boundary {k s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) :
    Good k s (2*s-1) ∧ ¬ Good k s (2*s) :=
  ⟨(pair_boundary hk hs (by omega : s ≤ 2*s-1)).mpr (by omega), negative hk hs le_rfl⟩

end BollobasScott.Companion

namespace BollobasScott
open Finset

/-- A core has at most (n+1)^a extensions by at most a new vertices.
The extra symbol records stopping before a vertices have been appended. -/
theorem extensions_bound {V : Type} [Fintype V] [DecidableEq V] (H : Hypergraph V)
    (a : ℕ) (T : Finset V) : (extensions H (a+1) T).card ≤ (Fintype.card V + 1)^a := by
  induction a generalizing T with
  | zero =>
    rw [pow_zero]
    have sub : extensions H 1 T ⊆ {T} := by
      intro e he
      obtain ⟨_,ht,hd⟩ := mem_filter.mp he
      have := card_le_card ht
      rw [card_sdiff_of_subset ht] at hd
      exact mem_singleton.mpr (eq_of_subset_of_card_le ht (by omega)).symm
    exact (card_le_card sub).trans (by simp)
  | succ a ih =>
    let F (v : Option V) := extensions H (a+1) (v.elim T fun w => insert w T)
    have sub : extensions H (a+1+1) T ⊆ univ.biUnion F := by
      intro e he
      obtain ⟨he,ht,hd⟩ := mem_filter.mp he
      by_cases hm : (e \ T).card < a+1
      · exact mem_biUnion.mpr ⟨none, mem_univ _, mem_filter.mpr ⟨he,ht,hm⟩⟩
      obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (e \ T).card)
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      have hsub : insert v T ⊆ e := insert_subset hv ht
      have hl : (e \ insert v T).card < a+1 := by
        rw [card_sdiff_of_subset hsub,card_insert_of_notMem hn]
        rw [card_sdiff_of_subset ht] at hd
        omega
      exact mem_biUnion.mpr ⟨some v,mem_univ _,mem_filter.mpr ⟨he,hsub,hl⟩⟩
    calc
      _ ≤ ∑ v : Option V, (F v).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _v : Option V, (Fintype.card V + 1)^a := sum_le_sum fun v _ => ih _
      _ = _ := by simp [pow_succ']

/-- In a simple hypergraph the only extension by fewer than one vertex
is the core itself. Hence the h=1 hypothesis is automatic. -/
theorem core_one_iff (k s r : ℕ) : CoreGood k s r 1 ↔ Good k s r := by
  constructor
  · intro g ε hε
    obtain ⟨δ,hδ,M,hg⟩ := g ε hε
    obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
    refine ⟨max M n, fun V _ _ H hm hs => hg V H ((le_max_left _ _).trans hm) hs ?_⟩
    intro T _
    have hc : (extensions H 1 T).card ≤ 1 := by simpa using extensions_bound H 0 T
    have hu : 1 ≤ δ * H.card := by
      rw [mul_comm]
      exact ((div_lt_iff₀ hδ).mp (hn.trans_le
        (Nat.cast_le.mpr ((le_max_right M n).trans hm)))).le
    exact le_trans (by exact_mod_cast hc) hu
  · intro g ε hε
    obtain ⟨M,hg⟩ := g ε hε
    exact ⟨1, one_pos, M, fun V _ _ H hm hs _ => hg V H hm hs⟩

/-- Mixed rank three for simple hypergraphs, including one-edges. This is the equal
probabilities case of Lin–Zeng Theorem 1.5 with sublinear error. -/
theorem positive_three {k : ℕ} (hk : 2 ≤ k) : Good k 1 3 := by
  exact (core_one_iff k 1 3).mp (core_positive hk le_rfl (by decide) le_rfl (by decide))

theorem positive_interval {k s r : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hr : r ≤ 3) :
    Good k s r := (positive_three hk).restrict hs hr

end BollobasScott

namespace BollobasScott
open Finset

theorem density_boundary {k s r a : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (ha : 1 ≤ a) (hsa : s ≤ a+2) : DenseGood k s r a ↔ r < 2*(a+2) := by
  constructor
  · intro g
    by_contra! hr
    obtain ⟨d,hd,bad⟩ := Companion.bad_family (b := a+1) hk (by omega) hr
    obtain ⟨δ,hδ,M,good⟩ := g d hd
    obtain ⟨V,_,_,H,hm,sz,_,hn,fail⟩ := bad δ hδ M
    exact fail (good V H hm (fun e he => by have := sz e he; omega) hn)
  · intro hr ε hε
    obtain ⟨δ,hδ,M,g⟩ := core_positive (h := a+1) hk hs hsr (by omega) (by omega) ε hε
    refine ⟨δ,hδ,M,fun V _ _ H hm sz hn => g V H hm sz (fun T _ => ?_)⟩
    exact le_trans (by exact_mod_cast extensions_bound H a T) hn

end BollobasScott
