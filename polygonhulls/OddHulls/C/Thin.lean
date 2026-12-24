module

public import OddHulls.C.Range

/-! `k ≥ 31`, `5 ≤ n ≤ 19`, all `k` at once: the vectors of the edges are scaled into the polygon of `k = 31`, and `Target.uniform` is
smallest at `k = 31`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open EvenHulls (det dot gapAtom gapCross)
open Check
open EvenHulls.Triangle.Approx (approxDen approxNum ax ay approx_check wave)

def H31 : List ℕ := [0, 25332, 50648, 75932, 101168, 126338, 151427, 176419, 201298, 226047, 250652, 275095, 299362,
  323437, 347304, 370949, 394355, 417508, 440393, 462996, 485301, 507295, 528963, 550292, 571267, 591876, 612105,
  631941, 651372, 670384, 688966, 707106]
def c31 : Cst := ⟨31, 10041950, 10041950, 10041950, 6395789, 3180448, 15721682, 1011680, 98338368, 9987166, [23,
  1011706, 2013012, 2993657, 3943575, 4853036, 5712695, 6513742, 7247937, 7907771, 8486455, 8978056, 9377527, 9680775,
  9884687, 9987166, 9987166, 9884687, 9680775, 9377527, 8978056, 8486455, 7907771, 7247937, 6513742, 5712695, 4853036,
  3943575, 2993657, 2013012, 1011706], [10000000, 9987166, 9948696, 9884687, 9795301, 9680775, 9541398, 9377527,
  9189583, 8978056, 8743472, 8486455, 8207648, 7907771, 7587599, 7247937, 6889683, 6513742, 6121081, 5712695, 5289659,
  4853036, 4403963, 3943575, 3473081, 2993657, 2506550, 2013012, 1514291, 1011706, 506518, 23, 506518, 1011706,
  1514291, 2013012, 2506550, 2993657, 3473081, 3943575, 4403963, 4853036, 5289659, 5712695, 6121081, 6513742, 6889683,
  7247937, 7587599, 7907771, 8207648, 8486455, 8743472, 8978056, 9189583, 9377527, 9541398, 9680775, 9795301, 9884687,
  9948696, 9987166]⟩
/-- `(n - 2, exact or not, bound, 10⁶ cos (π/(2n)), 10⁶ sin (π/(2n)))`, each at most 2 below. -/
def r31 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(3, 1, 114075580, 951056, 309016), (4, 1, 157510822, 965925, 258818), (5, 0,
  208884340, 974927, 222520), (6, 0, 264873009, 980784, 195090), (7, 0, 324734130, 984807, 173647), (8, 0, 390995737,
  987688, 156434), (9, 0, 464337390, 989821, 142314), (10, 0, 543907987, 991444, 130525), (11, 0, 629280120, 992708,
  120536), (12, 0, 720492441, 993711, 111964), (13, 0, 818625588, 994521, 104528), (14, 0, 923468251, 995184, 98016),
  (15, 0, 1034176456, 995733, 92268), (16, 0, 1151189207, 996194, 87155), (17, 0, 1274506514, 996584, 82579)]
theorem i31 : items c31 6 4 [0, 1, 2, 3, 4, 5, 6] (r31.map fun r => (r.1, r.2.1, r.2.2.1)) = true := by decide +kernel

/-- `l ≤ 10⁶ sin (i π/(2n)) ≤ l + 2`. -/
def near (n i l : ℕ) : Bool :=
  let d := approxDen (ay n)
  decide ((l : ℤ) * d ≤ 1000000 * approxNum (ax i 31415926) (ay n) (-3)) &&
    decide (1000000 * approxNum (ax i 31415927) (ay n) 3 ≤ ((l : ℤ) + 2) * d)
theorem near_ok {n i l : ℕ} (h : near n i l = true) (hn : 0 < n) (hi : i * (3.1415927 / (2 * n : ℝ)) ≤ 1.5) :
    (l : ℝ) ≤ 1000000 * sin (i * (π / (2 * n))) ∧ 1000000 * sin (i * (π / (2 * n))) ≤ l + 2 := by
  unfold near at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := approx_check hn hi h.1 h.2
  unfold wave EvenHulls.alpha at h2
  push_cast at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- The value of the words for `t = π/31` is above the bound `X`. -/
def uniOk (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let q := r.1; let n := q + 2; let X := r.2.2.1; let a := r.2.2.2.1; let b := r.2.2.2.2 + 2
  decide (3 ≤ q ∧ q ≤ 17 ∧ X * b * 10 ^ 10 + (55100000 * b + 676534 * ((q + 1) * q) * b) * 9974320 <
    ((q + 1) * 10 ^ 10 * b + (4974320000 * n + 34230000) * a) * 9974320) &&
  near n (q + 1) a && near n 1 r.2.2.2.2

theorem ang31 {k : ℕ} (hk : 31 ≤ k) : ang k ≤ ang 31 ∧ ang 31 ≤ 101342 / 1000000 := by
  have hk0 : (31 : ℝ) ≤ k := by exact_mod_cast hk
  have := EvenHulls.Triangle.Approx.pi_bounds.2
  constructor
  · unfold ang; push_cast; exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) hk0
  · unfold ang; push_cast; rw [div_le_iff₀ (by norm_num)]; linarith

theorem cell_le {k : ℕ} (hk : 31 ≤ k) : cell2 k ≤ π / 2 + 551 / 100000 := by
  have hk5 : 5 ≤ k := by omega
  have t0 := ang_pos hk5
  have t1 := (ang31 hk).1.trans (ang31 hk).2
  have kt : k * ang k = π := mul_ang hk5
  have hC := cos_ang_pos hk5
  have hπ := EvenHulls.Triangle.Approx.pi_bounds.2
  have h1 := (abs_le.1 (sin_bound (x := ang k) (by rw [abs_of_pos t0]; linarith))).2
  rw [abs_of_pos t0] at h1
  have h2 := one_sub_sq_div_two_le_cos (x := ang k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold cell2
  rw [tan_eq_sin_div_cos]
  generalize cos (ang k) = C at *
  generalize sin (ang k) = S at *
  generalize ang k = t at *
  have t2 : t ^ 2 ≤ 1027021 / 100000000 := by nlinarith only [t0, t1]
  have h3 : S ≤ t * (1003507 / 1000000 * C) := by
    have h4 : 1 - t ^ 2 / 6 + t ^ 4 / 100 ≤ 1003507 / 1000000 * (1 - t ^ 2 / 2) := by
      have : t ^ 4 ≤ 1027021 / 100000000 * t ^ 2 := by
        rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring]; exact mul_le_mul_of_nonneg_right t2 (sq_nonneg t)
      linarith
    have := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) t0.le
    refine le_trans ?_ this
    linarith
  rw [mul_div_assoc', div_le_iff₀ hC]
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ k / 2)
  have h6 : (k : ℝ) / 2 * (t * (1003507 / 1000000 * C)) = π / 2 * (1003507 / 1000000) * C := by rw [← kt]; ring
  rw [h6] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hC.le)

/-- The words for `n ≤ 19` cells, at the largest angle. -/
theorem uni_lower {k : ℕ} (hk : 31 ≤ k) {r : ℕ × ℕ × ℕ × ℕ × ℕ} (h : uniOk r = true) :
    cell2 k + (r.2.2.1 : ℝ) / 9974320 < lowerUniform (ang k) (r.1 + 1) := by
  obtain ⟨q, e, X, a, b⟩ := r
  unfold uniOk at h
  dsimp only at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h3, h17, h1⟩, ha⟩, hb⟩ := h
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast h3
  have hq' : (q : ℝ) ≤ 17 := by exact_mod_cast h17
  have t0 := ang_pos (k := k) (by omega)
  have t1 := (ang31 hk).1.trans (ang31 hk).2
  have hc := cell_le hk
  have w1 := (near_ok ha (by omega) (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; push_cast; linarith)).1
  have w2 := (near_ok hb (by omega) (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; push_cast; linarith)).2
  have hn : (0 : ℝ) < q + 2 := by positivity
  set y := π / (2 * ((q + 1 : ℕ) + 1 : ℝ)) with hy
  have ey : π / (2 * ((q + 2 : ℕ) : ℝ)) = y := by
    rw [hy, show 2 * ((q + 1 : ℕ) + 1 : ℝ) = 2 * ((q + 2 : ℕ) : ℝ) by push_cast; ring]
  have e1 : ((q + 1 : ℕ) : ℝ) * (π / (2 * ((q + 2 : ℕ) : ℝ))) = π / 2 - y := by rw [hy]; push_cast; field_simp; ring
  rw [e1, sin_pi_div_two_sub] at w1
  rw [ey, Nat.cast_one, one_mul] at w2
  have y0 : 0 < y := by positivity
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi y0 (by
    rw [hy, div_lt_iff₀ (by positivity)]; push_cast; nlinarith [pi_pos])
  have hR : (a : ℝ) / (b + 2) ≤ cos y / sin y := by
    rw [div_le_div_iff₀ (by positivity) hs]
    have := mul_le_mul w1 w2 (by positivity) ((Nat.cast_nonneg a).trans w1)
    linarith
  -- the smallest value in `t`
  have h2 : (X : ℝ) * (b + 2) * 10 ^ 10 + (55100000 * (b + 2) + 676534 * ((q + 1) * q) * (b + 2)) * 9974320 <
    ((q + 1) * 10 ^ 10 * (b + 2) + (4974320000 * (q + 2) + 34230000) * a) * 9974320 := by exact_mod_cast h1
  have h4 : (X : ℝ) / 9974320 + 551 / 100000 + 676534 / 10 ^ 10 * ((q + 1) * q) <
      q + 1 + (497432 / 1000000 * (q + 2) + 3423 / 1000000) * (a / (b + 2)) := by
    have e2 : q + 1 + (497432 / 1000000 * (q + 2) + 3423 / 1000000) * (a / (b + 2)) - ((X : ℝ) / 9974320 + 551 / 100000 + 676534 / 10 ^ 10 * ((q + 1) * q)) =
      (((q + 1) * 10 ^ 10 * (b + 2) + (4974320000 * (q + 2) + 34230000) * a) * 9974320 -
        ((X : ℝ) * (b + 2) * 10 ^ 10 + (55100000 * (b + 2) + 676534 * ((q + 1) * q) * (b + 2)) * 9974320)) / (9974320 * 10 ^ 10 * (b + 2)) := by
      field_simp; ring
    have e3 : 0 < (((q + 1) * 10 ^ 10 * (b + 2) + (4974320000 * (q + 2) + 34230000) * a) * 9974320 -
        ((X : ℝ) * (b + 2) * 10 ^ 10 + (55100000 * (b + 2) + 676534 * ((q + 1) * q) * (b + 2)) * 9974320)) / (9974320 * 10 ^ 10 * (b + 2)) :=
      div_pos (by linarith) (by positivity)
    linarith
  unfold lowerUniform
  dsimp only
  rw [← hy]
  generalize cos y / sin y = R at *
  generalize ang k = t at *
  have R0 : 0 ≤ R := le_trans (by positivity) hR
  have t2 : t ^ 2 ≤ 1027021 / 100000000 := by nlinarith only [t0, t1]
  have t3 : t ^ 3 ≤ 104081 / 100000000 := by nlinarith only [t2, t0, t1, mul_le_mul t2 t1 t0.le (by norm_num)]
  have g1 : (497432 / 1000000 * (q + 2) + 3423 / 1000000) * (a / (b + 2)) ≤ ((q + 2) / 2 - t ^ 2 * ((q + 2) / 4 - 1 / 3)) * R := by
    refine mul_le_mul ?_ hR (by positivity) ?_
    · have := mul_le_mul_of_nonneg_right t2 (by linarith : (0 : ℝ) ≤ (q + 2) / 4 - 1 / 3); linarith
    · have := mul_le_mul_of_nonneg_right t2 (by linarith : (0 : ℝ) ≤ (q + 2) / 4 - 1 / 3); linarith
  have g2 := mul_le_mul_of_nonneg_right t3 (by positivity : (0 : ℝ) ≤ (q + 1) * q)
  have g3 : (0 : ℝ) ≤ (q + 1) * q := by positivity
  push_cast
  linarith

/-- Contact bound and transfer on 31 lines, for every `k ≥ 31`. -/
theorem thin_star (g : Given) {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} (hk : 31 ≤ k) (ho : Odd k)
    (hA : Animal k P σ) (h1 : ¬ OneSided k P σ) {A : ℝ} (A0 : 0 ≤ A) (hA' : 2 * rad 31 * co 31 ≤ A * cos (ang 31 / 4)) :
    let X := co 31 ^ 2 * (hull2 k P σ - cell2 k)
    (∃ (l : ℤ) (one : Prop), Star 31 0 (wnorm 31 A A) (AddSubgroup.zmultiples 1) ((m : ℝ) - 1) 0 (ray 31 0 l) one X) ∨
      Triangle 31 0 (wnorm 31 A A) (AddSubgroup.zmultiples 1) m X := by
  intro X
  have hk5 : 5 ≤ k := by omega
  have h5 : 5 ≤ 31 := by norm_num
  have hc := co_pos h5
  obtain ⟨u, v, h, hT⟩ := g.tree k m P σ hk5 ho hA
  obtain ⟨M, x, p, a, b, ε, H⟩ := g.walk k m P σ u v h hk5 ho hA hT
  set w := fun e => ε e • (P (v e) - P (u e)) with hw
  have norm_le : ∀ z, co 31 * contactNorm k z ≤ wnorm 31 A A z := fun z => by
    obtain ⟨w1, w2, w3, w4⟩ := contact_weights hk5
    have r1 : 2 * rad k ≤ 2 * rad 31 := by
      have : cos (ang 31) ≤ cos (ang k) := cos_le_cos_of_nonneg_of_le_pi (ang_pos hk5).le (by linarith [ang_le h5, pi_pos]) (ang31 hk).1
      unfold rad
      have := one_div_le_one_div_of_le (cos_ang_pos h5) this
      rw [show 2 * (1 / (2 * cos (ang k))) = 1 / cos (ang k) by have := (cos_ang_pos hk5).ne'; field_simp,
        show 2 * (1 / (2 * cos (ang 31))) = 1 / cos (ang 31) by have := (cos_ang_pos h5).ne'; field_simp]
      exact this
    have n1 : contactNorm k z ≤ 2 * rad 31 * len z := (wnorm_le_len hk5 w2 w4 z).trans (mul_le_mul_of_nonneg_right r1 (len_nonneg z))
    obtain ⟨ρ, θ, hρ, rfl⟩ := polar z
    have lz : len (ρ • unit θ) = ρ := by rw [len_smul, len_unit, mul_one, abs_of_nonneg hρ]
    rw [lz] at n1
    have a0 : 0 < ang 31 / 2 := by have := ang_pos h5; linarith
    have hr := abs_sub_round (θ / (ang 31 / 2))
    set y := round (θ / (ang 31 / 2))
    have hr' : |θ - y * (ang 31 / 2)| ≤ ang 31 / 4 := by
      have : θ - y * (ang 31 / 2) = (θ / (ang 31 / 2) - y) * (ang 31 / 2) := by rw [sub_mul, div_mul_cancel₀ _ a0.ne']
      rw [this, abs_mul, abs_of_pos a0]
      have := mul_le_mul_of_nonneg_right hr a0.le; linarith
    have hc2 : cos (ang 31 / 4) ≤ cos (θ - y * (ang 31 / 2)) := by
      rw [← cos_abs (θ - _)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [ang_le h5, pi_pos]) hr'
    have low := le_wnorm (A := A) (B := A) h5 (ρ • unit θ) y
    have e1 : wt A A y = A := by unfold wt; split_ifs <;> rfl
    have e2 : dot (ρ • unit θ) (unit (y * (ang 31 / 2))) = ρ * cos (θ - y * (ang 31 / 2)) := by
      rw [dot_smul_left]; simp only [dot, unit]; rw [cos_sub]
    rw [e1, e2] at low
    calc co 31 * contactNorm k (ρ • unit θ) ≤ co 31 * (2 * rad 31 * ρ) := mul_le_mul_of_nonneg_left n1 hc.le
      _ = (2 * rad 31 * co 31) * ρ := by ring
      _ ≤ (A * cos (ang 31 / 4)) * ρ := mul_le_mul_of_nonneg_right hA' hρ
      _ ≤ A * cos (θ - y * (ang 31 / 2)) * ρ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 A0) hρ
      _ ≤ _ := le_trans (le_of_eq (by ring)) low
  have hN := gauge_wnorm (A := A) (B := A) h5
  have scale : ∀ i, total a b (fun e => co 31 • w e) i = co 31 • total a b w i := fun i => by
    simp only [total, gapAtom_smul, Finset.smul_sum]
  have hX : X ≤ phi M (wnorm 31 A A) (total a b fun e => co 31 • w e) := by
    have := g.contact k (m + 1) P σ M x p hk5 ho hA H.corners
    rw [phi_congr fun g hg => H.sum P g hg] at this
    have h2 : X ≤ co 31 ^ 2 * phi M (contactNorm k) (total a b w) := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 this) (sq_nonneg _)
    refine h2.trans ?_
    rw [phi_congr fun i _ => scale i]
    unfold phi
    rw [show (fun i => co 31 • total a b w i) = fun i => co 31 • (total a b w) i from rfl, gapCross_smul_left, gapCross_smul_right,
      mul_add, Finset.mul_sum, ← mul_assoc, ← pow_two]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
    rw [hN.2, abs_of_pos hc, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_le _) hc.le
  have hedge : ∀ e, InPoly 31 0 1 (co 31 • w e) := fun e j => by
    rw [dot_smul_left]
    refine mul_le_mul_of_nonneg_left ((dot_le_len _ _).trans (le_of_eq ?_)) hc.le
    simp only [hw]
    rw [len_smul, (hT.step e).2.2, add_sub_cancel_left, len_unit, mul_one]
    rcases H.signs e with h | h <;> rw [h] <;> norm_num
  rcases whole_star g.missing hk5 ho hA hT H h1 h5 (by decide) hN hedge hX with ⟨l, o, -, S⟩ | ⟨-, T⟩
  · exact .inl ⟨l, o, S⟩
  · exact .inr T

theorem u31 : r31.all uniOk = true := by decide +kernel

theorem loses_thin (g : Given) (hu : Target.uniform) {k : ℕ} (hk : 31 ≤ k) (ho : Odd k) : ∀ r ∈ r31, Loses k (r.1 + 1) := fun r hr P σ hA h1 => by
  have h5 : 5 ≤ 31 := by norm_num
  have hr1 : r.1 ≤ 17 ∧ (r.2.1 = 0 ∨ r.1 + 1 ≤ 6) := by
    have : (r31.all fun r => r.1 ≤ 17 ∧ (r.2.1 = 0 ∨ r.1 + 1 ≤ 6)) = true := by decide +kernel
    simpa using List.all_eq_true.1 this r hr
  refine ⟨_, lt_of_le_of_lt ?_ (uni_lower hk (List.all_eq_true.1 u31 r hr)), hu k (r.1 + 1) hk ho (by
    have : (r31.all fun r => 3 ≤ r.1 + 1) = true := by decide +kernel
    simpa using List.all_eq_true.1 this r hr) (by omega)⟩
  have hH : Half 31 H31 := half_ok h5 (by decide +kernel)
  have t1 := ang31 le_rfl
  have t0 := ang_pos h5
  have s1 : si 31 ≤ ang 31 / 2 := (sin_lt (by linarith)).le
  have s0 := si_pos h5; have hc := co_pos h5
  have s2 : si 31 ^ 2 ≤ 256756 / 100000000 := by nlinarith only [s0, s1, t1.2]
  have c2 : 997432 / 1000000 ≤ co 31 ^ 2 := by linarith [si_co (k := 31)]
  set A : ℝ := (10041950 : ℕ) / (D : ℕ) with hA0
  have A0 : 0 ≤ A := by positivity
  have hAD : A * D = (10041950 : ℕ) := by rw [hA0]; exact div_mul_cancel₀ _ D_pos.ne'
  have ok : c31.Ok A A := by
    have : mk 31 H31 10041950 10041950 10041950 = c31 := by decide +kernel
    rw [← this]
    exact mk_ok h5 (by decide) hH (by unfold Pos; decide +kernel) A0 A0 (mul_le_of_le_one_right A0 (cos_le_one _)) le_rfl hAD.le hAD.le hAD.ge
  have hA' : 2 * rad 31 * co 31 ≤ A * cos (ang 31 / 4) := by
    have c4 : 1 - (ang 31 / 4) ^ 2 / 2 ≤ cos (ang 31 / 4) := one_sub_sq_div_two_le_cos
    have c5 : 999679 / 1000000 ≤ cos (ang 31 / 4) := by nlinarith only [c4, t0, t1.2]
    have hC : cos (ang 31) = 2 * co 31 ^ 2 - 1 := by rw [show ang 31 = 2 * (ang 31 / 2) by ring, cos_two_mul]; rfl
    have c1 : co 31 ≤ 1 := cos_le_one _
    have e : 2 * rad 31 * co 31 = co 31 / cos (ang 31) := by unfold rad; have := (cos_ang_pos h5).ne'; field_simp
    rw [e, div_le_iff₀ (cos_ang_pos h5), hC]
    have A1 : A = 10041950 / 10000000 := by rw [hA0]; norm_num
    have : 1003872 / 1000000 ≤ A * cos (ang 31 / 4) := by rw [A1]; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by linarith))
    nlinarith only [c2, c1, hc]
  have h1' := i31
  have hf : ∀ (x : ℕ) (f : ℕ → Bool), force x f = f x := fun x f => force_eq x f
  rw [items, forceList_eq (forceList_eq (forceList_eq hf)), List.all_eq_true] at h1'
  have it := item_ok (h1' _ (List.mem_map_of_mem hr))
  have key : co 31 ^ 2 * (hull2 k P σ - cell2 k) * D ≤ r.2.2.1 := by
    rcases thin_star g hk ho hA h1 A0 hA' with ⟨l, one, S⟩ | T
    · rw [show (((r.1 + 1 : ℕ) : ℝ) - 1) = r.1 by push_cast; ring] at S
      exact item_star (c := c31) ok (by norm_num) (fun h0 => hr1.2.resolve_left h0) it S
    · rw [show ((r.1 + 1 : ℕ) : ℝ) = r.1 + 1 by push_cast; ring] at T
      exact item_triangle (c := c31) ok (fun h0 => hr1.2.resolve_left h0) it T
  rcases le_total (hull2 k P σ - cell2 k) 0 with h0 | h0
  · have : (0 : ℝ) ≤ r.2.2.1 / 9974320 := by positivity
    linarith
  · have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c2 h0) D_pos.le
    have : hull2 k P σ - cell2 k ≤ r.2.2.1 / 9974320 := by
      rw [le_div_iff₀ (by norm_num)]
      push_cast at h2 key; linarith
    linarith

theorem loses_31 (g : Given) (hu : Target.uniform) {k m : ℕ} (hk : 31 ≤ k) (ho : Odd k) (h4 : 4 ≤ m) (h18 : m ≤ 18) : Loses k m := by
  have h : (List.range 15).all (fun i => r31.any fun r => r.1 == i + 3) = true := by decide +kernel
  have := List.all_eq_true.1 h (m - 4) (List.mem_range.2 (by omega))
  obtain ⟨r, hr, e⟩ := List.any_eq_true.1 this
  have e := eq_of_beq e
  have := loses_thin g hu hk ho r hr
  rwa [show r.1 + 1 = m by omega] at this

end OddHulls.C
