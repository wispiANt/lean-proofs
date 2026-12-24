module

public import OddHulls.C.Path4
public import OddHulls.C.Thin
public import OddHulls.C.Seven

/-! `n = 4`. For `k ≤ 37` the checker computes its sines and constants itself and tries all triples of leaves. For `k ≥ 39` one estimate. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open Check
open EvenHulls.Triangle.Approx (approxDen approxNum ax ay)

/-! ### Finite part, `k ≤ 37` -/

/-- `10⁶ sin (i π/(4k))`, rounded down. -/
def sines (k : ℕ) : List ℕ := (List.range (k + 1)).map fun i => (1000000 * approxNum (ax i 31415926) (ay (2 * k)) (-3) / approxDen (ay (2 * k))).toNat
/-- `D G a` for the gain `G a` between leaves `2a` sides apart. -/
def gain (k : ℕ) (H : List ℕ) (Au Bl a : ℕ) : ℕ :=
  cond (Nat.ble (2 * a) k) (up k H (min (4 * a) (2 * k - 4 * a)) + 2 * (cond (Nat.beq (a % 2) 0) Au D) * up k H (2 * a) / D + 1 - 2 * Bl) 0
/-- `(k, X, digits of a word, a, b)`: `X` is above three leaves on a cell, and below the word if `k > 7`. -/
def four (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let k := r.1; let X := r.2.1; let Q := 2 * 10 ^ 18
  forceList force (sines k) fun H => force (D * D / dn k H (k - 2) + 1) fun Au => force (D * D / up k H (k - 2)) fun Al =>
  force ((Q * (Au * up k H (k - 1)) + Au ^ 2 * (H.getD 2 0 + 2) ^ 2 * (H.getD 4 0 + 2)) / (Q * D) + 1) fun Bu =>
  force ((Q * (Al * dn k H (k - 1)) + Al ^ 2 * H.getD 2 0 ^ 2 * H.getD 4 0) / (Q * D)) fun Bl =>
  force (Au ^ 2 * (H.getD 2 0 + 2) ^ 2 * (H.getD 4 0 + 2) / (Q * D) + 1) fun δ =>
  force (cond (Nat.beq (k % 4) 1) Bl (Al * dn k H (k - 1) / D - δ)) fun C =>
  force (cond (Nat.beq (k % 4) 1) (10 * H.getD 4 0 - 2 * δ) ((10 ^ 13 * H.getD 4 0 - 2 * (H.getD 2 0 + 2) * (H.getD 4 0 + 2) * Au) / 10 ^ 12)) fun Ξ =>
  waveCheck (2 * k) (k + 1) H && decide (5 ≤ k ∧ k % 2 = 1 ∧ ContactOk k H Au Bu Al Bl) &&
    (Nat.beq k 7 || Nat.ble 77700000 X && decide (LowOk k H Au Al Bl C Ξ δ) && words (mkL k H Al C Ξ δ) [(2, 0, X, r.2.2.1, r.2.2.2.1, r.2.2.2.2)]) &&
    forceList force ((List.range k).map (gain k H Au Bl)) fun G =>
      upto k fun a => upto k fun b => Nat.ble (6 * Bu + G.getD a 0 + G.getD b 0 + G.getD ((2 * k - a - b) % k) 0) X

theorem gain_ok {k : ℕ} {H : List ℕ} (hk : 5 ≤ k) (ho : Odd k) (hH : Half k H) {Au Bu Al Bl : ℕ} (h : ContactOk k H Au Bu Al Bl) {a : ℕ} (ha : a < k) :
    sin (2 * a * ang k) + same k a ≤ 2 * contactOne k + (gain k H Au Bl a : ℕ) / (D : ℕ) := by
  obtain ⟨b1, -, b3, -⟩ := contact_bounds hk hH h
  obtain ⟨w1, w2, w3, w4⟩ := contact_weights hk
  have ht := ang_pos hk; have hm := mul_ang hk; have hC := cos_ang_pos hk
  have haR : (a : ℝ) ≤ k := by exact_mod_cast ha.le
  have s0 : 0 ≤ sin (a * ang k) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith only [haR, ht, hm])
  unfold gain
  rcases Nat.lt_or_ge k (2 * a) with h2 | h2
  · rw [show Nat.ble (2 * a) k = false from Bool.eq_false_iff.2 fun h => absurd (Nat.le_of_ble_eq_true h) (by omega), Bool.cond_false, Nat.cast_zero, zero_div, add_zero]
    have h3 : (k : ℝ) ≤ 2 * a := by exact_mod_cast h2.le
    have s1 : sin (2 * a * ang k) ≤ 0 := by
      rw [← sin_sub_two_pi]; exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith only [haR, ht, hm]) (by nlinarith only [h3, ht, hm])
    have s2 : sin (a * ang k) ≤ co k := (le_abs_self _).trans (by exact_mod_cast abs_sin_le_co hk ho a)
    have s3 : (if a % 2 = 0 then 1 else cos (ang k)) * sin (a * ang k) ≤ co k := by
      split_ifs
      · linarith
      · exact (mul_le_of_le_one_left s0 (cos_le_one _)).trans s2
    unfold same; nlinarith only [s1, s3, w1, w3]
  · rw [Nat.ble_eq_true_of_le h2, Bool.cond_true]
    have u1 : sin (2 * a * ang k) * D ≤ up k H (min (4 * a) (2 * k - 4 * a)) := by
      rcases le_total (4 * a) k with h4 | h4
      · rw [min_eq_left (by omega), show 2 * (a : ℝ) * ang k = (4 * a : ℕ) * (ang k / 2) by push_cast; ring]; exact up_ok hH hk h4
      · rw [min_eq_right (by omega), ← sin_pi_sub, ← hm, show k * ang k - 2 * (a : ℝ) * ang k = (2 * k - 4 * a : ℕ) * (ang k / 2) by
          push_cast [Nat.cast_sub (show 4 * a ≤ 2 * k by omega)]; ring]; exact up_ok hH hk (by omega)
    have u2 : sin (a * ang k) * D ≤ up k H (2 * a) := by
      rw [show (a : ℝ) * ang k = (2 * a : ℕ) * (ang k / 2) by push_cast; ring]; exact up_ok hH hk h2
    set U := cond (Nat.beq (a % 2) 0) Au D with hU
    have u3 : 2 * rad k * (if a % 2 = 0 then 1 else cos (ang k)) * D ≤ U := by
      rw [hU]; split_ifs with h
      · rw [h, mul_one]; exact b1
      · rw [show a % 2 = 1 by omega, show 2 * rad k * cos (ang k) = 1 by unfold rad; field_simp, one_mul]; exact le_rfl
    have u4 := up_div (2 * U * up k H (2 * a)) (y := D) (by norm_num)
    have u5 : same k a * D ≤ (2 * U * up k H (2 * a) : ℕ) / (D : ℕ) := by
      rw [le_div_iff₀ D_pos]
      have := mul_le_mul u3 u2 (mul_nonneg s0 D_pos.le) (Nat.cast_nonneg _)
      unfold same; push_cast at this ⊢; linarith
    have u6 : ((up k H (min (4 * a) (2 * k - 4 * a)) + 2 * U * up k H (2 * a) / D + 1 : ℕ) : ℝ) ≤
        ((up k H (min (4 * a) (2 * k - 4 * a)) + 2 * U * up k H (2 * a) / D + 1 - 2 * Bl : ℕ) : ℝ) + (2 * Bl : ℕ) := by exact_mod_cast le_tsub_add
    rw [← sub_le_iff_le_add', le_div_iff₀ D_pos]
    push_cast at u6 u5 u4 u1 b3 ⊢
    linarith

def r4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(7, 79000000, 11, 7, 6), (9, 79410000, 21, 9, 8), (11, 79660000, 22, 11, 10),
  (13, 79390000, 22, 11, 12), (15, 78450000, 32, 13, 14), (17, 78510000, 32, 15, 14), (19, 78730000, 33, 17, 16), (21,
  78670000, 33, 17, 18), (23, 78340000, 43, 19, 20), (25, 78360000, 43, 21, 20), (27, 78490000, 44, 23, 22), (29,
  78470000, 44, 23, 24), (31, 78300000, 54, 25, 26), (33, 78310000, 54, 27, 26), (35, 78390000, 55, 29, 28), (37,
  78380000, 55, 29, 30)]
theorem f4 : r4.all four = true := by decide +kernel
/-- A bound below the value of the leaves is rejected. -/
example : four (9, 77900000, 21, 9, 8) = false := by decide +kernel

/-- The three facts used at `n = 4`: three leaves cost at most `X`, a two-sided path at most `X`, and some polygon reaches more. -/
structure Four (k : ℕ) (X : ℝ) : Prop where
  claw : ∃ (G : ℕ → ℝ) (V : ℝ), (∀ a, 0 ≤ G a) ∧ (∀ a < k, sin (2 * a * ang k) + same k a ≤ 2 * contactOne k + G a) ∧
    (∀ a < k, ∀ b < k, G a + G b + G ((2 * k - a - b) % k) ≤ V) ∧ 6 * contactOne k + V ≤ X
  path : ∃ E₁ E₂ : ℝ, (∀ d, RowLe k (2 * rad k) (contactOne k) 1 1 d E₁) ∧ (∀ d, RowLe k (2 * rad k) (contactOne k) 2 1 d E₂) ∧
    max (2 * E₁ + 2 * contactOne k) (E₂ + 3 * contactOne k) ≤ X
  low : ∃ Y, Reaches k 3 Y ∧ cell2 k + X < Y

/-- The targets used at `n = 4`. -/
structure GivenFour : Prop where
  unit : Given
  bipartite : Target.bipartite
  types : Target.contact_types
  degrees : Target.degrees

theorem Four.loses (g : GivenFour) {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) {X : ℝ} (h : Four k X) : Loses k 3 := fun P σ hA h1 => by
  obtain ⟨Y, hY, hX⟩ := h.low
  refine ⟨Y, lt_of_le_of_lt ?_ hX, hY⟩
  have : NeZero k := ⟨by omega⟩
  obtain ⟨w1, w2, w3, w4⟩ := contact_weights hk
  obtain ⟨u, v, e, M, x, p, a, b, ε, hT, H, S⟩ := unit_walk g.unit.tree g.unit.walk g.unit.contact g.unit.missing hk ho hA h1
  by_cases hb : Bipartite a b
  · obtain ⟨E₁, E₂, R₁, R₂, hE⟩ := h.path
    rcases S with ⟨l, one, h2, S⟩ | ⟨h2, -⟩
    · rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, contactNorm_eq] at S
      linarith [path_four hk ho w1 w2 w3 (h2.2 hb) S R₁ R₂]
    · exact absurd hb h2
  · obtain ⟨G, V, G0, hG, hV, hX⟩ := h.claw
    obtain ⟨c, hc⟩ : ∃ c, 3 ≤ (out u v e k c).card := by
      by_contra! hc
      exact hb (g.bipartite k 3 P σ u v e M x p a b ε hk ho hA hT H fun i => by have := hc i; omega)
    exact (OddHulls.C.claw g.types g.degrees hk ho hA hT H hc G0 hG hV).trans (by linarith)

/-- `cos t ≥ 1 - t²/2` and the size of `2r`. -/
theorem two_rad {k : ℕ} (hk : 5 ≤ k) {q β : ℝ} (hq : ang k ^ 2 ≤ q) (h : 1 ≤ β * (1 - q / 2)) (hβ : 0 ≤ β) : 1 ≤ 2 * rad k ∧ 2 * rad k ≤ β := by
  have hC := cos_ang_pos hk
  have h1 := one_sub_sq_div_two_le_cos (x := ang k)
  rw [show 2 * rad k = 1 / cos (ang k) by unfold rad; field_simp, le_div_iff₀ hC, div_le_iff₀ hC, one_mul]
  exact ⟨cos_le_one _, h.trans (mul_le_mul_of_nonneg_left (by linarith) hβ)⟩

/-- Paths for all `k ≥ 9`. -/
theorem path_nine {k : ℕ} (hk : 9 ≤ k) : ∃ E₁ E₂ : ℝ, (∀ d, RowLe k (2 * rad k) (contactOne k) 1 1 d E₁) ∧
    (∀ d, RowLe k (2 * rad k) (contactOne k) 2 1 d E₂) ∧ max (2 * E₁ + 2 * contactOne k) (E₂ + 3 * contactOne k) ≤ 777 / 100 := by
  have hk5 : 5 ≤ k := by omega
  obtain ⟨w1, w2, w3, w4⟩ := contact_weights hk5
  have hkR : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have t1 : ang k ≤ 34907 / 100000 := by nlinarith only [mul_ang hk5, EvenHulls.Triangle.Approx.pi_bounds.2, hkR, ang_pos hk5]
  obtain ⟨b1, b2⟩ := two_rad hk5 (q := 12185 / 100000) (β := 10649 / 10000) (by nlinarith only [t1, ang_pos hk5]) (by norm_num) (by norm_num)
  generalize 2 * rad k = β at *
  refine ⟨2712 / 1000, 4571 / 1000, row_len w4 w1 zero_le_one zero_le_one fun S C L hL h h2 => ?_,
    row_len w4 w1 zero_le_two zero_le_one fun S C L hL h h2 => ?_, max_le (by linarith) (by linarith)⟩
  · rw [mul_one, one_mul]
    exact pair_one w1 h (by linarith) (by linarith) (by nlinarith only [b1, b2])
  · have h3 := circle_le h (γ := 2 / 5 * β) (E := 10872 / 10000) (by norm_num) (by nlinarith only [b1, b2])
    have h4 : L ≤ (45 / 4 + 4 * C) / 5 := by nlinarith only [h2, sq_nonneg (L - 5 / 2)]
    have := mul_le_mul_of_nonneg_left h4 w1
    linarith

/-- `k ≥ 39`: three leaves by the largest value of one side. -/
theorem four_large (hu : Target.uniform) {k : ℕ} (hk : 39 ≤ k) (ho : Odd k) : Four k (7812 / 1000) := by
  have hk5 : 5 ≤ k := by omega
  obtain ⟨w1, w2, w3, w4⟩ := contact_weights hk5
  have hkR : (39 : ℝ) ≤ k := by exact_mod_cast hk
  have ht := ang_pos hk5
  have t1 : ang k ≤ 80554 / 1000000 := by nlinarith only [mul_ang hk5, EvenHulls.Triangle.Approx.pi_bounds.2, hkR, ht]
  have t2 : ang k ^ 2 ≤ 6489 / 1000000 := by nlinarith only [t1, ht]
  obtain ⟨b1, b2⟩ := two_rad hk5 (β := 1003256 / 1000000) t2 (by norm_num) (by norm_num)
  refine ⟨⟨fun _ => 260374 / 100000 - 2 * contactOne k, 3 * (260374 / 100000 - 2 * contactOne k), fun _ => by linarith, fun a ha => ?_,
    fun a _ b _ => by linarith, by linarith⟩, ?_, _, hu k 3 (by omega) ho le_rfl (by omega), ?_⟩
  · have s0 : 0 ≤ sin (a * ang k) := by
      have haR : (a : ℝ) ≤ k := by exact_mod_cast ha.le
      exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith only [haR, ht, mul_ang hk5])
    have w : (if a % 2 = 0 then 1 else cos (ang k)) ≤ 1 := by split_ifs; exacts [le_rfl, cos_le_one _]
    have h1 : same k a ≤ 2 * rad k * (2 * sin (a * ang k)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w s0) (by linarith : 0 ≤ 4 * rad k); unfold same; linarith
    have h2 := sin_sq_add_cos_sq (2 * a * ang k)
    have h3 : cos (2 * a * ang k) = 1 - 2 * sin (a * ang k) ^ 2 := by rw [mul_assoc, cos_two_mul, cos_sq']; ring
    generalize 2 * rad k = β at *
    have := pair_one (S := sin (2 * a * ang k)) (C := -cos (2 * a * ang k)) (L := 2 * sin (a * ang k)) (E := 260374 / 100000) w1 (by rw [neg_sq]; exact h2)
      (by rw [h3]; linarith) (by linarith) (by nlinarith only [b1, b2])
    linarith
  · obtain ⟨E₁, E₂, h1, h2, h3⟩ := path_nine (by omega : 9 ≤ k)
    exact ⟨E₁, E₂, h1, h2, h3.trans (by norm_num)⟩
  · have r1 := (near_ok (n := 4) (i := 1) (l := 382683) (by decide +kernel) (by norm_num) (by norm_num)).2
    have r2 := (near_ok (n := 4) (i := 3) (l := 923879) (by decide +kernel) (by norm_num) (by norm_num)).1
    set y := π / (2 * (((3 : ℕ) : ℝ) + 1)) with hy
    have ey : π / (2 * ((4 : ℕ) : ℝ)) = y := by rw [hy]; norm_num
    rw [ey, show ((3 : ℕ) : ℝ) * y = π / 2 - y by rw [hy]; push_cast; ring, sin_pi_div_two_sub] at r2
    rw [ey, Nat.cast_one, one_mul] at r1
    have y0 : 0 < sin y := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [hy]; push_cast; linarith [pi_pos])
    have hR : 2414202 / 1000000 ≤ cos y / sin y := by rw [le_div_iff₀ y0]; push_cast at r1 r2; linarith
    have hc := cell_le (by omega : 31 ≤ k)
    unfold lowerUniform; dsimp only
    rw [← hy]
    generalize cos y / sin y = R at *
    generalize ang k = t at *
    have t3 : t ^ 3 ≤ 523 / 1000000 := by nlinarith only [mul_le_mul t2 t1 ht.le (by norm_num)]
    have g1 := mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ 2 - 2 / 3 * t ^ 2)
    push_cast; linarith

end OddHulls.C
