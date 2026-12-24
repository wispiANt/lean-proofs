module

public import OddHulls.A.Turning
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The disc bound. A corner vector `w` contributes the integral of `Re (w² e(-2ν))` over its normal cone. This is at
most the integral of the envelope over all admissible directions. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set intervalIntegral
open Chains (ang rad ang_facts)
open EvenHulls (det dot gapCross)

/-! ### Envelope of the cosines `cos (j a - x)` -/

def env (a x : ℝ) : ℝ := cos (a * (Int.fract (x / a + 1 / 2) - 1 / 2))

theorem cos_shift {N : ℕ} {a y : ℝ} (hN : 0 < N) (ha : N * a = 2 * π) (hy : |y| ≤ a / 2) (n : ℤ) :
    cos (y + n * a) ≤ cos y := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := pi_pos
  have ha0 : 0 < a := by by_contra! h; nlinarith
  have hz : (0 : ℤ) < N := by omega
  have m0 := Int.emod_nonneg n hz.ne'
  have m1 := Int.emod_lt_of_pos n hz
  have e : y + n * a = y + (n % N : ℤ) * a + (n / N : ℤ) * (2 * π) := by
    have : (n : ℝ) = (n % N : ℤ) + N * (n / N : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv n N).symm
    rw [this]; linear_combination ((n / N : ℤ) : ℝ) * ha
  rw [e, cos_add_int_mul_two_pi]
  rcases m0.eq_or_lt with h | h
  · rw [← h]; simp
  · have a1 : (1 : ℝ) ≤ (n % N : ℤ) := by exact_mod_cast h
    have a2 : ((n % N : ℤ) : ℝ) ≤ N - 1 := by
      have : n % (N : ℤ) ≤ N - 1 := by omega
      exact_mod_cast this
    set l : ℝ := ((n % N : ℤ) : ℝ)
    rw [abs_le] at hy
    have b1 : a ≤ l * a := le_mul_of_one_le_left ha0.le a1
    have b2 : l * a ≤ 2 * π - a := by nlinarith
    have h1 : 0 ≤ sin (y + l * a / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h2 : 0 ≤ sin (l * a / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← sub_nonneg, cos_sub_cos, show (y + (y + l * a)) / 2 = y + l * a / 2 by ring,
      show (y - (y + l * a)) / 2 = -(l * a / 2) by ring, sin_neg]
    nlinarith [mul_nonneg h1 h2]

theorem env_arg {a : ℝ} (ha : 0 < a) (x : ℝ) : |a * (Int.fract (x / a + 1 / 2) - 1 / 2)| ≤ a / 2 := by
  have h0 := Int.fract_nonneg (x / a + 1 / 2)
  have h1 := Int.fract_lt_one (x / a + 1 / 2)
  rw [abs_mul, abs_of_pos ha]
  have : |Int.fract (x / a + 1 / 2) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

theorem env_ge {N : ℕ} {a : ℝ} (hN : 0 < N) (ha : N * a = 2 * π) (j : ℤ) (x : ℝ) : cos (j * a - x) ≤ env a x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : 0 < a := by by_contra! h; nlinarith [pi_pos]
  refine le_trans (le_of_eq ?_) (cos_shift hN ha (env_arg ha0 x) (⌊x / a + 1 / 2⌋ - j))
  rw [← cos_neg]; congr 1
  have := Int.self_sub_floor (x / a + 1 / 2)
  rw [← this]; push_cast; field_simp; ring

theorem env_nonneg {a : ℝ} (ha : 0 < a) (ha' : a ≤ π) (x : ℝ) : 0 ≤ env a x := by
  have := abs_le.mp (env_arg ha x)
  exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

theorem env_int (a u v : ℝ) : IntervalIntegrable (fun s => env a (2 * s)) volume u v := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact measurable_cos.comp (measurable_const.mul ((measurable_fract.comp (by fun_prop)).sub measurable_const))
  · exact Filter.Eventually.of_forall fun s => by simpa [env] using abs_cos_le_one _

/-- The envelope over a full turn. -/
theorem env_total {N : ℕ} {a : ℝ} (hN : 0 < N) (ha : N * a = 2 * π) (u : ℝ) :
    ∫ s in u..u + 2 * π, env a (2 * s) = 2 * N * sin (a / 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : 0 < a := by by_contra! h; nlinarith [pi_pos]
  have per : Function.Periodic (fun s => env a (2 * s)) (a / 2) := fun s => by
    simp only [env]
    rw [show 2 * (s + a / 2) / a + 1 / 2 = 2 * s / a + 1 / 2 + 1 by field_simp; ring, Int.fract_add_one]
  have h1 := per.intervalIntegral_add_zsmul_eq (2 * N) u (env_int a)
  rw [show ((2 * N : ℤ) • (a / 2) : ℝ) = 2 * π by simp; linarith] at h1
  rw [h1, per.intervalIntegral_add_eq u (-(a / 4)), show -(a / 4) + a / 2 = a / 4 by ring]
  have h2 : ∫ s in (-(a / 4))..(a / 4), env a (2 * s) = ∫ s in (-(a / 4))..(a / 4), cos (2 * s) := by
    refine integral_congr_Ioo_of_le (by linarith) fun s hs => ?_
    simp only [env]
    rw [Int.fract_eq_self.mpr]
    · congr 1; field_simp; ring
    · have e : 2 * s / a + 1 / 2 = (2 * s + a / 2) / a := by field_simp
      rw [e]
      exact ⟨div_nonneg (by linarith [hs.1]) ha0.le, (div_lt_one ha0).mpr (by linarith [hs.2])⟩
  rw [h2, integral_comp_mul_left (fun x => cos x) two_ne_zero, integral_cos,
    show 2 * -(a / 4) = -(a / 2) by ring, show 2 * (a / 4) = a / 2 by ring, sin_neg]
  simp only [zsmul_eq_mul, smul_eq_mul]; push_cast; ring

theorem env_bound {N : ℕ} {a : ℝ} (hN : 0 < N) (ha : N * a = 2 * π) (j : ℤ) {u v : ℝ} (h : u ≤ v) :
    (sin (j * a - 2 * u) - sin (j * a - 2 * v)) / 2 ≤ ∫ s in u..v, env a (2 * s) := by
  have e : ∫ s in u..v, cos (j * a - 2 * s) = (sin (j * a - 2 * u) - sin (j * a - 2 * v)) / 2 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun s => -(sin (j * a - 2 * s) / 2)) (fun s _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · have h1 : HasDerivAt (fun s : ℝ => j * a - 2 * s) (-2) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub (j * a)
      convert ((h1.sin).div_const 2).neg using 1; ring
  rw [← e]
  exact integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _) (env_int a u v)
    fun s _ => env_ge hN ha j (2 * s)

/-! ### Corner vectors -/

/-- Product of the coordinates of `w` in the frame of the normal `ν`. -/
def fr (ν : ℝ) (w : Point) : ℝ := dot (unit ν) w * dot (unit (ν + π / 2)) w

theorem fr_smul (ν r δ A B : ℝ) : fr ν (r • unit A + δ • unit B) =
    r ^ 2 * (sin (2 * A - 2 * ν) / 2) + δ ^ 2 * (sin (2 * B - 2 * ν) / 2) + 2 * r * δ * (sin (A + B - 2 * ν) / 2) := by
  have e1 : dot (unit ν) (r • unit A + δ • unit B) = r * cos (A - ν) + δ * cos (B - ν) := by
    simp only [dot, unit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_sub]; ring
  have e2 : dot (unit (ν + π / 2)) (r • unit A + δ • unit B) = r * sin (A - ν) + δ * sin (B - ν) := by
    simp only [dot, unit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_sub,
      cos_add_pi_div_two, sin_add_pi_div_two]; ring
  rw [fr, e1, e2, show 2 * A - 2 * ν = 2 * (A - ν) by ring, show 2 * B - 2 * ν = 2 * (B - ν) by ring,
    show A + B - 2 * ν = (A - ν) + (B - ν) by ring, sin_two_mul, sin_two_mul, sin_add]
  ring

/-- The change of `fr` over a normal cone, for `w = r e(pt)` or `w = r e(pt) - δ e(bt)`. -/
theorem fr_change {k : ℕ} (hk : 5 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) (p : ℤ) {Y : Point}
    (hY : GridNode k δ 0 Y) {u v : ℝ} (h : u ≤ v) :
    fr u (rad k • unit (p * ang k) - Y) - fr v (rad k • unit (p * ang k) - Y) ≤
      (rad k ^ 2 + δ ^ 2) * (∫ s in u..v, env (2 * ang k) (2 * s)) + 2 * rad k * δ * ∫ s in u..v, env (ang k) (2 * s) := by
  obtain ⟨h0, h1, _, _, _, _, _, hr, _⟩ := ang_facts hk
  have hka := Chains.k_ang hk
  have hpi := pi_pos
  have N1 : (k : ℝ) * (2 * ang k) = 2 * π := by linarith
  have N2 : ((2 * k : ℕ) : ℝ) * ang k = 2 * π := by push_cast; linarith
  have n1 : 0 ≤ ∫ s in u..v, env (2 * ang k) (2 * s) :=
    integral_nonneg h fun s _ => env_nonneg (by linarith) (by linarith) _
  have n2 : 0 ≤ ∫ s in u..v, env (ang k) (2 * s) := integral_nonneg h fun s _ => env_nonneg h0 (by linarith) _
  have b1 := env_bound (by omega) N1 p h
  have e1 : (p : ℝ) * (2 * ang k) = 2 * (p * ang k) := by ring
  rw [e1] at b1
  have hr2 := sq_nonneg (rad k)
  have hd2 := sq_nonneg δ
  have hrd : 0 ≤ 2 * rad k * δ := by positivity
  rcases hY with rfl | ⟨b, rfl⟩
  · have f1 : ∀ ν, fr ν (rad k • unit (p * ang k)) = rad k ^ 2 * (sin (2 * (p * ang k) - 2 * ν) / 2) := fun ν => by
      simpa using fr_smul ν (rad k) 0 (p * ang k) 0
    rw [sub_zero, f1, f1]
    nlinarith [mul_le_mul_of_nonneg_left b1 hr2, mul_nonneg hd2 n1, mul_nonneg hrd n2]
  · have b2 := env_bound (by omega) N1 (b + k) h
    have b3 := env_bound (by omega) N2 (p + (b + k)) h
    rw [show ((b + k : ℤ) : ℝ) * (2 * ang k) = 2 * (((b + k : ℤ) : ℝ) * ang k) by ring] at b2
    rw [show ((p + (b + k) : ℤ) : ℝ) * ang k = p * ang k + ((b + k : ℤ) : ℝ) * ang k by push_cast; ring] at b3
    rw [show rad k • unit (p * ang k) - (0 + δ • unit (b * ang k)) =
      rad k • unit (p * ang k) + δ • unit (((b + k : ℤ) : ℝ) * ang k) by rw [unit_mul_k hk, zero_add, smul_neg]; abel,
      fr_smul, fr_smul]
    nlinarith [mul_le_mul_of_nonneg_left b1 hr2, mul_le_mul_of_nonneg_left b2 hd2, mul_le_mul_of_nonneg_left b3 hrd]

theorem dot_len (x : ℝ) (w : Point) : |dot (unit x) w| ≤ len w := by
  have h : dot w w ≤ len w ^ 2 := by
    rw [len, sq_sqrt (by positivity)]; simp [dot]; ring_nf; rfl
  refine abs_le.mpr ⟨?_, dot_unit_le (sqrt_nonneg _) h x⟩
  have := dot_unit_le (sqrt_nonneg _) h (x + π)
  rw [unit_add_pi] at this
  have e : dot (-unit x) w = -dot (unit x) w := by simp [dot]; ring
  rw [e] at this
  change -dot (unit x) w ≤ len w at this
  linarith

/-- One hull side: its determinant splits into the side of the nodes and the two corner vectors. -/
theorem side_split {ν l : ℝ} {y y' w w' : Point} (h : (y' + w') - (y + w) = l • unit (ν + π / 2)) :
    det (y + w) (y' + w') = det y y' + (det y' w' - det y w) +
      dot (unit (ν + π / 2)) (y' - y) * (dot (unit ν) w + dot (unit ν) w') + (fr ν w' - fr ν w) := by
  have h1 := sin_sq_add_cos_sq ν
  have a1 := congrArg Prod.fst h
  have a2 := congrArg Prod.snd h
  simp only [unit, cos_add_pi_div_two, sin_add_pi_div_two, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a1 a2
  have h2 : cos ν * ((y'.1 + w'.1) - (y.1 + w.1)) + sin ν * ((y'.2 + w'.2) - (y.2 + w.2)) = 0 := by
    rw [a1, a2]; ring
  simp only [fr, det, dot, unit, cos_add_pi_div_two, sin_add_pi_div_two, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add]
  linear_combination (sin ν * (w.1 + w'.1) - cos ν * (w.2 + w'.2)) * h2 -
    ((w.1 + w'.1) * (y'.2 - y.2) - (w.2 + w'.2) * (y'.1 - y.1) + w.1 * w'.2 - w.2 * w'.1) * h1

theorem disc : Target.disc := by
  intro k n P σ M x p δ y hk ho A C hδ hy
  obtain ⟨ν, ℓ, q, hs, hm, hν, -, -, -, -⟩ := normals hk C
  obtain ⟨h0, h1, _, _, _, _, _, hr, _⟩ := ang_facts hk
  have hka := Chains.k_ang hk
  have h3 := C.three
  have hc : corner k P x p M = corner k P x p 0 := by unfold corner; rw [C.closed.1, C.closed.2]
  set Q := corner k P x p
  let Y : ℕ → Point := fun g => y (x g)
  let w : ℕ → Point := fun g => rad k • unit (p g * ang k) - (Y g - P (x g))
  have hQ : ∀ g, Q g = Y g + w g := fun g => by simp only [Q, corner, w]; abel
  have grid : ∀ g ≤ M, GridNode k δ 0 (Y g - P (x g)) := by
    intro g hg
    have : GridNode k δ (P (x g)) (Y g) := by
      rcases hg.lt_or_eq with h | rfl
      · exact hy g h
      · simp only [Y, C.closed.1]; exact hy 0 (by omega)
    rcases this with h | ⟨b, h⟩
    · exact .inl (by rw [h, sub_self])
    · exact .inr ⟨b, by rw [h]; abel⟩
  have wM : w M = w 0 := by simp only [w, Y, C.closed.1, C.closed.2]
  have small : ∀ g ≤ M, ∀ φ, |dot (unit φ) (w g)| ≤ rad k + δ := by
    intro g hg φ
    have e : dot (unit φ) (w g) = rad k * cos (φ - p g * ang k) - dot (unit φ) (Y g - P (x g)) := by
      rw [← dot_unit]; simp [w, dot]; ring
    have c1 := abs_le.mp (abs_cos_le_one (φ - p g * ang k))
    rw [e]
    rcases grid g hg with h | ⟨b, h⟩
    · rw [h]; simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero]
      rw [abs_le]; constructor <;> nlinarith
    · have : dot (unit φ) (Y g - P (x g)) = δ * cos (φ - b * ang k) := by
        rw [h, ← dot_unit]; simp [dot]; ring
      have c2 := abs_le.mp (abs_cos_le_one (φ - b * ang k))
      rw [this, abs_le]; constructor <;> nlinarith
  let J : ℝ → ℝ → ℝ := fun u v =>
    (rad k ^ 2 + δ ^ 2) * (∫ s in u..v, env (2 * ang k) (2 * s)) + 2 * rad k * δ * ∫ s in u..v, env (ang k) (2 * s)
  have one : ∀ g < M, det (Q g) (Q (g + 1)) ≤ det (Y g) (Y (g + 1)) + (det (Y (g + 1)) (w (g + 1)) - det (Y g) (w g)) +
      2 * (rad k + δ) * len (Y (g + 1) - Y g) + (fr (ν (g + 1)) (w (g + 1)) - fr (ν g) (w g)) + J (ν g) (ν (g + 1)) := by
    intro g hg
    have a1 := (hs g hg).2
    rw [hQ, hQ] at a1 ⊢
    rw [side_split a1]
    have a2 := fr_change hk hδ (p (g + 1)) (grid (g + 1) hg) (hm g hg).1.le
    have a3 := dot_len (ν g + π / 2) (Y (g + 1) - Y g)
    have a4 := abs_le.mp (small g hg.le (ν g))
    have a5 := abs_le.mp (small (g + 1) hg (ν g))
    have a6 : dot (unit (ν g + π / 2)) (Y (g + 1) - Y g) * (dot (unit (ν g)) (w g) + dot (unit (ν g)) (w (g + 1))) ≤
        2 * (rad k + δ) * len (Y (g + 1) - Y g) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm (2 * (rad k + δ))]
      exact mul_le_mul a3 (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (sqrt_nonneg _)
    change fr (ν g) (w (g + 1)) - fr (ν (g + 1)) (w (g + 1)) ≤ J (ν g) (ν (g + 1)) at a2
    linarith
  have total := Finset.sum_le_sum fun g (hg : g ∈ Finset.range M) => one g (Finset.mem_range.mp hg)
  simp only [Finset.sum_add_distrib] at total
  rw [Finset.sum_range_sub (fun g => det (Y g) (w g)), Finset.sum_range_sub (fun g => fr (ν g) (w g))] at total
  have YM : Y M = Y 0 := by simp only [Y, C.closed.1]
  have fM : fr (ν M) (w M) = fr (ν 0) (w 0) := by
    rw [wM, hν]; unfold fr
    rw [show ν 0 + 2 * π + π / 2 = ν 0 + π / 2 + 2 * π by ring]
    simp only [unit, cos_add_two_pi, sin_add_two_pi]
  have shoe := EvenHulls.gap_shoelace Y (fun g => Y (g + 1) - Y g) M YM fun _ _ => rfl
  have jt : ∑ g ∈ Finset.range M, J (ν g) (ν (g + 1)) = discConst k δ := by
    simp only [J, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_integral_adjacent_intervals fun g _ => env_int _ _ _, sum_integral_adjacent_intervals fun g _ => env_int _ _ _,
      hν, env_total (N := k) (by omega) (by linarith), env_total (N := 2 * k) (by omega) (by push_cast; linarith)]
    simp only [discConst, si]; push_cast; rw [show 2 * ang k / 2 = ang k by ring]; ring
  rw [jt, fM, YM, wM, shoe] at total
  rw [hull2, ← C.hull, EvenHulls.Fan.closed_area h3 C.convex hc]
  unfold phi gapCross
  simp only [Y] at total
  linarith

end OddHulls.A
