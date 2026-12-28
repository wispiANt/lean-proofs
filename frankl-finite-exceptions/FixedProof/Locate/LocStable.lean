module

public import FixedProof.Locate.Loc6

@[expose] public section

/-! Use the tilt on the family itself, retaining the uniform truncated defect. -/

open Finset LastTools LastClose
open scoped BigOperators

namespace Locate

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
/-- The two-sided density comparison applies to any admissible slope up to (3t/\sqrt w). -/
theorem location_tilts {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C D T : ℝ, 0 < C ∧ 0 < D ∧ 8 * (r : ℝ) + 8 ≤ T ∧
    ∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → |(x.m K : ℝ) - x.w| ≤ r →
      Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F →
      (Last.block x.n x.d (x.m K) K).card ≤ F.card →
      let a := dir x.d (Last.ind F)
      (x.t : ℝ) ^ 64 ≤ x.w ∧ Dir a (C * (1 / √x.w)) ∧
      C * (1 / √x.w) ≤ ε ∧ E x.d (fun X => |Last.ind F X - half a X|) ≤ ε ∧
      ∀ l : ℝ, 0 ≤ l → l ≤ 3 * (x.t * (1 / √x.w)) →
        (∑ y, mpart x.n x.u l a y) ≤ (x.t - 1 : ℕ) →
        D * E x.d (famD F a) + phi 0 / (r * sig x) * (l - lamT x.n (x.t - 1) x.u) ≤
          C * (1 / √x.w) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < (1 / r) := by positivity
  obtain ⟨C₀, T₀, C₀0, HC⟩ := location hr hξ0 hξ1
  let Cs := max C₀ 1
  have Cs1 : 1 ≤ Cs := le_max_right _ _
  have C₀s : C₀ ≤ Cs := le_max_left _ _
  let A := Cs + 1
  have A0 : 0 ≤ A := by dsimp [A]; linarith
  obtain ⟨Cb, εb, Cerr, D, Cb0, εb0, Cerr0, D0, HB⟩ := tilt_apply_gen hr Cs1 A0
  let e := min ε εb
  have e0 : 0 < e := lt_min hε εb0
  obtain ⟨δ, δ0, HN⟩ := near_dir hp e0
  obtain ⟨c, T₁, c0, -, H16⟩ := close_threshold hr hξ0 hξ1
  obtain ⟨Te, -, He⟩ := exp_tiny c0 hξ0 δ0
  obtain ⟨T₂, -, H₂⟩ := pow64_of_log hξ0
  let C := Cs + Cb * Cerr
  have CC : Cs ≤ C := by dsimp [C]; linarith [mul_nonneg Cb0 Cerr0]
  let Ta := max (max T₀ T₁) (max T₂ Te)
  let Tb := max (8 * (r : ℝ) + 8) (max (4 * (Cs + A + 2) / εb) (C / ε))
  refine ⟨C, D, max Ta Tb, by linarith, D0, (le_max_left _ _).trans (le_max_right Ta Tb),
    fun x K F ht hl hm hs hf hsh hcard => ?_⟩
  have ha : Ta ≤ x.t := (le_max_left _ _).trans ht
  have hb : Tb ≤ x.t := (le_max_right _ _).trans ht
  have hT₀ : T₀ ≤ x.t := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
  have hT₁ : T₁ ≤ x.t := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
  have hT₂ : T₂ ≤ x.t := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have hTe : Te ≤ x.t := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have t8 : 8 * (r : ℝ) + 8 ≤ x.t := (le_max_left _ _).trans hb
  have tE : 4 * (Cs + A + 2) / εb ≤ x.t := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have tC : C / ε ≤ x.t := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have h64 := H₂ x.t x.w hT₂ (data_w_pos x) hl
  obtain ⟨hn, hd, hdn, hnR, hw, -, hw8, -, -, -, θ0, θz, _, _, _, _, _, zt, _, _, _, _, _, pg, pl, _⟩ :=
    regime_pack hr x t8 h64
  let θ : ℝ := 1 / √x.w
  let z : ℝ := x.t * θ
  have z0 : 0 ≤ z := θ0.le.trans θz
  have t0 : (0 : ℝ) < x.t := by linarith
  have zε : (Cs + A + 2) * z ≤ εb / 4 := by
    have h1 : 4 * (Cs + A + 2) ≤ x.t * εb := (div_le_iff₀ εb0).1 tE
    have h2 : z * x.t ≤ 1 := (le_div_iff₀ t0).1 zt
    nlinarith only [mul_le_mul_of_nonneg_left h1 z0, mul_le_mul_of_nonneg_right h2 εb0.le]
  have smallθ : C * θ ≤ ε := by
    have h1 : C ≤ x.t * ε := (div_le_iff₀ hε).1 tC
    have h2 : θ * x.t ≤ 1 := (le_div_iff₀ t0).1 (θz.trans zt)
    nlinarith only [mul_le_mul_of_nonneg_right h1 θ0.le, mul_le_mul_of_nonneg_left h2 hε.le]
  have hi : (x.d : ℝ) / x.n ≤ 1 - 1 / r := by
    have : (1 : ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
    linarith
  obtain ⟨a₀, ha₀m, ha₀s, ha₀n, ha₀, ha₀F⟩ := (H16 x hT₁ hl).2 K F hm hs hf hsh hcard
  have he0 := He x.t hTe
  have ha₀D : Dir a₀ δ := ⟨ha₀m, ha₀s, ha₀n, fun y => (ha₀ y).trans he0⟩
  have hEa₀ : E x.d (fun X => |Last.ind F X - half a₀ X|) ≤ δ := by
    rw [E_half_thr hs]; exact ha₀F.trans he0
  obtain ⟨-, hDir, hNear⟩ := HN hd hdn pg hi F a₀ δ hsh ha₀D δ0.le le_rfl hEa₀
  let a := dir x.d (Last.ind F)
  have hEa : E x.d (fun X => |Last.ind F X - half a X|) ≤ e :=
    hNear a hDir.sum (by simp [a, δ0.le])
  obtain ⟨hμ, -, hτ⟩ := HC x K F hT₀ hl hm hs hf hsh hcard
  have hτ' : ∀ y, |a y| ≤ Cs * θ := fun y => by
    change |dir x.d (Last.ind F) y| ≤ Cs * (1 / √x.w)
    rw [mul_one_div]
    exact (hτ y).trans (div_le_div_of_nonneg_right C₀s (Real.sqrt_nonneg _))
  have haD : Dir a (Cs * θ) := ⟨hDir.mono, hDir.sum, hDir.norm, hτ'⟩
  let κ := phi 0 / (r * sig x)
  let l₀ := lamT x.n (x.t - 1) x.u
  have sb := sig_bounds hr x hw8
  have hκ : 0 ≤ κ := by have := sb.1; have := (phi_zero_bounds).1; dsimp [κ]; positivity
  have hκ₁ : κ ≤ 1 / 2 := by
    have heq : κ = phi 0 * (1 / (r * sig x)) := by dsimp [κ]; ring
    rw [heq]
    calc _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul phi_zero_bounds.2 sb.2.1 (div_nonneg zero_le_one (mul_nonneg (by positivity) sb.1.le)) (by norm_num)
      _ = _ := mul_one _
  have hl₀ : 0 ≤ l₀ := lamT_nonneg
  have lowerSlope₂ : l₀ ≤ 2 * z := by
    have hl' := lamT_sub x (T := (x.t : ℝ) - 1) (by linarith) (by linarith)
    have hu : lamT x.n x.t x.u ≤ 2 * ((x.t : ℝ) / √x.w) := by rw [← mul_div_assoc]; exact lamT_le x
    dsimp [l₀, z, θ]
    simp only [mul_one_div] at *
    linarith
  have low : 1 / 2 - κ * l₀ - C₀ * θ ≤ E x.d (Last.ind F) := by
    have hh := (abs_le.1 hμ).1
    dsimp [κ, l₀, θ]
    rw [mul_one_div, div_mul_eq_mul_div]
    linarith
  have low' : 1 / 2 - A * z ≤ E x.d (Last.ind F) := by
    have hk := mul_le_mul hκ₁ lowerSlope₂ hl₀ (by norm_num)
    have hc := mul_le_mul C₀s θz θ0.le (by linarith)
    dsimp [A]
    nlinarith only [hk, hc, low]
  have hCsθ : Cs * θ ≤ C * θ := mul_le_mul_of_nonneg_right CC θ0.le
  have hCsε : Cs * θ ≤ εb := by
    have hCsz : Cs * θ ≤ (Cs + A + 2) * z :=
      (mul_le_mul_of_nonneg_left θz (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) z0)
    linarith
  refine ⟨h64, ⟨haD.mono, haD.sum, haD.norm, fun y => (haD.le y).trans hCsθ⟩,
    smallθ, hEa.trans (min_le_left _ _), fun l hl₀ hl₃ hfit => ?_⟩
  have h := HB x x.t F a (Cs * θ) l t8 h64 zε (Nat.sub_le _ _) le_rfl hsh hf hl₀ hl₃ hfit haD
    (by simp [a]; positivity) haD (mul_le_mul_of_nonneg_left θz (by linarith))
    (hEa.trans (min_le_right _ _)) (hEa.trans (min_le_right _ _)) low'
  change _ + D * E x.d (famD F a) ≤ 1 / 2 - κ * l + Cb * (Cerr * θ) at h
  change D * E x.d (famD F a) + κ * (l - l₀) ≤ C * θ
  have hmul : Cb * (Cerr * θ) = (Cb * Cerr) * θ := by ring
  have hbound := mul_le_mul_of_nonneg_right C₀s θ0.le
  dsimp [C]
  nlinarith only [h, low, hmul, hbound]

end Locate
