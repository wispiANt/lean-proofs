module

public import FixedProof.Locate.LocStable

@[expose] public section

/-! The increased tilt forces the direction to be close to a normalized prefix. -/

open Finset LastTools LastClose
open scoped BigOperators RealInnerProductSpace

namespace Locate

private lemma prefix_inner_nonneg {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    0 ≤ ⟪unitPref n i, unitPref n j⟫ := by
  unfold unitPref
  rw [real_inner_smul_left, real_inner_smul_right]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (inner_prefVec_nonneg hi hj))

lemma prefix_dist_sq {n i j : ℕ} {w δ : ℝ} (hw : 0 < w) (hwn : 2 * w ≤ n)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hi : |i / w - 1| ≤ δ) (hj : |j / w - 1| ≤ δ) :
    ‖unitPref n i - unitPref n j‖ ^ 2 ≤ 16 * δ := by
  suffices key : ∀ (i j : ℕ), i ≤ j → |i / w - 1| ≤ δ → |j / w - 1| ≤ δ →
      ‖unitPref n i - unitPref n j‖ ^ 2 ≤ 16 * δ by
    obtain h | h := le_total i j
    · exact key i j h hi hj
    · rw [norm_sub_rev]; exact key j i h hj hi
  clear hi hj i j
  intro i j hij hi hj
  obtain ⟨hi₀, hin⟩ := width_interior hw hwn hδ hi
  obtain ⟨hj₀, hjn⟩ := width_interior hw hwn hδ hj
  have hiL : (1 - δ) * w ≤ i := (le_div_iff₀ hw).1 (by linarith [(abs_le.1 hi).1])
  have hiU : (i : ℝ) ≤ (1 + δ) * w := (div_le_iff₀ hw).1 (by linarith [(abs_le.1 hi).2])
  have hjU : (j : ℝ) ≤ (1 + δ) * w := (div_le_iff₀ hw).1 (by linarith [(abs_le.1 hj).2])
  have hδw := mul_le_mul_of_nonneg_right hδ hw.le
  have hji : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hni : (0 : ℝ) < n - i := sub_pos.2 (by exact_mod_cast hin)
  have hnj : (0 : ℝ) < n - j := sub_pos.2 (by exact_mod_cast hjn)
  have jpos : (0 : ℝ) < j := by exact_mod_cast hj₀
  have ipos : (0 : ℝ) < i := by exact_mod_cast hi₀
  have hprod : (i : ℝ) * (n - j) ≤ j * (n - i) := by
    nlinarith [mul_le_mul_of_nonneg_right hji (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hratio :
      (i : ℝ) * (n - j) / (j * (n - i)) ≤ j * (n - i) / (i * (n - j)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_self_le_mul_self (by positivity) hprod
  have innerSq := inner_unitPref_sq hi₀ hin hj₀ hjn
  rw [min_eq_left hratio] at innerSq
  have hi' : (i : ℝ) ≤ 5 * n / 8 := by nlinarith
  have hj' : 3 * w / 4 ≤ (j : ℝ) := by linarith
  have hd : (w / 2) * (n / 2) ≤ (j : ℝ) * (n - i) := by
    have h : (w / 2) * (n / 2) ≤ (3 * w / 4) * (3 * n / 8) := by
      nlinarith only [mul_nonneg hw.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact h.trans (mul_le_mul hj' (by linarith) (by positivity) jpos.le)
  have hnum : (n : ℝ) * (j - i) ≤ 8 * δ * (j * (n - i)) := by
    calc _ ≤ n * (2 * δ * w) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * δ * ((w / 2) * (n / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have hdef : 1 - ⟪unitPref n i, unitPref n j⟫ ^ 2 ≤ 8 * δ := by
    rw [innerSq, show 1 - (i : ℝ) * (n - j) / (j * (n - i)) =
      n * (j - i) / (j * (n - i)) by field_simp; ring, div_le_iff₀ (by positivity)]
    exact hnum
  have hu₀ := prefix_inner_nonneg hin.le hjn.le
  have hu₁ : ⟪unitPref n i, unitPref n j⟫ ≤ 1 := by
    simpa [norm_unitPref hi₀ hin, norm_unitPref hj₀ hjn] using
      real_inner_le_norm (unitPref n i) (unitPref n j)
  rw [norm_sub_sq_real, norm_unitPref hi₀ hin, norm_unitPref hj₀ hjn]
  nlinarith [mul_nonneg hu₀ (sub_nonneg.2 hu₁)]

private lemma prefix_inner_eq {n j : ℕ} {a : Fin n → ℝ}
    (ha : ∑ y, a y = 0) (hj : j ≤ n) :
    ⟪-(WithLp.toLp 2 a : Eucl n), unitPref n j⟫ =
      -(∑ y ∈ univ.filter (fun y : Fin n => y.val < j), a y) / √((j : ℝ) * (1 - j / n)) := by
  have hN : ‖prefVec n j‖ = √((j : ℝ) * (1 - j / n)) := by
    rw [← norm_sq_prefVec hj, Real.sqrt_sq (norm_nonneg _)]
  rw [unitPref, real_inner_smul_right, inner_neg_left, inner_eucl, hN]
  simp only [prefVec_apply, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    ← sum_filter, ← sum_mul, ha, zero_mul, sub_zero]
  ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
/-- In the large-`t` regime every prefix direction near the width is close to `-a`. -/
theorem location_direction {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∀ ε > 0, ∃ T δ : ℝ, 0 < δ ∧
      ∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → |(x.m K : ℝ) - x.w| ≤ r →
        Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F →
        (Last.block x.n x.d (x.m K) K).card ≤ F.card →
        ∀ j : ℕ, |j / x.w - 1| ≤ δ →
          ‖(WithLp.toLp 2 (dir x.d (Last.ind F)) : Eucl x.n) + unitPref x.n j‖ ≤ ε := by
  intro ε hε
  obtain ⟨C, D, T, C0, D0, hT, H⟩ := location_tilts hr hξ0 hξ1 zero_lt_one
  let δ := min (1 / 8) (ε ^ 2 / 64)
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have δ8 : δ ≤ 1 / 8 := min_le_left _ _
  have δε : δ ≤ ε ^ 2 / 64 := min_le_right _ _
  let q := δ ^ 2 / 100
  have q0 : 0 < q := by dsimp [q]; positivity
  have q₁ : q ≤ 1 / 2 := by dsimp [q]; nlinarith [mul_le_mul δ8 δ8 δ0.le (by norm_num)]
  have φ0 := phi_zero_bounds.1
  have r0 : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let b := phi 0 / r * (q / 2)
  have b0 : 0 < b := by dsimp [b]; positivity
  refine ⟨max T (max (2 / δ) ((C + 1) / b)), δ, δ0, fun x K F ht hl hm hs hf hsh hcard j hj => ?_⟩
  have ht' := (le_max_left _ _).trans ht
  have t8 := hT.trans ht'
  have htd : 2 / δ ≤ (x.t : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htb : (C + 1) / b ≤ (x.t : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  obtain ⟨h64, ha, -, -, Htilt⟩ := H x K F ht' hl hm hs hf hsh hcard
  obtain ⟨hn, hd, hdn, hnR, hw, -, hw8, -, -, -, θ0, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    regime_pack hr x t8 h64
  have hwn : 2 * x.w ≤ x.n := by linarith [data_w_le_half_n x]
  have hsW := Real.sqrt_pos.2 hw
  let a := dir x.d (Last.ind F)
  let A : Eucl x.n := WithLp.toLp 2 a
  have hA : ‖A‖ = 1 := by
    have eq : ‖A‖ ^ 2 = 1 := (norm_sq_eucl A).trans ha.norm
    rw [← Real.sqrt_sq (norm_nonneg A), eq, Real.sqrt_one]
  let l₀ := lamT x.n (x.t - 1) x.u
  let κ := phi 0 / (r * sig x)
  have sg0 := (sig_bounds hr x hw8).1
  have sg1 : sig x ≤ 1 := (sig_vf hr x hw8 (by omega) hd hdn).1.trans
    (Real.sqrt_le_one.2 (vf_le_one hdn.le (by omega)))
  have hk : phi 0 / r ≤ κ := by
    dsimp [κ]
    apply div_le_div_of_nonneg_left φ0.le (by positivity)
    simpa using mul_le_mul_of_nonneg_left sg1 r0.le
  have hsub := lamT_sub x (T := (x.t : ℝ) - 1) (by linarith) (by linarith)
  have slopeBound : (x.t : ℝ) / (2 * √x.w) ≤ l₀ := by
    dsimp [l₀]
    rw [div_mul_eq_div_div, show (x.t : ℝ) / 2 / √x.w = (x.t / √x.w) / 2 by ring]
    have h := lamT_ge x
    have h' : (8 : ℝ) / √x.w ≤ x.t / √x.w := div_le_div_of_nonneg_right (by linarith) hsW.le
    have e : 4 * ((x.t : ℝ) - (x.t - 1)) / √x.w = (8 / √x.w) / 2 := by ring
    linarith [hsub.2, e]
  have slopeBound' : l₀ ≤ 2 * x.t / √x.w := by dsimp [l₀]; linarith [hsub.1, lamT_le x]
  have hl₀ : 0 ≤ l₀ := lamT_nonneg
  have hex : ∃ i : ℕ, i ≤ x.n ∧ |i / x.w - 1| ≤ δ ∧
      (1 - δ) * √((i : ℝ) * (1 - i / x.n)) < -∑ y ∈ univ.filter (fun y : Fin x.n => y.val < i), a y := by
    by_contra! hh
    have tn : 2 ≤ x.t := by exact_mod_cast (show (2 : ℝ) ≤ x.t by linarith)
    have hcast : ((x.t - 1 : ℕ) : ℝ) = x.t - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ x.t), Nat.cast_one]
    have hδt : 2 ≤ (x.t : ℝ) * δ := (div_le_iff₀ δ0).1 htd
    have hfit0 := tilt_sum_le' (n := x.n) hn ha.mono ha.sum ha.norm
      (t := (x.t : ℝ)) (T := ((x.t - 1 : ℕ) : ℝ)) (u := (x.u : ℝ)) (ε := δ)
      (by linarith) (by positivity) (by rw [hcast]; linarith) (by rw [hcast]; linarith)
      (by rw [hcast]; linarith) δ0 (by linarith) (by simpa only [Last.Data.w] using hh)
    have hfit : (∑ y, mpart x.n x.u ((1 + q) * l₀) a y) ≤ (x.t - 1 : ℕ) := by
      simpa only [mpart, l₀, q, hcast, mul_assoc] using hfit0
    have hl' : (1 + q) * l₀ ≤ 3 * (x.t * (1 / √x.w)) := by
      calc _ ≤ (3 / 2 : ℝ) * (2 * x.t / √x.w) := mul_le_mul (by linarith) slopeBound' hl₀ (by norm_num)
        _ = _ := by ring
    have h := Htilt ((1 + q) * l₀) (by positivity) hl' hfit
    have hD : 0 ≤ D * E x.d (famD F a) :=
      mul_nonneg D0.le (E_nonneg fun X _ => by unfold famD; positivity)
    have hgain : b * x.t * (1 / √x.w) ≤ κ * (((1 + q) * l₀) - l₀) := by
      rw [show (1 + q) * l₀ - l₀ = q * l₀ by ring]
      calc _ = (phi 0 / r) * (q * (x.t / (2 * √x.w))) := by dsimp [b]; ring
        _ ≤ _ := mul_le_mul hk (mul_le_mul_of_nonneg_left slopeBound q0.le) (by positivity)
          ((div_nonneg φ0.le r0.le).trans hk)
    have htC : C + 1 ≤ x.t * b := (div_le_iff₀ b0).1 htb
    nlinarith only [hD, hgain, h, mul_le_mul_of_nonneg_right htC θ0.le, θ0]
  obtain ⟨i, hin, hi, hinner⟩ := hex
  obtain ⟨hi₀, hin'⟩ := width_interior hw hwn δ8 hi
  have hinner' : 1 - δ < ⟪-A, unitPref x.n i⟫ := by
    have hv := norm_prefVec_pos hi₀ hin'
    have hnorm : 0 < √((i : ℝ) * (1 - i / x.n)) := by
      rw [← norm_sq_prefVec hin, Real.sqrt_sq (norm_nonneg _)]
      exact hv
    dsimp [A]
    rw [prefix_inner_eq ha.sum hin, lt_div_iff₀ hnorm]
    exact hinner
  have hdist : ‖-A - unitPref x.n i‖ ≤ ε / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_sq_real, norm_neg, hA, norm_unitPref hi₀ hin']
    nlinarith
  have hnear : ‖unitPref x.n i - unitPref x.n j‖ ≤ ε / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith [prefix_dist_sq hw hwn δ0.le δ8 hi hj]
  change ‖A + unitPref x.n j‖ ≤ ε
  rw [← norm_neg, neg_add, ← sub_eq_add_neg]
  calc ‖-A - unitPref x.n j‖ ≤ ‖-A - unitPref x.n i‖ + ‖unitPref x.n i - unitPref x.n j‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith

end Locate
