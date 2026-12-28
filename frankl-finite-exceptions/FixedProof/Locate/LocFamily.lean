module

public import FixedProof.Locate.LocDirection

@[expose] public section

/-! The block distance and the first-level norm in Theorem 56. -/

open Finset LastTools LastClose
open scoped BigOperators

namespace Locate

private lemma E_symmDiff {n d : ℕ} {F G : Finset (Finset (Fin n))}
    (hF : Last.Sized d F) (hG : Last.Sized d G) :
    (E d fun X => |Last.ind F X - Last.ind G X|) =
      ((symmDiff F G).card : ℝ) / n.choose d := by
  have hs : Last.Sized d (symmDiff F G) := by
    intro X hx
    rcases mem_symmDiff.1 hx with h | h
    · exact hF X h.1
    · exact hG X h.1
  rw [← density hs]
  congr 1
  funext X
  unfold Last.ind
  by_cases a : X ∈ F <;> by_cases b : X ∈ G <;> simp [mem_symmDiff, a, b]

private lemma prefix_score {n d m K : ℕ} (hm : 0 < m) (hmn : m < n)
    (X : Finset (Fin n)) (hX : X.card = d) :
    Last.ind (Last.block n d m K) X =
      if ((d : ℝ) * m / n - K) / ‖prefVec n m‖ ≤ Last.lin (-unitPref n m) X then 1 else 0 := by
  have h0 := norm_prefVec_pos hm hmn
  have e : Last.lin (-unitPref n m) X = -(Last.lin (pre n m) X) / ‖prefVec n m‖ := by
    simp only [Last.lin, unitPref, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, sum_neg_distrib,
      ← mul_sum, div_eq_inv_mul]
    change -(‖prefVec n m‖⁻¹ * ∑ y ∈ X, pre n m y) =
      ‖prefVec n m‖⁻¹ * -(∑ y ∈ X, pre n m y)
    ring
  rw [e, lin_pre X hX]
  unfold Last.ind Last.block Last.ball
  simp only [mem_filter, mem_univ, hX, true_and, div_le_div_iff_of_pos_right h0,
    neg_sub, sub_le_sub_iff_left, Nat.cast_le]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
lemma block_half_dist {n d m K : ℕ} (hd : 0 < d) (hdn : d < n) (hm : 0 < m) (hmn : m < n)
    {p₀ : ℝ} (hp : 0 < p₀) (lo : p₀ ≤ (d : ℝ) / n) (hi : (d : ℝ) / n ≤ 1 - p₀)
    {a : Fin n → ℝ} {γ ρ : ℝ} (ha : Dir a γ) (γ0 : 0 ≤ γ) (hρ : 0 < ρ)
    (ht : |((d : ℝ) * m / n - K) / ‖prefVec n m‖| ≤ ρ) :
    (E d fun X => |half a X - Last.ind (Last.block n d m K) X|) ≤
      2 * ρ / p₀ + 20 * γ / p₀ + ‖(WithLp.toLp 2 a : Eucl n) + unitPref n m‖ ^ 2 / ρ ^ 2 := by
  let b : Eucl n := -unitPref n m
  have hb : ∑ y, b y = 0 := by
    simp only [b, PiLp.neg_apply, unitPref, PiLp.smul_apply, smul_eq_mul, sum_neg_distrib, ← mul_sum,
      sum_prefVec hmn.le, mul_zero, neg_zero]
  have e : ∑ y, (a y - b y) ^ 2 = ‖(WithLp.toLp 2 a : Eucl n) + unitPref n m‖ ^ 2 := by
    rw [norm_sq_eucl]
    exact sum_congr rfl fun y _ => by simp [b, sub_neg_eq_add]
  have sv : p₀ ≤ √(vf n d) := Real.le_sqrt_of_sq_le (vf_ge hp hd hdn lo hi)
  have sv0 : 0 < √(vf n d) := lt_of_lt_of_le hp sv
  have sp : p₀ / 2 ≤ √((d : ℝ) / n * (1 - d / n)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have sb := slice_small_ball (M := (univ : Finset (Fin n))) (k := d) hd (by simpa using hdn)
    (c := a) ha.sum ha.norm (γ := γ) (fun y _ => ha.le y)
    (a := -(2 * ρ / √(vf n d))) (b := 2 * ρ / √(vf n d)) (by linarith [show 0 ≤ 2 * ρ / √(vf n d) by positivity])
  rw [vfac_eq, card_univ, Fintype.card_fin n] at sb
  have eq : √(vf n d) * (2 * ρ / √(vf n d)) = 2 * ρ := by field_simp
  rw [mul_neg, eq] at sb
  have hdiff : ∑ y, (a y - b y) = 0 := by rw [sum_sub_distrib, ha.sum, hb, sub_zero]
  have hs : (E d fun X => Last.lin (fun y => a y - b y) X ^ 2) ≤ ∑ y, (a y - b y) ^ 2 := by
    rw [E_lin_sq hdn.le hdiff]
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (vf_le_one hdn.le (by omega))
  calc
    _ ≤ E d (fun X => (if -2 * ρ ≤ Last.lin a X ∧ Last.lin a X ≤ 2 * ρ then (1 : ℝ) else 0) +
      1 / ρ ^ 2 * Last.lin (fun y => a y - b y) X ^ 2) := E_mono fun X hx => by
        have eq' : Last.lin (fun y => a y - b y) X = Last.lin a X - Last.lin b X := sum_sub_distrib _ _
        rw [prefix_score hm hmn X hx, eq']
        change |half a X - (if _ ≤ Last.lin b X then (1 : ℝ) else 0)| ≤ _
        have b1 : |half a X - (if ((d : ℝ) * m / n - K) / ‖prefVec n m‖ ≤ Last.lin b X then 1 else 0)| ≤ 1 := by
          unfold half; split <;> split <;> norm_num
        by_cases hsmall : -2 * ρ ≤ Last.lin a X ∧ Last.lin a X ≤ 2 * ρ
        · rw [if_pos hsmall]; exact b1.trans (le_add_of_nonneg_right (by positivity))
        · rw [if_neg hsmall, zero_add]
          by_cases hdiff : ρ ≤ |Last.lin a X - Last.lin b X|
          · refine b1.trans ?_
            rw [one_div_mul_eq_div, one_le_div (by positivity), sq_le_sq, abs_of_pos hρ]
            exact hdiff
          · have hh := lt_of_not_ge hdiff
            rcases abs_lt.1 hh with ⟨hL, hU⟩
            rcases abs_le.1 ht with ⟨htL, htU⟩
            rw [not_and_or, not_le, not_le] at hsmall
            rcases hsmall with h | h
            · have haX : ¬0 ≤ Last.lin a X := by linarith
              have hbX : ¬((d : ℝ) * m / n - K) / ‖prefVec n m‖ ≤ Last.lin b X := by linarith
              simp [half, haX, hbX] <;> positivity
            · have haX : 0 ≤ Last.lin a X := by linarith
              have hbX : ((d : ℝ) * m / n - K) / ‖prefVec n m‖ ≤ Last.lin b X := by linarith
              simp [half, haX, hbX] <;> positivity
    _ ≤ _ := by
      rw [E_add, E_mul]
      have s1 : (E d fun X => if -2 * ρ ≤ Last.lin a X ∧ Last.lin a X ≤ 2 * ρ then (1 : ℝ) else 0) =
          sprob univ d (fun X => -(2 * ρ) ≤ ∑ y ∈ X, a y ∧ ∑ y ∈ X, a y ≤ 2 * ρ) := by
        unfold E sprob Last.lin
        rw [show -2 * ρ = -(2 * ρ) by ring]
        exact smean_congr fun X _ _ => by
          by_cases h : -(2 * ρ) ≤ ∑ y ∈ X, a y ∧ ∑ y ∈ X, a y ≤ 2 * ρ <;> simp [h]
      rw [s1]
      have s2 : (2 * ρ / √(vf n d) - -(2 * ρ / √(vf n d))) / 2 ≤ 2 * ρ / p₀ := by
        rw [show (2 * ρ / √(vf n d) - -(2 * ρ / √(vf n d))) / 2 = 2 * ρ / √(vf n d) by ring]
        gcongr
      have s3 : 10 * γ / √((d : ℝ) / n * (1 - d / n)) ≤ 20 * γ / p₀ := by
        calc _ ≤ 10 * γ / (p₀ / 2) := by gcongr
          _ = _ := by ring
      have s4 := mul_le_mul_of_nonneg_left (hs.trans_eq e) (show 0 ≤ 1 / ρ ^ 2 by positivity)
      simp only [one_div_mul_eq_div] at s4 ⊢
      linarith

private lemma cut_small {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (K : ℕ)
    (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) (hm : |(x.m K : ℝ) - x.w| ≤ r) :
    |((x.d : ℝ) * x.m K / x.n - K) / ‖prefVec x.n (x.m K)‖| ≤
      (2 + 3 * (r : ℝ) ^ 2) * (x.t * (1 / √x.w)) := by
  obtain ⟨hn, ht, hu, hw0, _⟩ := data_reals x
  obtain ⟨m0, mn, _, _, m1, m2⟩ := data_m_bounds hr x hw hwr hm
  let m := x.m K
  have hW := data_w_le_half_n x
  obtain ⟨_, G1⟩ := width_value x hm m1 (by dsimp [m]; linarith : (x.n : ℝ) / 4 ≤ x.n - m)
    (by linarith : (x.t : ℝ) ≤ x.w)
    (by linarith : 1 ≤ x.w)
  have G2 := lamT_le x
  have hnorm : ‖prefVec x.n m‖ = √((m : ℝ) * (1 - m / x.n)) := by
    rw [← norm_sq_prefVec mn.le, Real.sqrt_sq (norm_nonneg _)]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hN : 0 < ‖prefVec x.n m‖ := norm_prefVec_pos m0 mn
  have hcut : (x.d : ℝ) * m / x.n - K = (x.t + (x.u : ℝ) * m / x.n) / r := by
    have e1 : (x.d : ℝ) = (x.n + x.u) / r := by
      rw [eq_div_iff (by positivity)]; linarith [data_u_real x]
    have e2 : (m : ℝ) = x.t + (r : ℝ) * K := by dsimp [m, Last.Data.m]; push_cast; ring
    rw [e1, show (K : ℝ) = (m - x.t) / r by rw [eq_div_iff (by positivity), e2]; ring]
    field_simp
    ring
  change |((x.d : ℝ) * m / x.n - K) / ‖prefVec x.n m‖| ≤ _
  rw [hcut, abs_of_nonneg (by positivity), div_right_comm, hnorm]
  have Gnon : 0 ≤ (x.t + (x.u : ℝ) * m / x.n) / √((m : ℝ) * (1 - m / x.n)) := by
    rw [← hnorm]; positivity
  have Gdiv := div_le_self Gnon hr1
  have hdiv := div_le_div_of_nonneg_right
    (show (3 : ℝ) * r ^ 2 ≤ 3 * r ^ 2 * x.t by nlinarith) (Real.sqrt_nonneg x.w)
  exact (Gdiv.trans (G1.trans (add_le_add G2 hdiv))).trans_eq (by ring)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem location_limits {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∀ ε > 0, ∃ T δ : ℝ, 0 < δ ∧
      ∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → |(x.m K : ℝ) - x.w| ≤ r →
        Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F →
        (Last.block x.n x.d (x.m K) K).card ≤ F.card →
        |knorm x.d (Last.ind F) - sig x * phi 0| ≤ ε ∧
        ((symmDiff F (Last.block x.n x.d (x.m K) K)).card : ℝ) / x.n.choose x.d ≤ ε ∧
        ∀ j : ℕ, |j / x.w - 1| ≤ δ →
          ‖(WithLp.toLp 2 (dir x.d (Last.ind F)) : Eucl x.n) + unitPref x.n j‖ ≤ ε := by
  intro ε hε
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  let p₀ : ℝ := 1 / r
  have p0 : 0 < p₀ := by dsimp [p₀]; positivity
  have p1 : p₀ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  let ρ := ε * p₀ / 16
  have ρ0 : 0 < ρ := by dsimp [ρ]; positivity
  let ν := min ε (ρ * √(ε / 4))
  have ν0 : 0 < ν := by dsimp [ν]; positivity
  have νE : ν ≤ ε := min_le_left _ _
  have νR : ν ≤ ρ * √(ε / 4) := min_le_right _ _
  let e := min 1 (min (ε / 4) (min (ε * p₀ / 160) (ε ^ 2 / 26000)))
  have e0 : 0 < e := by dsimp [e]; positivity
  have e1 : e ≤ 1 := min_le_left _ _
  have eE : e ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have eR : e ≤ ε * p₀ / 160 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have eK : e ≤ ε ^ 2 / 26000 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, D, T₁, C0, _, hT₁, HH⟩ := location_tilts hr hξ0 hξ1 e0
  obtain ⟨T₂, δ, δ0, HD⟩ := location_direction hr hξ0 hξ1 ν ν0
  let T₃ := max (r / δ) (max ((2 + 3 * r ^ 2) / ρ) (2 / ε))
  refine ⟨max (max T₁ T₂) T₃, δ, δ0, fun x K F ht hl hm hs hf hsh hcard => ?_⟩
  have ht₁ := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht₂ := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht₃ := (le_max_right _ _).trans ht
  have htr : r / δ ≤ (x.t : ℝ) := (le_max_left _ _).trans ht₃
  have htρ : (2 + 3 * r ^ 2) / ρ ≤ (x.t : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ht₃)
  have htε : 2 / ε ≤ (x.t : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ht₃)
  obtain ⟨h64, ha, hγ, hE, _⟩ := HH x K F ht₁ hl hm hs hf hsh hcard
  have t8 := hT₁.trans ht₁
  obtain ⟨hn, hd, hdn, hnR, hw, _, hw8, hwr, _, _, θ0, _, _, _, _, _, _, zt, _, _, _, _, _, pg, pl, _⟩ :=
    regime_pack hr x t8 h64
  have hu := HD x K F ht₂ hl hm hs hf hsh hcard
  let a := dir x.d (Last.ind F)
  let γ := C * (1 / √x.w)
  have γ0 : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := hγ.trans e1
  let m := x.m K
  obtain ⟨hm0, hmn, _, _, _, _⟩ := data_m_bounds hr x hw8 hwr hm
  have mδ : |(m : ℝ) / x.w - 1| ≤ δ := by
    rw [show (m : ℝ) / x.w - 1 = ((m : ℝ) - x.w) / x.w by field_simp,
      abs_div, abs_of_pos hw, div_le_iff₀ hw]
    have h := mul_le_mul_of_nonneg_right (show (x.t : ℝ) ≤ x.w by linarith) δ0.le
    linarith [(div_le_iff₀ δ0).1 htr]
  have up : (x.d : ℝ) / x.n ≤ 1 - p₀ := by linarith
  have hk₁ := regression hd hdn ha hγ1
    (fun X => ⟨Last.ind_nonneg F X, Last.ind_le_one F X⟩)
  have φ := phi_zero_bounds
  have hk₂ := knorm_sub_sq (d := x.d) ha.norm (Last.ind F) (κ := kap x.n x.d) (mul_nonneg (Real.sqrt_nonneg _) φ.1.le)
  have hk₃ : |knorm x.d (Last.ind F) - kap x.n x.d| ≤ ε / 2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have b₁ : 6498 * γ + 2 * E x.d (fun X => |Last.ind F X - half a X|) ≤ (ε / 2) ^ 2 := by
      dsimp [γ] at *
      nlinarith only [hγ, hE, eK]
    exact hk₂.trans (hk₁.trans b₁)
  obtain ⟨s1, s2⟩ := sig_vf hr x hw8 (by omega) hd hdn
  have sv1 : √(vf x.n x.d) ≤ 1 := Real.sqrt_le_one.2 (vf_le_one hdn.le (by omega))
  have ksig : |kap x.n x.d - sig x * phi 0| ≤ ε / 2 := by
    have h1 : √(vf x.n x.d) - sig x ≤ 1 / (x.n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left sv1 (show 0 ≤ 1 / (x.n : ℝ) by positivity)
      nlinarith only [h, s2]
    have tn : (x.t : ℝ) ≤ x.n := by exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) x.htd)
    have h2 : 1 / (x.n : ℝ) ≤ ε / 2 := by
      have h := (div_le_iff₀ hε).1 htε
      rw [div_le_iff₀ hnR]
      nlinarith only [h, mul_le_mul_of_nonneg_right tn hε.le]
    rw [kap, ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 s1) φ.1.le)]
    calc _ ≤ (1 / (x.n : ℝ)) * 1 :=
      mul_le_mul h1 (φ.2.trans (by norm_num)) φ.1.le (by positivity)
      _ ≤ _ := by simpa using h2
  have hk : |knorm x.d (Last.ind F) - sig x * phi 0| ≤ ε :=
    (abs_sub_le _ _ _).trans (by linarith)
  have hcut := cut_small hr x K hw8 hwr hm
  rw [mul_one_div] at hcut
  have hcut' : |((x.d : ℝ) * m / x.n - K) / ‖prefVec x.n m‖| ≤ ρ := by
    have t0 : (0 : ℝ) < x.t := by linarith
    have hs := mul_le_mul_of_nonneg_left zt (show 0 ≤ 2 + 3 * (r : ℝ) ^ 2 by positivity)
    simp only [mul_one_div] at hs
    rw [le_div_iff₀ t0] at hs
    have h := (div_le_iff₀ ρ0).1 htρ
    have hh : (2 + 3 * (r : ℝ) ^ 2) * ((x.t : ℝ) / √x.w) * x.t ≤ ρ * x.t :=
      hs.trans (by rwa [mul_comm ρ])
    exact hcut.trans (le_of_mul_le_mul_right hh t0)
  have hblock := block_half_dist hd hdn hm0 hmn p0 pg up ha γ0 ρ0 hcut'
  have hnrm : ‖(WithLp.toLp 2 a : Eucl x.n) + unitPref x.n m‖ ^ 2 / ρ ^ 2 ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (norm_nonneg _) ((hu m mδ).trans νR) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
    nlinarith only [hh]
  have hρ' : 2 * ρ / p₀ = ε / 8 := by dsimp [ρ]; field_simp <;> norm_num
  have hγ' : 20 * γ / p₀ ≤ ε / 8 := by
    rw [div_le_iff₀ p0]
    nlinarith only [hγ, eR]
  have htri : (E x.d fun X => |Last.ind F X - Last.ind (Last.block x.n x.d m K) X|) ≤
      E x.d (fun X => |Last.ind F X - half a X|) +
        E x.d (fun X => |half a X - Last.ind (Last.block x.n x.d m K) X|) := by
    rw [← E_add]
    exact E_mono fun X _ => abs_sub_le _ _ _
  have hF := (htri.trans (by linarith) : (E x.d fun X => |Last.ind F X - Last.ind (Last.block x.n x.d m K) X|) ≤ ε)
  rw [E_symmDiff hs (block_sized x K)] at hF
  exact ⟨hk, hF, fun j hj => (hu j hj).trans νE⟩

end Locate
