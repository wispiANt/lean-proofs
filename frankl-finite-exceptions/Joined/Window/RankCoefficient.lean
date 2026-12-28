module

public import Joined.Window.LogRate
public import Joined.Window.RankExpansion

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window

private theorem reciprocal_rate_gap {x y : ℝ} (hx : x ≤ 1 / 2) (hy : y ≤ 1 / 2) :
    |1 / (1 - x) - 1 / (1 - y)| ≤ 4 * |x - y| := by
  have hx' : 0 < 1 - x := by linarith
  have hy' : 0 < 1 - y := by linarith
  rw [div_sub_div _ _ hx'.ne' hy'.ne', abs_div, abs_of_pos (mul_pos hx' hy')]
  rw [show (1 : ℝ) * (1 - y) - (1 - x) * 1 = x - y by ring]
  apply (div_le_iff₀ (mul_pos hx' hy')).mpr
  have h : (1 / 2 : ℝ) * (1 / 2) ≤ (1 - x) * (1 - y) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) hx'.le
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (x - y))]

theorem rank_coefficient_error {a : Parameters} (b : Split a)
    (hr : (2 : ℝ) ≤ a.r) (hk : 0 < (b.K : ℝ)) (hg : 0 < (b.g : ℝ))
    (hm : 0 < (b.m : ℝ)) (hN : 0 < (b.N : ℝ))
    (hA : b.a ≤ 1 / 2) (hE : b.e ≤ 1 / 2) :
    |(1 / ((b.m : ℝ) - b.K) + 1 / (b.g : ℝ) + 1 / (b.K : ℝ) +
      1 / ((b.N : ℝ) - b.g)) - b.cStar / b.K| ≤
        4 * ((|b.α| / (a.r : ℝ)) / b.K + (|b.β| / (a.r : ℝ)) / b.g) := by
  have hr' : 0 < (a.r : ℝ) := by linarith
  have ha' : (0 : ℝ) < 1 - b.a := by linarith
  have he' : (0 : ℝ) < 1 - b.e := by linarith
  have hr₂ : 1 / (a.r : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hr
  have hQ : (0 : ℝ) < 1 - 1 / (a.r : ℝ) := by linarith
  have hAu : (1 - b.a) * b.m = (b.m : ℝ) - b.K := by
    unfold Split.a
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hm.ne']
  have hEv : (1 - b.e) * b.N = (b.N : ℝ) - b.g := by
    unfold Split.e
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
  have hU : 1 / ((b.m : ℝ) - b.K) + 1 / (b.K : ℝ) = (1 / (1 - b.a)) / b.K := by
    have hu' : (0 : ℝ) < (b.m : ℝ) - b.K := hAu ▸ mul_pos ha' hm
    unfold Split.a
    field_simp [hu'.ne']
    ring
  have hV : 1 / ((b.N : ℝ) - b.g) + 1 / (b.g : ℝ) = (1 / (1 - b.e)) / b.g := by
    have hv' : (0 : ℝ) < (b.N : ℝ) - b.g := hEv ▸ mul_pos he' hN
    unfold Split.e
    field_simp [hv'.ne']
    ring
  have hα : |b.a - 1 / (a.r : ℝ)| = |b.α| / a.r := by
    calc
      _ = |-(b.a - 1 / (a.r : ℝ))| := (abs_neg _).symm
      _ = |b.α / (a.r : ℝ)| := by congr 1; unfold Split.α; field_simp; ring
      _ = _ := by rw [abs_div, abs_of_pos hr']
  have hβ : |b.e - 1 / (a.r : ℝ)| = |b.β| / a.r := by
    calc
      _ = |b.β / (a.r : ℝ)| := by congr 1; unfold Split.β; field_simp
      _ = _ := by rw [abs_div, abs_of_pos hr']
  have heq :
      (1 / ((b.m : ℝ) - b.K) + 1 / (b.g : ℝ) + 1 / (b.K : ℝ) +
        1 / ((b.N : ℝ) - b.g)) - b.cStar / b.K =
      (1 / (1 - b.a) - 1 / (1 - 1 / (a.r : ℝ))) / b.K +
        (1 / (1 - b.e) - 1 / (1 - 1 / (a.r : ℝ))) / b.g := by
    have hAux : b.cStar / b.K =
        (1 / (1 - 1 / (a.r : ℝ))) / b.K + (1 / (1 - 1 / (a.r : ℝ))) / b.g := by
      unfold Split.cStar
      field_simp
    rw [hAux]
    have hUV : 1 / ((b.m : ℝ) - b.K) + 1 / (b.g : ℝ) + 1 / (b.K : ℝ) +
        1 / ((b.N : ℝ) - b.g) =
        (1 / ((b.m : ℝ) - b.K) + 1 / (b.K : ℝ)) +
        (1 / ((b.N : ℝ) - b.g) + 1 / (b.g : ℝ)) := by ring
    rw [hUV, hU, hV]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hk, abs_of_pos hg]
  have h₁ := reciprocal_rate_gap hA hr₂
  have h₂ := reciprocal_rate_gap hE hr₂
  rw [hα] at h₁
  rw [hβ] at h₂
  calc
    _ ≤ (4 * (|b.α| / (a.r : ℝ))) / b.K +
        (4 * (|b.β| / (a.r : ℝ))) / b.g :=
      add_le_add (div_le_div_of_nonneg_right h₁ hk.le) (div_le_div_of_nonneg_right h₂ hg.le)
    _ = _ := by ring


theorem finite_rank_expansion_paper {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hr : (2 : ℝ) ≤ a.r) (hA : b.a ≤ 1 / 2) (hE : b.e ≤ 1 / 2)
    (hα : 0 ≤ b.α) (hβ : 0 ≤ b.β) (hM : 0 < (b.m : ℝ)) (hN : 0 < (b.N : ℝ))
    (hKg : c₁ * (b.K : ℝ) ≤ b.g) (hLarge : 4 ≤ min 1 c₁ * (b.K : ℝ)) :
    let c := min 1 c₁ / 4
    let C := 4 / min 1 c₁ + 32 / (min 1 c₁)^2 + 2 * (1 + 1/c₁)
    ∀ j : ℤ, |(j : ℝ)| ≤ c * (b.K : ℝ) →
      |Real.log (b.W j / b.W 0) - b.ell * j + b.cStar * (j : ℝ)^2 / (2 * b.K)| ≤
        C * (|(j : ℝ)| / b.K + |(j : ℝ)|^3 / (b.K : ℝ)^2 +
          (b.α + b.β) * (j : ℝ)^2 / b.K) := by
  let D := min (1 : ℝ) c₁
  let C := 4/D + 32/D^2 + 2*(1 + 1/c₁)
  let d := D * (b.K : ℝ)
  let N := ⌊d/4⌋₊
  let A := 1 / ((b.m : ℝ) - b.K) + 1 / (b.g : ℝ) + 1 / (b.K : ℝ) +
    1 / ((b.N : ℝ) - b.g)
  have hD : 0 < D := lt_min zero_lt_one hc₁
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hLarge
  have hk : 0 < (b.K : ℝ) := (mul_pos_iff_of_pos_left hD).mp hd
  have hg : 0 < (b.g : ℝ) := (mul_pos hc₁ hk).trans_le hKg
  have hdk : d ≤ (b.K : ℝ) := by dsimp [d, D]; exact mul_le_of_le_one_left hk.le (min_le_left ..)
  have hdg : d ≤ (b.g : ℝ) := (mul_le_mul_of_nonneg_right (min_le_right 1 c₁) hk.le).trans hKg
  have hdu : d ≤ (b.m : ℝ) - b.K := by
    have he := (div_le_iff₀ hM).mp hA
    exact hdk.trans (by linarith)
  have hdv : d ≤ (b.N : ℝ) - b.g := by
    have he := (div_le_iff₀ hN).mp hE
    exact hdg.trans (by linarith)
  have hNN : (N : ℝ) + 1 ≤ d / 2 := by
    have hF : (N : ℝ) ≤ d/4 := Nat.floor_le (by positivity)
    linarith only [hF, hLarge]
  have he₁ : 0 ≤ 4/D := by positivity
  have he₂ : 0 ≤ 32/D^2 := by positivity
  have he₃ : 0 ≤ 2*(1+1/c₁) := by positivity
  have hCc : 2*(1+1/c₁) ≤ C := by dsimp [C]; linarith only [he₁, he₂]
  have hC₁ : 4/D ≤ C := by dsimp [C]; linarith only [he₂, he₃]
  have hC₂ : 32/D^2 ≤ C := by dsimp [C]; linarith only [he₁, he₃]
  dsimp only
  intro j hj
  change |(j : ℝ)| ≤ (D/4) * b.K at hj
  by_cases hjz : j = 0
  · subst j
    by_cases he : b.W 0 = 0
    · simp [he]
    · simp [div_self he]
  have hjN : |j| ≤ (N : ℤ) := by
    have hJ : ((j.natAbs : ℕ) : ℝ) ≤ d/4 := by
      rw [Nat.cast_natAbs]
      simpa [d, div_mul_eq_mul_div] using hj
    have hF : j.natAbs ≤ N := Nat.le_floor hJ
    rw [← Int.natCast_natAbs]
    exact_mod_cast hF
  have hL := finite_rank_expansion b hm hK d N hd hdu hdk hdg hdv hNN j hjN
  have hCoeff := rank_coefficient_error b hr hk hg hM hN hA hE
  rw [abs_of_nonneg hα, abs_of_nonneg hβ] at hCoeff
  have hr' : 0 < (a.r : ℝ) := by linarith
  have hbα : (b.α / (a.r : ℝ)) / b.K ≤ (b.α + b.β) / b.K :=
    div_le_div_of_nonneg_right ((div_le_self hα (by linarith)).trans
      (le_add_of_nonneg_right hβ)) hk.le
  have hbβ : (b.β / (a.r : ℝ)) / b.g ≤ (1 / c₁) * ((b.α + b.β) / b.K) := by
    calc
      _ ≤ (b.α + b.β) / (b.g : ℝ) := div_le_div_of_nonneg_right
        ((div_le_self hβ (by linarith)).trans (le_add_of_nonneg_left hα)) hg.le
      _ ≤ (b.α + b.β) / (c₁ * b.K) :=
        div_le_div_of_nonneg_left (add_nonneg hα hβ) (mul_pos hc₁ hk) hKg
      _ = _ := by ring
  have hCoeff' : |A - b.cStar / b.K| ≤ (4 * (1 + 1/c₁)) * ((b.α + b.β) / b.K) := by
    apply hCoeff.trans
    linarith only [hbα, hbβ]
  let J := |(j : ℝ)|
  have hJ : 0 ≤ J := abs_nonneg _
  have hJ' : 1 ≤ J := by
    have hjNabs : (1 : ℝ) ≤ (j.natAbs : ℝ) := by
      exact_mod_cast (show 1 ≤ j.natAbs from Int.natAbs_pos.mpr hjz)
    simpa [J] using hjNabs
  have hPow : (J + 1)^2 ≤ 4 * J^2 := by nlinarith only [hJ', mul_nonneg (sub_nonneg.mpr hJ') hJ]
  change |Real.log (b.W j / b.W 0) - b.ell * j + b.cStar * (j : ℝ)^2 / (2 * b.K)| ≤ _
  have he :
      Real.log (b.W j / b.W 0) - b.ell * j + b.cStar * (j : ℝ)^2 / (2 * b.K) =
      (Real.log (b.W j / b.W 0) - b.ell * j + A * (j : ℝ)^2 / 2) +
      ((b.cStar / b.K - A) * (j : ℝ)^2 / 2) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have hCorr : |(b.cStar / b.K - A) * (j : ℝ)^2 / 2| ≤
      (2 * (1 + 1/c₁)) * ((b.α + b.β) * (j : ℝ)^2 / (b.K : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (j : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
      abs_sub_comm]
    calc
      _ ≤ (4*(1+1/c₁) * ((b.α + b.β) / b.K)) * (j : ℝ)^2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff' (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hL' : |Real.log (b.W j / b.W 0) - b.ell * j + A * (j : ℝ)^2 / 2| ≤
      (4/D) * (J/b.K) + (32/D^2) * (J^3/(b.K : ℝ)^2) := by
    apply hL.trans
    change J * (4/d + 8/d^2 * (J + 1)^2) ≤ _
    calc
      _ ≤ J * (4/d + 8/d^2 * (4 * J^2)) := by gcongr
      _ = _ := by unfold d; ring
  change _ ≤ C * (J / b.K + J^3 / (b.K : ℝ)^2 +
    (b.α + b.β) * (j : ℝ)^2 / b.K)
  calc
    _ ≤ _ := add_le_add hL' hCorr
    _ ≤ C * (J / b.K) + C * (J^3 / (b.K : ℝ)^2) +
        C * ((b.α + b.β) * (j : ℝ)^2 / b.K) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hC₁ (div_nonneg hJ hk.le))
        (mul_le_mul_of_nonneg_right hC₂ (show 0 ≤ J^3 / (b.K : ℝ)^2 by positivity)))
        (mul_le_mul_of_nonneg_right hCc
          (show 0 ≤ (b.α + b.β) * (j : ℝ)^2 / b.K by positivity))
    _ = _ := by ring


theorem paper_rank_log_expansion (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s : Sequence) (K : ℕ → ℕ), s.Base → PureWidths s K → AssumptionA s K c₁ →
      let b i := Split.pure (s.params i) (K i)
      ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ c * (K i : ℝ) →
        |Real.log ((b i).W j / (b i).W 0) - (b i).ell * j +
          (b i).cStar * (j : ℝ)^2 / (2 * K i)| ≤
          C * (|(j : ℝ)| / K i + |(j : ℝ)|^3 / (K i : ℝ)^2 +
            ((b i).α + (b i).β) * (j : ℝ)^2 / K i) := by
  let D := min (1 : ℝ) c₁
  have hD : 0 < D := lt_min zero_lt_one hc₁
  refine ⟨D/4, 4/D + 32/D^2 + 2*(1+1/c₁), by positivity, by positivity,
    fun s K hs hPure hA => ?_⟩
  let b i := Split.pure (s.params i) (K i)
  have hK : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  have hDlarge := hK.eventually_ge_atTop (4/D)
  have hRate := hA.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hrLarge := hs.2.1.eventually_ge_atTop 4
  filter_upwards [hDlarge, hRate, hrLarge, hPure, hA.2.1] with i hi hri hr hP hg
  let a := s.params i
  have hD' : (4 : ℝ) ≤ D * K i := by linarith [(div_le_iff₀ hD).mp hi]
  have hM : (0 : ℝ) < (b i).m := by
    exact_mod_cast (Nat.add_pos_left (show 0 < a.t from (hs.1 i).1.2.1) _)
  have hN : (0 : ℝ) < (b i).N := by exact_mod_cast Nat.sub_pos_of_lt hP.2
  have hU : (0 : ℝ) ≤ a.u := by exact_mod_cast (hs.1 i).2.2.1
  obtain ⟨hα, hβ⟩ := width_identities (hs.1 i).1 (K i) hP.2 hP.1
  have hα₀ : 0 ≤ (b i).α := by rw [hα]; positivity
  have hβ₀ : 0 ≤ (b i).β := by rw [hβ]; positivity
  have hR : (4 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hA' : (b i).a ≤ 1/2 := by
    have h := hα₀
    unfold Split.α at h
    have hnp : 0 ≤ (b i).a := by unfold Split.a; positivity
    nlinarith
  have hE' : (b i).e ≤ 1/2 := by
    have h : (a.r : ℝ) * (b i).e ≤ 2 := by
      change (b i).α + ((a.r : ℝ) * (b i).e - 1) < 1 at hri
      linarith
    have hnp : 0 ≤ (b i).e := by unfold Split.e; positivity
    nlinarith
  exact finite_rank_expansion_paper (b i) hP.2.le hP.1 c₁ hc₁ (by linarith) hA' hE'
    hα₀ hβ₀ hM hN hg hD'

end Window
