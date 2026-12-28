module

public import Joined.CrossingAtoms
public import Joined.CrossingSequence
public import Joined.DriftNumerics

@[expose] public section

open Filter Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 1200000 in
private theorem strongDrift_at {a : Parameters} {K b s' : ℕ}
    (hv : a.Valid) (hu : 0 ≤ a.u) (hK : K ≤ a.d)
    (hm : width a K < a.n) (hb : b ≤ a.r)
    (δ G : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hG : 0 < G)
    (hr : 256 ≤ (a.r : ℝ) * δ) (hbigK : 4096 ≤ K)
    (hbigg : 4096 ≤ (Split.pure a K).g)
    (hgK : (K : ℝ) ≤ G * (Split.pure a K).g)
    (hsmall : (Split.pure a K).α + (Split.pure a K).β ≤ 1 / 256)
    (hα : δ * ((Split.pure a K).α + (Split.pure a K).β) ≤ (Split.pure a K).α)
    (hβ : δ * ((Split.pure a K).α + (Split.pure a K).β) ≤ (Split.pure a K).β)
    (hP : 8 * (1 + 8 * G) ≤ (Split.pure a K).P)
    (hPg : 3 * G ≤ (Split.pure a K).P)
    (hellP : 1 ≤ (shiftedSplit a K b).ell * (shiftedSplit a K b).P)
    (hs' : (s' : ℝ) * (shiftedSplit a K b).ell ≤ 1) :
    StrongDriftNumbers (shiftedSplit a K b) s' (δ / 16) := by
  let p := Split.pure a K
  let v := shiftedSplit a K b
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hgpos : (0 : ℝ) < p.g := by
    exact_mod_cast (show 0 < p.g by have : 4096 ≤ p.g := hbigg; omega)
  have hrg₀ : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by have := hv.1; omega)
  have hr₆₄ : (64 : ℝ) ≤ a.r := by
    nlinarith only [hr, mul_le_mul_of_nonneg_left hδ₁ hrg₀.le]
  have hNN₀ : (0 : ℝ) < p.N := by
    exact_mod_cast Nat.sub_pos_of_lt hm
  have hmp : (a.r : ℝ) * K ≤ p.m := by
    exact_mod_cast (show a.r * K ≤ width a K by unfold width; omega)
  have hmp₀ : (0 : ℝ) < p.m := (mul_pos hrg₀ hKpos).trans_le hmp
  have hα₀ : 0 ≤ p.α := by
    unfold Split.α Split.a
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((div_le_one hmp₀).mpr hmp)
  have hNrg : (p.N : ℝ) ≤ (a.r : ℝ) * p.g := by
    have hNat : a.n ≤ a.r * a.d := by
      unfold Parameters.u at hu
      exact_mod_cast (sub_nonneg.mp hu)
    have hdiff : a.r * a.d = a.r * K + a.r * p.g := by
      unfold p Split.pure Split.g
      rw [← Nat.mul_add, Nat.add_sub_of_le hK]
    exact_mod_cast (show p.N ≤ a.r * p.g by change a.n - width a K ≤ _; unfold width; omega)
  have hβ₀ : 0 ≤ p.β := by
    unfold Split.β Split.e
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((le_div_iff₀ hNN₀).mpr (by simpa using hNrg))
  have hrgN : (a.r : ℝ) * p.g ≤ (9 / 8) * p.N := by
    have h : p.β ≤ 1 / 8 := by linarith only [hsmall, hα₀]
    unfold Split.β Split.e at h
    rw [← mul_div_assoc] at h
    apply (div_le_iff₀ hNN₀).mp
    linarith only [h]
  have hbR : (b : ℝ) ≤ a.r := by exact_mod_cast hb
  have hbRG : (b : ℝ) ≤ (a.r : ℝ) * p.g / 64 := by
    have hgR : (64 : ℝ) ≤ p.g := by exact_mod_cast (show 64 ≤ p.g by have : 4096 ≤ p.g := hbigg; omega)
    nlinarith only [hbR, mul_le_mul_of_nonneg_left hgR hrg₀.le]
  have hbN : (b : ℝ) < p.N := by
    nlinarith only [hbRG, hrgN, hNN₀]
  have hbn : b < p.N := by exact_mod_cast hbN
  have hm' : width a K + b < a.n := by
    change b < a.n - width a K at hbn
    omega
  have hNN : (p.N : ℝ) = (v.N : ℝ) + b := by
    exact_mod_cast (show p.N = v.N + b by
      change a.n - width a K = a.n - (width a K + b) + b; omega)
  have hN' : (0 : ℝ) < v.N := by linarith only [hNN, hbN]
  have hrgNV : (3 / 4) * ((a.r : ℝ) * p.g) ≤ (v.N : ℝ) := by
    linarith only [hbRG, hrgN, hNN, mul_pos hrg₀ hgpos]
  obtain ⟨hαup, hαdiff, hβup, hβdiff⟩ := shifted_imbalance_change K b
    (by exact_mod_cast hrg₀) (by exact_mod_cast hKpos) hb hm'
    (by linarith only [hrgN, hNN₀]) (by linarith only [hrgNV, hN'])
  change p.α ≤ v.α at hαup
  change p.β ≤ v.β at hβup
  change v.α - p.α ≤ 1 / (K : ℝ) at hαdiff
  change v.β - p.β ≤ 8 / (p.g : ℝ) at hβdiff
  have hKreal : (4096 : ℝ) ≤ K := by exact_mod_cast hbigK
  have hgreal : (4096 : ℝ) ≤ p.g := by exact_mod_cast hbigg
  have hinvK : 1 / (K : ℝ) ≤ 1 / 4096 := by
    apply (div_le_iff₀ hKpos).mpr
    linarith only [hKreal]
  have hinvg : 8 / (p.g : ℝ) ≤ 8 / 4096 := by
    apply (div_le_iff₀ hgpos).mpr
    linarith only [hgreal]
  have hsmall' : v.α + v.β ≤ 1 / 128 := by
    linarith only [hsmall, hαdiff, hβdiff, hinvK, hinvg]
  have hvα : 0 ≤ v.α := hα₀.trans hαup
  have hvβ : 0 ≤ v.β := hβ₀.trans hβup
  have ham : (0 : ℝ) < v.m := by
    exact_mod_cast (show 0 < width a K + b by
      have hh : 0 < p.m := by exact_mod_cast hmp₀
      change 0 < width a K at hh
      omega)
  have har : 0 < v.a := div_pos hKpos ham
  have her : 0 < v.e := div_pos hgpos hN'
  have har_le : v.a ≤ 1 / (a.r : ℝ) := by
    have h := hvα
    unfold Split.α at h
    exact (le_div_iff₀ hrg₀).mpr (by linarith only [h])
  have her_le : v.e ≤ 2 / (a.r : ℝ) := by
    have h : v.β ≤ 1 := by linarith only [hsmall', hvα]
    unfold Split.β at h
    exact (le_div_iff₀ hrg₀).mpr (by linarith only [h])
  have he16 : 2 / (a.r : ℝ) ≤ 1 / 8 := by
    apply (div_le_iff₀ hrg₀).mpr
    linarith only [hr₆₄]
  have ha8 : v.a ≤ 1 / 8 := har_le.trans
    ((div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hrg₀.le).trans he16)
  have he8 : v.e ≤ 1 / 8 := her_le.trans he16
  obtain ⟨hell₀, hell_bd⟩ := ell_le_four_imbalance v
    ⟨har, ha8.trans_lt (by norm_num)⟩ ⟨her, he8.trans_lt (by norm_num)⟩ hvα hvβ
    (by unfold Split.α at hsmall'; linarith only [hsmall', hvβ])
    (he8.trans (by norm_num))
  have hell : 0 < v.ell := by
    by_contra! h
    have hz : v.ell = 0 := le_antisymm h hell₀
    rw [hz, zero_mul] at hellP
    norm_num at hellP
  have hPpos : 0 < p.P := Real.sqrt_pos.mpr hKpos
  have hPP : p.P * p.P = K := by
    exact Real.mul_self_sqrt hKpos.le
  have hsP : (s' : ℝ) ≤ p.P := by
    apply le_of_mul_le_mul_right _ hell
    calc
      (s' : ℝ) * v.ell ≤ 1 := hs'
      _ ≤ p.P * v.ell := by
        rw [mul_comm]
        exact hellP
  have hsK : s' ≤ K := by
    have hh : p.P ≤ K := by
      have hh' : (1 : ℝ) ≤ p.P := by
        apply (Real.le_sqrt (by norm_num) hKpos.le).mpr
        linarith only [hKreal]
      nlinarith only [hPP, mul_le_mul_of_nonneg_right hh' hPpos.le]
    exact_mod_cast hsP.trans hh
  have hsG : (s' : ℝ) ≤ (p.g : ℝ) / 3 := by
    have h := mul_le_mul_of_nonneg_right hPg hPpos.le
    rw [mul_assoc, hPP] at h
    have h' : 3 * p.P ≤ (p.g : ℝ) := by
      apply le_of_mul_le_mul_left _ hG
      calc
        G * (3 * p.P) = 3 * G * p.P := by ring
        _ ≤ K := by simpa only [mul_assoc] using h
        _ ≤ G * p.g := hgK
    exact hsP.trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by linarith only [h']))
  have houtmean : ((a.r : ℝ) * ((p.g : ℝ) + s')) ≤ 2 * v.N := by
    have h := mul_le_mul_of_nonneg_left hsG hrg₀.le
    linarith only [h, hrgNV]
  have hfit : v.g + s' ≤ v.N := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ a.r by linarith only [hr₆₄])
      (show (0 : ℝ) ≤ (p.g : ℝ) + s' by positivity)
    have hh : (p.g : ℝ) + s' ≤ (v.N : ℝ) := by linarith only [h, houtmean]
    exact_mod_cast hh
  have hq : ((a.r - 1 : ℕ) : ℝ) ≤ a.r := by exact_mod_cast Nat.sub_le a.r 1
  have hinside : ((a.r - 1 : ℕ) : ℝ) * ((v.K - s' : ℕ) : ℝ) / v.m ≤ 2 := by
    apply (div_le_iff₀ ham).mpr
    have h₁ : ((v.K - s' : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K s'
    have h₂ := mul_le_mul hq h₁ (by positivity) hrg₀.le
    have h₃ : (p.m : ℝ) ≤ v.m := by
      exact_mod_cast (show width a K ≤ width a K + b by omega)
    linarith only [h₂, h₃, hmp, ham]
  have houtside : ((a.r - 1 : ℕ) : ℝ) * ((v.g + s' : ℕ) : ℝ) / v.N ≤ 2 := by
    apply (div_le_iff₀ hN').mpr
    push_cast
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans houtmean
  have hdiff : v.α + v.β - (p.α + p.β) ≤ (1 + 8 * G) / (K : ℝ) := by
    have h : 8 / (p.g : ℝ) ≤ (8 * G) / (K : ℝ) := by
      apply (div_le_div_iff₀ hgpos hKpos).mpr
      nlinarith only [hgK]
    rw [add_div]
    linarith only [h, hαdiff, hβdiff]
  have hdiff' : (1 + 8 * G) / (K : ℝ) ≤ v.ell / 8 := by
    have hh := mul_le_mul_of_nonneg_right hP hPpos.le
    have h₁ : 8 * (1 + 8 * G) * p.P ≤ K := hh.trans_eq hPP
    have h₂ : (K : ℝ) ≤ v.ell * K * p.P := by
      have hpv : 1 ≤ v.ell * p.P := hellP
      nlinarith only [mul_le_mul_of_nonneg_right hpv hKpos.le]
    have h₃ : 8 * (1 + 8 * G) ≤ v.ell * K := by
      exact le_of_mul_le_mul_right (h₁.trans h₂) hPpos
    apply (div_le_iff₀ hKpos).mpr
    linarith only [h₃]
  have hdrift : v.ell / 8 ≤ p.α + p.β := by
    linarith only [hell_bd, hdiff, hdiff']
  have hδα : (δ / 16) * v.ell + (δ / 16) * v.ell ≤ v.α := by
    nlinarith only [mul_le_mul_of_nonneg_left hdrift hδ.le, hα, hαup]
  have hδβ : (δ / 16) * v.ell + (δ / 16) * v.ell ≤ v.β := by
    nlinarith only [mul_le_mul_of_nonneg_left hdrift hδ.le, hβ, hβup]
  have hθ : 8 * v.ell ≤ 1 / 2 := by linarith only [hell_bd, hsmall']
  have hrate : 2 / (a.r : ℝ) ≤ (δ / 16) / 8 := by
    apply (div_le_iff₀ hrg₀).mpr
    nlinarith only [hr]
  have hsl : (δ / 16) * v.ell ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hδ₁ hell.le, hθ]
  refine ⟨by exact hm'.le, hK, by change 8 ≤ K; omega, by change 8 ≤ p.g; have : 4096 ≤ p.g := hbigg; omega,
    hsK, hfit, hinside, houtside, har, ha8, her, he8, hell, hθ, hsl, hδα, hδβ, ?_, ?_⟩
  · have hh : |8 * v.ell| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith only [hθ]
    have hm := (bernoulliLogMGF_bounds v.a (8 * v.ell)
      ⟨har.le, ha8.trans (by norm_num)⟩ hh).2
    have hrate' : v.a ≤ (δ / 16) / 8 := har_le.trans
      ((div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hrg₀.le).trans hrate)
    nlinarith only [hm, mul_le_mul_of_nonneg_right hrate' (sq_nonneg (8 * v.ell))]
  · have hh : |-(8 * v.ell)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith only [hθ]
    have hm := (bernoulliLogMGF_bounds v.e (-(8 * v.ell))
      ⟨her.le, he8.trans (by norm_num)⟩ hh).2
    nlinarith only [hm, mul_le_mul_of_nonneg_right (her_le.trans hrate)
      (sq_nonneg (-(8 * v.ell)))]


private theorem pure_imbalances_nonnegative {a : Parameters} {K : ℕ}
    (hv : a.Valid) (hu : 0 ≤ a.u) (hK : K ≤ a.d) (hm : width a K < a.n) :
    0 ≤ (Split.pure a K).α ∧ 0 ≤ (Split.pure a K).β := by
  let p := Split.pure a K
  have hmp : (a.r : ℝ) * K ≤ p.m := by
    exact_mod_cast (show a.r * K ≤ width a K by unfold width; omega)
  have hm₀ : (0 : ℝ) < p.m := by
    exact_mod_cast (show 0 < width a K by have := hv.2.1; unfold width; omega)
  have hn₀ : (0 : ℝ) < p.N := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hNrg : (p.N : ℝ) ≤ (a.r : ℝ) * p.g := by
    have hNat : a.n ≤ a.r * a.d := by
      unfold Parameters.u at hu
      exact_mod_cast (sub_nonneg.mp hu)
    have hdiff : a.r * a.d = a.r * K + a.r * p.g := by
      unfold p Split.pure Split.g
      rw [← Nat.mul_add, Nat.add_sub_of_le hK]
    exact_mod_cast (show p.N ≤ a.r * p.g by change a.n - width a K ≤ _; unfold width; omega)
  constructor
  · change 0 ≤ 1 - (a.r : ℝ) * ((K : ℝ) / p.m)
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((div_le_one hm₀).mpr hmp)
  · change 0 ≤ (a.r : ℝ) * ((p.g : ℝ) / p.N) - 1
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((le_div_iff₀ hn₀).mpr (by simpa using hNrg))

set_option maxHeartbeats 1000000 in

theorem rank_tail_strong_drift (c₁ : ℝ) (hc₁ : 0 < c₁) : Stmt_22_3c c₁ := by
  obtain ⟨C, hC, hseq⟩ := crossing_sequence_of_numbers
  refine ⟨C, hC, ?_⟩
  intro s K b s' hsetting hb v hellP hp hs'
  obtain ⟨hbase, hr, _, hwidth, hA, _⟩ := hsetting
  let p i := Split.pure (s.params i) (K i)
  obtain ⟨hK, hg, hsmall, hcomp⟩ := hA
  have hnon : ∀ᶠ i in atTop, 0 ≤ (p i).α ∧ 0 ≤ (p i).β := by
    filter_upwards [hbase, hwidth] with i H W
    exact pure_imbalances_nonnegative H.1 H.2.2.1 W.1 W.2
  have hcompare : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ᶠ i in atTop, (p i).α ≤ C * (p i).β ∧ (p i).β ≤ D * (p i).α := by
    rcases hcomp with hratio | ⟨⟨⟨C, hC', hc⟩, ⟨D, hD, hd⟩⟩, _⟩
    · refine ⟨2, 2, by norm_num, by norm_num, ?_⟩
      have hlo := (tendsto_order.mp hratio).1 (1 / 2) (by norm_num)
      have hhi := (tendsto_order.mp hratio).2 2 (by norm_num)
      filter_upwards [hlo, hhi, hnon] with i hl hh hn
      have hβpos : 0 < (p i).β := by
        by_contra! hno
        have hzero := le_antisymm hno hn.2
        change 1 / 2 < (p i).α / (p i).β at hl
        rw [hzero, div_zero] at hl
        norm_num at hl
      have hL := (lt_div_iff₀ hβpos).mp hl
      have hH := (div_lt_iff₀ hβpos).mp hh
      exact ⟨hH.le, by linarith only [hL]⟩
    · refine ⟨C, D, hC', hD, ?_⟩
      filter_upwards [hc, hd, hnon] with i hci hdi hn
      change |(p i).α| ≤ C * |(p i).β| at hci
      change |(p i).β| ≤ D * |(p i).α| at hdi
      exact ⟨by simpa only [abs_of_nonneg hn.1, abs_of_nonneg hn.2] using hci,
        by simpa only [abs_of_nonneg hn.1, abs_of_nonneg hn.2] using hdi⟩
  obtain ⟨A, B, hA₀, hB₀, hAB⟩ := hcompare
  let δ : ℝ := 1 / (2 + A + B)
  have hden : 0 < 2 + A + B := by linarith only [hA₀, hB₀]
  have hδ : 0 < δ := div_pos (by norm_num) hden
  have hδ₁ : δ ≤ 1 := (div_le_one hden).mpr (by linarith only [hA₀, hB₀])
  have hδ' : ∀ᶠ i in atTop,
      δ * ((p i).α + (p i).β) ≤ (p i).α ∧
        δ * ((p i).α + (p i).β) ≤ (p i).β := by
    filter_upwards [hAB, hnon] with i h h0
    dsimp only [δ]
    simp only [one_div, ← div_eq_inv_mul]
    exact ⟨(div_le_iff₀ hden).mpr (by nlinarith only [h.2, h0.1, hA₀]),
      (div_le_iff₀ hden).mpr (by nlinarith only [h.1, h0.2, hB₀])⟩
  refine hseq s K b s' (δ / 16) (by positivity) ?_ hr hb hp hs' ?_
  · filter_upwards [hbase] with i H
    exact ⟨H.1, H.2.2.2.2.1, H.2.2.2.2.2.1⟩
  · let G := 1 / c₁
    have hG : 0 < G := by unfold G; positivity
    obtain ⟨R, hR⟩ := exists_nat_gt (256 / δ)
    obtain ⟨T, hT⟩ := exists_nat_gt
      (max (4096 * G) (max ((8 * (1 + 8 * G)) ^ 2) ((3 * G) ^ 2)))
    have hri := (tendsto_atTop.mp hr) R
    have hKi := (tendsto_atTop.mp hK) (max T 4096)
    have hsmalli := (tendsto_order.mp hsmall).2 (1 / 256) (by norm_num)
    have hbi := hb 1 (by norm_num)
    have hPi := (tendsto_atTop.mp hellP) 1
    have hsi := (tendsto_order.mp hs').2 1 (by norm_num)
    filter_upwards [hbase, hwidth, hri, hKi, hsmalli, hg, hbi, hPi, hsi, hδ'] with
      i H W HR HK Hsmall HG HB HP HS HD
    have hb' : b i ≤ (s.params i).r := by
      have hh : (b i : ℝ) ≤ ((s.params i).r : ℝ) := by
        simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul] using HB
      exact_mod_cast hh
    have hR' : (R : ℝ) ≤ (s.params i).r := by exact_mod_cast HR
    have hr' : 256 ≤ ((s.params i).r : ℝ) * δ :=
      ((div_lt_iff₀ hδ).mp hR).le.trans (mul_le_mul_of_nonneg_right hR' hδ.le)
    have hT' : (T : ℝ) ≤ K i := by exact_mod_cast (le_max_left T 4096 |>.trans HK)
    have hgK : (K i : ℝ) ≤ G * (p i).g := by
      unfold G
      rw [one_div, ← div_eq_inv_mul]
      exact (le_div_iff₀ hc₁).mpr (by linarith only [HG])
    have hBg : (4096 : ℝ) ≤ (p i).g := by
      apply le_of_mul_le_mul_left _ hG
      calc
        G * 4096 = 4096 * G := mul_comm _ _
        _ ≤ T := ((le_max_left _ _).trans hT.le)
        _ ≤ K i := hT'
        _ ≤ G * (p i).g := hgK
    have hpK : 8 * (1 + 8 * G) ≤ (p i).P := by
      unfold p Split.P Split.pure
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans (hT.le.trans hT')))
    have hpG : 3 * G ≤ (p i).P := by
      unfold p Split.P Split.pure
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr
        ((le_max_right _ _).trans ((le_max_right _ _).trans (hT.le.trans hT')))
    exact strongDrift_at H.1 H.2.2.1 W.1 W.2 hb' δ G hδ hδ₁ hG hr'
      ((le_max_right _ _).trans HK) (by exact_mod_cast hBg) hgK Hsmall.le
      HD.1 HD.2 hpK hpG HP HS.le

end WindowRanks
