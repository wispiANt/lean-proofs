module

public import Joined.Location.BenchmarkAtomBound
public import Joined.Location.BenchmarkBand
public import Joined.Location.BenchmarkRanks

@[expose] public section

namespace Window.Location

open Finset

/-- Finite midpoint lower benchmark for a central band ending at K.
The right endpoint is exactly the standardized rank K+½. -/
theorem benchmark_location_finite (a : Parameters) (K N : ℕ) (σ R : ℝ)
    (ha : a.Valid) (hK : K ≤ a.d) (hmn : width a K < a.n)
    (hN : N ≤ K+1) (hσ : 0 < σ) (hR : 1 ≤ R) (hsmall : 100*R^3 ≤ σ)
    (D : Family a.n) (hA : Admissible a D) (hD : DominatesBlocks a D) :
    let m := width a K
    let x := (m : ℝ) / a.n
    let μ := (a.d : ℝ)*x
    let b := ((K : ℝ) + 1/2 - μ)/σ
    let l := b - (N : ℝ)/σ
    let κ := (1-2*a.p)*(1-2*x)/(6*σ)
    σ^2 = (a.d : ℝ)*x*(1-a.p)*(1-x) → |b| ≤ R → |l| ≤ R →
    _root_.Location.benchmarkPrimitive κ b - _root_.Location.benchmarkPrimitive κ l -
        N * (40*R^6/σ^3) ≤
      Real.sqrt (2*Real.pi) * expectation (slice a.n a.d) (familyTest D) := by
  classical
  intro m x μ b l κ hV hb hl
  have hd₀ : 0 < a.d := by
    by_contra! h
    have h' : a.d = 0 := by omega
    -- A zero sample has zero benchmark variance.
    rw [h'] at hV
    norm_num at hV
    exact hσ.ne' hV
  have htd := ha.2.2
  have ht : 0 < a.t := ha.2.1
  have hd : a.d < a.n := by omega
  have hm₀ : 0 < m := ht.trans_le (Nat.le_add_right ..)
  have hn : 0 < a.n := hm₀.trans hmn
  have hn' : (0 : ℝ) < a.n := by exact_mod_cast hn
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hR₃ : R ≤ R^3 := by
    nlinarith only [mul_nonneg hR₀ (sub_nonneg.mpr ((sq_le_sq₀ zero_le_one hR₀).2 hR))]
  have hσR : R ≤ σ/2 := by linarith only [hsmall, hR₃, hR₀]
  have hp : a.p ∈ Set.Ioo 0 1 := ⟨div_pos (by exact_mod_cast hd₀) hn',
    (div_lt_one hn').mpr (by exact_mod_cast hd)⟩
  have hx : x ∈ Set.Ioo 0 1 := ⟨div_pos (by exact_mod_cast hm₀) hn',
    (div_lt_one hn').mpr (by exact_mod_cast hmn)⟩
  have hdEq : (a.d : ℝ) = a.n * a.p := by unfold Parameters.p; field_simp
  have hmEq : (m : ℝ) = a.n * x := by dsimp [x]; field_simp
  have hp₁ : 0 < 1-a.p := sub_pos.mpr hp.2
  have hx₁ : 0 < 1-x := sub_pos.mpr hx.2
  have hV' : σ^2 = (a.n : ℝ)*a.p*(1-a.p)*x*(1-x) := by rw [hV, hdEq]; ring
  have hb' : l + (N : ℝ)*(1/σ) = b := by dsimp [l]; ring
  have hκ : |κ| ≤ 1 := by
    have h₁ : |1-2*a.p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h₂ : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp [κ]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 6*σ)]
    apply (div_le_one (by positivity)).2
    have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (show 0 ≤ (1 : ℝ) by norm_num)
    linarith only [hh, hsmall, hR₃, hR]
  have hM : ∀ t ∈ Set.Icc l (l + (N : ℝ)*(1/σ)),
      |iteratedDeriv 2 (_root_.Location.benchmarkIntegrand κ) t| ≤ 28*R^6 := by
    rw [hb']
    intro t ht
    have ht' : |t| ≤ R := abs_le.mpr ⟨(abs_le.mp hl).1.trans ht.1, ht.2.trans (abs_le.mp hb).2⟩
    apply (_root_.Location.benchmark_integrand_second_deriv_le κ t R ht').trans
    have hpow (j : ℕ) (hj : j ≤ 6) : R^j ≤ R^6 := pow_le_pow_right₀ hR hj
    have hpos : 0 ≤ R^5+10*R^3+15*R := by positivity
    have hc := mul_le_mul_of_nonneg_right hκ hpos
    nlinarith only [hpow 2 (by decide), hpow 0 (by decide), hpow 5 (by decide),
      hpow 3 (by decide), hpow 1 (by decide), hc]
  let j₀ := K+1-N
  have hNl : j₀+N = K+1 := Nat.sub_add_cancel hN
  have hMcount : K ≤ m := by
    unfold m width
    have hr : 1 ≤ a.r := (by decide : 1 ≤ 3).trans ha.1
    exact (Nat.le_mul_of_pos_left K (show 0 < a.r from hr)).trans (Nat.le_add_left _ _)
  have hAtom (i : ℕ) (hi : i < N) :
      (1/σ) * _root_.Location.benchmarkIntegrand κ (l+((i : ℝ)+1/2)*(1/σ)) - 36*R^6/σ^3 ≤
        benchmarkRankWeight a m (j₀+i) := by
    let k := j₀+i
    let y := l+((i : ℝ)+1/2)*(1/σ)
    have hk₀ : k ≤ K := by dsimp [k]; omega
    have hk : k ≤ m := hk₀.trans hMcount
    have hkd : k ≤ a.d := hk₀.trans hK
    have hy₀ : l ≤ y := by dsimp [y]; exact le_add_of_nonneg_right (by positivity)
    have hi' : (i : ℝ) + 1/2 ≤ N := by
      have h : (i : ℝ)+1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hi)
      linarith only [h]
    have hy₁ : y ≤ b := by
      rw [← hb']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hi' (show 0 ≤ 1/σ by positivity))
    have hy : |y| ≤ R := abs_le.mpr ⟨(abs_le.mp hl).1.trans hy₀, hy₁.trans (abs_le.mp hb).2⟩
    have hkEq : (k : ℝ) = (a.n : ℝ)*a.p*x + σ*y := by
      have hNL : (j₀ : ℝ)+(N : ℝ) = (K : ℝ)+1 := by exact_mod_cast hNl
      dsimp [k,y,l,b,μ]
      rw [← hdEq]
      push_cast
      field_simp
      linarith only [hNL]
    have hmean : σ^2 ≤ (a.n : ℝ)*(1-a.p)*(1-x) := by
      rw [hV']
      calc
        _ = ((a.n : ℝ)*(1-a.p)*(1-x))*(a.p*x) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((mul_le_mul_of_nonneg_right hp.2.le hx.1.le).trans (by simpa using hx.2.le))
    have hout : a.d-k ≤ a.n-m := by
      have hh : ((a.d-k : ℕ) : ℝ) ≤ ((a.n-m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkd,Nat.cast_sub hmn.le,hdEq,hmEq,hkEq]
        have hy' : -R ≤ y := (abs_le.mp hy).1
        nlinarith only [hmean, mul_le_mul_of_nonneg_left hy' hσ.le,
          mul_le_mul_of_nonneg_left hσR hσ.le, sq_nonneg σ]
      exact_mod_cast hh
    have h := _root_.Location.benchmark_band_scaled_atom a.n m a.d k a.p x σ R y hn hmn hd hk hkd hout
      hp hx hmEq hdEq hkEq hV' hσ hR hsmall hy
    have hh := (abs_le.mp h).1
    change -(36*R^6/σ^3) ≤
      benchmarkRankWeight a m k - (1/σ) * _root_.Location.benchmarkIntegrand κ y at hh
    linarith only [hh]
  have hsum := _root_.Location.benchmark_sum_lower
    (fun i => benchmarkRankWeight a m (j₀+i)) l (1/σ) κ (28*R^6) (36*R^6/σ^3)
      N (by positivity) (by positivity) hM hAtom
  rw [hb'] at hsum
  have hsum' := benchmark_rank_band_le_family a K j₀ N hNl.le hK hmn.le D hA hD
  calc
    _ ≤ _root_.Location.benchmarkPrimitive κ b - _root_.Location.benchmarkPrimitive κ l -
        N * (36*R^6/σ^3 + (28*R^6)*(1/σ)^3/8) := by
      have hE : 36*R^6/σ^3 + (28*R^6)*(1/σ)^3/8 ≤ 40*R^6/σ^3 := by
        field_simp
        linarith only [pow_nonneg hR₀ 6]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)) _
    _ ≤ _ := hsum.trans hsum'

end Window.Location
