module

public import Joined.SparseActualTail
public import Joined.SparseQuantileCandidates
public import Joined.SplitQuantileSupport
public import Joined.SplitReduction

@[expose] public section

/-! Matched-rate quantile coupling, and the full statement of Lemma 3.1. -/

open Set MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

set_option maxHeartbeats 700000 in
theorem split_quantile_matched_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (l s h y : ℕ) (z : ℝ),
      2 ≤ l → 2*h ≤ l → l ≤ 3*s → 2*s ≤ l →
      splitQuantile l h s y z →
      |(y : ℝ)-(h : ℝ)*s/l-Real.sqrt (splitMatchedVariance l s h)*z| ≤ C*(1+z^2) := by
  obtain ⟨C,H,η,hC,hH,hη,hmoderate⟩ := split_count_normal_tail
  obtain ⟨c,hc,hbuffer⟩ := split_normal_shift_buffer
  let K := max 1 (4*C/c)
  let b := min (η/4) (min (1/(100*K)) (1/100))
  let H' := max H (max (100*K) (1/b))
  let R := max 1 (max (H'^2) (1/b^2))
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := by linarith
  have hbη : b ≤ η/4 := min_le_left _ _
  have hbK : b ≤ 1/(100*K) := (min_le_right _ _).trans (min_le_left _ _)
  have hb₁ : b ≤ 1/100 := (min_le_right _ _).trans (min_le_right _ _)
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨max (2*R) (16*K+1), (by linarith [le_max_right (2*R) (16*K+1)]),?_⟩
  intro l s h y z hl hhl hls hsl hy
  let μ := (h : ℝ)*s/l
  let v := splitMatchedVariance l s h
  let σ := Real.sqrt v
  let u := Real.sqrt (h : ℝ)
  have hu₀ : 0 ≤ u := by positivity
  have hu₂ : u^2 = h := Real.sq_sqrt (by positivity)
  have hh : h ≤ l := by omega
  have hs : s ≤ l := by omega
  have hY := splitQuantile_child_support hs hy
  let ν := splitCountLaw l h s
  have : IsProbabilityMeasure ν := split_count_law_prob hh _
  have hyq : y = gaussianNatQuantile ν z := (splitQuantile_eq_gaussianNatQuantile hh z).mp hy
  by_cases hm : H' ≤ u ∧ |z| ≤ b*u
  · have h100 : 100*K ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hm.1)
    have hu : 0 < u := by linarith
    have hh₂ : 20 ≤ h := by
      have h₀ : 100 ≤ u := by linarith
      have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h₀ 2
      rw [hu₂] at h₁
      exact_mod_cast (show (20 : ℝ) ≤ h by linarith)
    obtain ⟨hμ₀,hμ₁,_,hσ₀,hσ₁⟩ := sparse_cutoff_geometry hh₂ hhl hls hsl
    change u/5 ≤ σ at hσ₀
    change σ ≤ u at hσ₁
    have hσ : 0 < σ := by linarith
    have hH' : H ≤ u := (le_max_left _ _).trans hm.1
    have hbU : 1 ≤ b*u := by
      have h := (le_max_right _ _).trans ((le_max_right _ _).trans hm.1)
      linarith only [(div_le_iff₀ hb).mp h, show u*b=b*u by ring]
    refine (split_rounded_quantile y h μ σ u z K b ⟨hμ₀,hμ₁⟩ ⟨hσ₀,hσ₁⟩ ⟨h100,hu₂⟩ hK
      ⟨hb,hbK,hb₁,hbU⟩ hm.2 ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ (1:ℝ)+z^2))
    intro k hk x t hx
    let a := |x|
    have ha : 0 ≤ a := by positivity
    have hac : a ≤ η*u := by
      have he := mul_le_mul_of_nonneg_right hbη hu.le
      nlinarith only [he,hx,show 0 ≤ η*u by positivity]
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht' : t ≤ (1+a)/2 := by
      have hKb : K*b ≤ 1/100 := by
        have he := (le_div_iff₀ (show 0 < 100*K by positivity)).mp hbK
        nlinarith only [he]
      have hKa : K*a ≤ 3*u/100 := by
        nlinarith only [mul_le_mul_of_nonneg_left hx hK₀.le,
          mul_le_mul_of_nonneg_right hKb hu.le]
      have hKa₂ := mul_le_mul_of_nonneg_right hKa ha
      dsimp [t]
      rw [div_le_iff₀ hu,← sq_abs x]
      change K*(1+a^2) ≤ (1+a)/2*u
      have hk₁ : K ≤ u/100 := (le_div_iff₀ (by norm_num : (0:ℝ) < 100)).mpr
        ((mul_comm K 100).trans_le h100)
      calc
        _ = K+K*a*a := by ring
        _ ≤ u/100+(3*u/100)*a := add_le_add hk₁ hKa₂
        _ ≤ _ := by nlinarith only [mul_nonneg hu.le ha,hu.le]
    let e := C*(1+a^3)/u
    have he : e < c*(1+a)*t/2 := by
      have hKC : 4*C ≤ c*K := by
        have hK' : (4*C)/c ≤ K := le_max_right _ _
        exact ((div_le_iff₀ hc).mp hK').trans_eq (mul_comm _ _)
      have hv : 0 < (1+a^3)/u := by positivity
      have hf : 0 < C*(1+a^3)/u := by positivity
      have hprod : 1+a^3 ≤ (1+a)*(1+a^2) := by nlinarith only [ha,sq_nonneg a]
      have h1 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ c*K by positivity)
      have h2 := mul_le_mul_of_nonneg_right hKC (show 0 ≤ 1+a^3 by positivity)
      dsimp [e,t]
      rw [← sq_abs x]
      suffices C*(1+a^3)/u < (c*(1+a)*(K*(1+a^2))/2)/u by
        convert this using 1
        ring
      apply (div_lt_div_iff_of_pos_right hu).mpr
      nlinarith only [h1,h2,mul_pos hC (show 0 < 1+a^3 by positivity)]
    have hshift := hbuffer a t e ha ht ht' he
    rw [hyq]
    apply split_quantile_from_shifted_tails ν z x t k
    · intro hx₀
      have haₓ : a = x := abs_of_nonneg hx₀
      have hmk : μ ≤ k := by have hh := (le_div_iff₀ hσ).mp hx₀; linarith only [hh]
      have h := hmoderate l s h k true hH' hhl hls hsl hk hmk (by
        change x ≤ η*u
        rwa [← haₓ])
      change Real.exp (-(C*(1+x^3)/u))*(gaussianReal 0 1).real (Ioi x) ≤ ν.real (Ici k) ∧
        ν.real (Ici k) ≤ Real.exp (C*(1+x^3)/u)*(gaussianReal 0 1).real (Ioi x) at h
      rw [haₓ] at hshift
      have heₓ : e = C*(1+x^3)/u := by simp [e,haₓ]
      rw [heₓ] at hshift
      exact ⟨hshift.1.trans_le h.1,h.2.trans_lt hshift.2⟩
    · intro hx₀
      have haₓ : a = -x := abs_of_nonpos hx₀
      have hmk : (k : ℝ) ≤ μ := by have hh := (div_le_iff₀ hσ).mp hx₀; linarith only [hh]
      have hax : (μ-(k : ℝ))/σ = a := by rw [haₓ]; dsimp [x]; ring
      have h := hmoderate l s h k false hH' hhl hls hsl hk hmk (by
        change (μ-(k : ℝ))/σ ≤ η*u
        rwa [hax])
      change Real.exp (-(C*(1+((μ-(k : ℝ))/σ)^3)/u))*
          (gaussianReal 0 1).real (Ioi ((μ-(k : ℝ))/σ)) ≤ ν.real (Iic k) ∧
        ν.real (Iic k) ≤ Real.exp (C*(1+((μ-(k : ℝ))/σ)^3)/u)*
          (gaussianReal 0 1).real (Ioi ((μ-(k : ℝ))/σ)) at h
      rw [hax] at h
      rw [split_normal_lower_tail_reflection,split_normal_lower_tail_reflection]
      rw [neg_sub,neg_add,sub_eq_add_neg,add_comm t (-x),← haₓ]
      exact ⟨hshift.1.trans_le h.1,h.2.trans_lt hshift.2⟩
  · have hsmall : (h : ℝ) ≤ R ∨ (h : ℝ) ≤ R*z^2 := by
      push Not at hm
      by_cases hhu : H' ≤ u
      · right
        have hhZ := hm hhu
        have hz₂ := pow_le_pow_left₀ (show 0 ≤ b*u by positivity) hhZ.le 2
        rw [mul_pow,hu₂,sq_abs] at hz₂
        have h₁ : (h : ℝ) ≤ (1/b^2)*z^2 := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < b^2)]
          nlinarith only [hz₂]
        exact h₁.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))
      · left
        have hHp : 0 ≤ H' := hH.le.trans (le_max_left _ _)
        have h₁ := pow_le_pow_left₀ hu₀ (lt_of_not_ge hhu).le 2
        rw [hu₂] at h₁
        exact h₁.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hhs : (2 : ℝ)*h ≤ l := by exact_mod_cast hhl
    have hss : (2 : ℝ)*s ≤ l := by exact_mod_cast hsl
    have hls' : (l : ℝ) ≤ 3*s := by exact_mod_cast hls
    have hv := (split_matched_variance_bounds (l : ℝ) s h hl' (by positivity)
      (by linarith) (by linarith) (by linarith)).2
    have hμ₀ : 0 ≤ μ := by positivity
    have hμ₁ : μ ≤ h := (div_le_iff₀ hl').mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (Nat.cast_nonneg _))
    exact (split_matched_trivial y μ h v R z ⟨by positivity,by exact_mod_cast hY.2.1⟩
      ⟨hμ₀,hμ₁⟩ hv hR hsmall).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

set_option maxHeartbeats 400000 in
theorem split_coupling_floor :
    ∃ C : ℝ, 0 < C ∧ ∀ (l h : ℕ) (a z : ℝ) (y : ℕ),
      2 ≤ l → h ≤ l → 0 < a → a ≤ 1 / 4 → splitQuantile l h (l / 2) y z →
      |(y : ℝ) - (h : ℝ) * (l / 2 : ℕ) / l -
        Real.sqrt (a * (1 - a) * (l / 2 : ℕ) * ((l : ℝ) - (l/2 : ℕ)) / l) * z| ≤
        C * (1 + z ^ 2 + (Real.sqrt h - Real.sqrt (l * a)) ^ 2) := by
  obtain ⟨C,hC,hmatch⟩ := split_quantile_matched_bound
  refine ⟨C+60,by positivity,?_⟩
  intro l h a z y hl hh ha ha' hy
  let s := l/2
  have hs : s ≤ l := Nat.div_le_self _ _
  have hY := splitQuantile_child_support hs hy
  have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hs' : (s : ℝ) ≤ l := by exact_mod_cast hs
  have hls : l ≤ 3*s := by dsimp [s]; omega
  have hsl : 2*s ≤ l := by dsimp [s]; omega
  have hscale (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      splitGaussianScale l s a = Real.sqrt (a*(1-a)*(s : ℝ)*((l : ℝ)-s)/l) := by
    rw [splitGaussianScale, ← Real.sqrt_mul (mul_nonneg ha (by linarith))]
    congr 1
    ring
  have hm (hh' : (h : ℝ) ≤ l/2) :
      |(y : ℝ)-(h : ℝ)*s/l-splitGaussianScale l s ((h : ℝ)/l)*z| ≤ C*(1+z^2) := by
    have h₁ : 0 ≤ (h : ℝ)/l := by positivity
    have h₂ : (h : ℝ)/l ≤ 1 := (div_le_one hl').mpr (by exact_mod_cast hh)
    have he : splitMatchedVariance l s h = ((h:ℝ)/l)*(1-(h:ℝ)/l)*s*(l-(s:ℝ))/l := by
      unfold splitMatchedVariance
      field_simp [hl'.ne']
    rw [hscale _ h₁ h₂, ← he]
    exact hmatch l s h y z hl (by exact_mod_cast (show (2 : ℝ)*h ≤ l by linarith)) hls hsl hy
  have hr := split_coupling_of_matched hl' (show (0 : ℝ) ≤ s by positivity) hs'
    ha.le ha' (show (0 : ℝ) ≤ h by positivity) (by exact_mod_cast hh)
    (show (0 : ℝ) ≤ y by positivity) (by exact_mod_cast hY.2.1) hC.le hm
  rw [hscale _ ha.le (by linarith)] at hr
  exact hr

theorem split_coupling :
    ∃ C : ℝ, 0 < C ∧ ∀ (l h : ℕ) (a z : ℝ) (y : ℕ),
      2 ≤ l → h ≤ l → 0 < a → a ≤ 1 / 4 → splitQuantile l h (l / 2) y z →
      |(y : ℝ) - (h : ℝ) * (l / 2 : ℕ) / l -
        Real.sqrt (a * (1 - a) * (l / 2 : ℕ) * (l - l / 2 : ℕ) / l) * z| ≤
        C * (1 + z ^ 2 + (Real.sqrt h - Real.sqrt (l * a)) ^ 2) := by
  obtain ⟨C,hC,hfloor⟩ := split_coupling_floor
  refine ⟨C,hC,?_⟩
  intro l h a z y hl hh ha ha' hy
  rw [Nat.cast_sub (Nat.div_le_self l 2)]
  exact hfloor l h a z y hl hh ha ha' hy

end Diffuse
