module

public import Joined.SparseCorePartition
public import Joined.SparseNormalizationAssembly
public import Joined.SparseProfileCutoff

@[expose] public section

/-! Normalization of the actual two-sided split law in §3.1. -/

open Finset MeasureTheory

noncomputable section

namespace Diffuse

theorem exp_neg_sq_le_inv (a u : ℝ) (ha : 0 < a) (hu : 1 ≤ u) :
    Real.exp (-(a*u^2)) ≤ (1/a)/u := by
  rw [Real.exp_neg]
  have hle : a*u ≤ Real.exp (a*u^2) := by
    have h := Real.add_one_le_exp (a*u^2)
    nlinarith [mul_nonneg (mul_nonneg ha.le (by linarith : 0 ≤ u)) (by linarith : 0 ≤ u-1)]
  rw [div_div]
  simpa only [one_div] using one_div_le_one_div_of_le (mul_pos ha (by linarith)) hle

set_option maxHeartbeats 650000 in
/-- The reference atom at the first lattice point above the split mean
has the Gaussian normalization, up to a relative error of order (h^{-1/2}). -/
theorem split_atom_amplitude :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ (l s h : ℕ),
      H ≤ Real.sqrt (h : ℝ) → 2*h ≤ l → l ≤ 3*s → 2*s ≤ l →
      let μ := (h : ℝ)*s/l
      let σ := Real.sqrt (splitMatchedVariance l s h)
      |splitAtom l s h ⌈μ⌉₊ * σ * Real.sqrt (2*Real.pi) - 1| ≤ C/Real.sqrt (h : ℝ) := by
  let Z := Real.sqrt (2*Real.pi)
  let D := 2+2*Real.exp (3/2)*Z
  let c : ℝ := 1/1000000
  let A := 5*D + (130*4000*Real.exp 1+4/c^2)*(Real.sqrt 2*Z+D)
  let K := A/Z
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hD : 0 < D := by dsimp [D,Z]; positivity
  have hc : 0 < c ∧ c ≤ 1/3 := by dsimp [c]; norm_num
  have hA : 0 < A := by dsimp [A,D,c,Z]; positivity
  have hK : 0 < K := div_pos hA hZ
  refine ⟨2*K+16/c^2,max 4000 (2*K),by positivity,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro l s h hH hhl hs hsl μ σ
  let u := Real.sqrt (h : ℝ)
  let δ := 1/σ
  let m := ⌈μ⌉₊
  let T := c*h/σ
  let a := ((m : ℝ)-μ)/σ
  let b := (μ+1-(m : ℝ))/σ
  let Sp := (range (h+1-m)).filter (fun j : ℕ => a+δ*j < T)
  let Sm := (range m).filter (fun j : ℕ => b+δ*j < T)
  let S := (range (h+1)).filter (fun k : ℕ => |(k : ℝ)-μ| < c*h)
  let q (k : ℕ) := splitAtom l s h k
  let ε := 4000/u
  have hu₄ : 4000 ≤ u := (le_max_left _ _).trans hH
  have hu₁ : 1 ≤ u := by linarith
  have hu : 0 < u := by linarith
  have hu₂ : u^2 = h := Real.sq_sqrt (by positivity)
  have hh : 20 ≤ h := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4000) hu₄ 2
    rw [hu₂] at hp
    exact_mod_cast (show (20 : ℝ) ≤ h by linarith)
  obtain ⟨hμ₀,hμ₁,hσ₁,hσ₀,hσ₂⟩ := sparse_cutoff_geometry hh hhl hs hsl
  change 1 ≤ σ at hσ₁
  change u/5 ≤ σ at hσ₀
  change σ ≤ u at hσ₂
  have hσ : 0 < σ := by linarith
  have hδ : 0 < δ ∧ δ ≤ 1 := ⟨by positivity,(div_le_one hσ).mpr hσ₁⟩
  have hδu : δ ≤ 5/u := by
    dsimp [δ]
    apply (div_le_div_iff₀ hσ hu).mpr
    linarith
  have hT : 0 ≤ T := by positivity
  have hTlo : c*u ≤ T := by
    dsimp [T]
    apply (le_div_iff₀ hσ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hσ₂ (show 0 ≤ c*u by positivity),congrArg (fun x => c*x) hu₂]
  have hε : 0 ≤ ε := by positivity
  have hε₁ : ε ≤ 1 := (div_le_one hu).mpr hu₄
  have hμ : (h : ℝ)/3 ≤ μ ∧ μ ≤ (h : ℝ)/2 := ⟨hμ₀,hμ₁⟩
  obtain ⟨ha,hb,he,hSp,hSm,hR,hL⟩ := split_core_partition μ σ c h hσ hμ ⟨hc.1.le,hc.2⟩ q
  change 0 ≤ a ∧ a ≤ δ at ha
  change 0 ≤ b ∧ b ≤ δ at hb
  change (∑ j ∈ S, q j) = (∑ j ∈ Sp, q (m+j)) + (∑ j ∈ Sm, q (m-1-j)) at he
  have hm : |(m : ℝ)-μ| ≤ 1 := by
    have hlow := Nat.le_ceil μ
    have hup := Nat.ceil_lt_add_one (show 0 ≤ μ by linarith [hμ.1, Nat.cast_nonneg (α := ℝ) h])
    change (m : ℝ) < μ+1 at hup
    change μ ≤ (m : ℝ) at hlow
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  have hchoose (k : ℕ) :
      ∃ E : ℝ, |(k : ℝ)-μ| < c*h →
        |E| ≤ ε*(1+|((k : ℝ)-μ)/σ|^3) ∧ |E| ≤ ε+(((k : ℝ)-μ)/σ)^2/8 ∧
          q k = q m * Real.exp (-((((k : ℝ)-μ)/σ)^2/2)+E) := by
    by_cases hk : |(k : ℝ)-μ| < c*h
    · have heq : c*(h : ℝ) = h/1000000 := by dsimp [c]; ring
      rw [heq] at hk
      obtain ⟨E,hE⟩ := split_profile_cutoff (k := k) hh hhl hs hsl hm hk
      exact ⟨E,fun _ => hE⟩
    · exact ⟨0,fun h => absurd h hk⟩
  choose E hE using hchoose
  have hp (j : ℕ) (hj : j ∈ Sp) :
      |E (m+j)| ≤ ε*(1+|a+δ*j|^3) ∧ |E (m+j)| ≤ 1+(a+δ*j)^2/8 ∧
        q (m+j) = q m * Real.exp (-((a+δ*j)^2/2)+E (m+j)) := by
    have heq := hR j hj
    have hj' : |(((m+j : ℕ) : ℝ)-μ)/σ| < T := by
      rw [heq, abs_of_nonneg (add_nonneg ha.1 (mul_nonneg hδ.1.le (by positivity)))]
      exact (mem_filter.mp hj).2
    rw [abs_div, abs_of_pos hσ, div_lt_div_iff_of_pos_right hσ] at hj'
    obtain ⟨h₁,h₂,h₃⟩ := hE (m+j) hj'
    rw [heq] at h₁ h₂ h₃
    exact ⟨h₁,h₂.trans (by linarith),h₃⟩
  have hn (j : ℕ) (hj : j ∈ Sm) :
      |E (m-1-j)| ≤ ε*(1+|b+δ*j|^3) ∧ |E (m-1-j)| ≤ 1+(b+δ*j)^2/8 ∧
        q (m-1-j) = q m * Real.exp (-((b+δ*j)^2/2)+E (m-1-j)) := by
    have heq := hL j hj
    have hj' : |(((m-1-j : ℕ) : ℝ)-μ)/σ| < T := by
      rw [heq, abs_neg, abs_of_nonneg (add_nonneg hb.1 (mul_nonneg hδ.1.le (by positivity)))]
      exact (mem_filter.mp hj).2
    rw [abs_div, abs_of_pos hσ, div_lt_div_iff_of_pos_right hσ] at hj'
    obtain ⟨h₁,h₂,h₃⟩ := hE (m-1-j) hj'
    rw [heq, abs_neg] at h₁
    rw [heq, neg_sq] at h₂ h₃
    exact ⟨h₁,h₂.trans (by linarith),h₃⟩
  let M := δ*((∑ j ∈ Sp, Real.exp (-((a+δ*j)^2/2)+E (m+j))) +
    ∑ j ∈ Sm, Real.exp (-((b+δ*j)^2/2)+E (m-1-j)))
  have hdiff : |M-Z| ≤ A/u := by
    have h := split_core_normalization_error Sp Sm a b δ T ε 1 ha hb hδ hT hε hSp hSm
      (fun j => E (m+j)) (fun j => E (m-1-j))
      (fun j hj => ⟨(hp j hj).1,(hp j hj).2.1⟩)
      (fun j hj => ⟨(hn j hj).1,(hn j hj).2.1⟩)
    change |M-Z| ≤ D*δ+(130*ε*Real.exp 1+Real.exp (-(T^2/4)))*(Real.sqrt 2*Z+D) at h
    have htail : Real.exp (-(T^2/4)) ≤ (4/c^2)/u := by
      have hsq : c^2*u^2 ≤ T^2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (show 0 ≤ c*u by positivity) hTlo 2
      have hs : -(T^2/4) ≤ -(c^2/4*u^2) := by
        rw [show -(c^2/4*u^2) = -(c^2*u^2/4) by ring]
        exact neg_le_neg (div_le_div_of_nonneg_right hsq (by norm_num))
      have he : (1/(c^2/4))/u = (4/c^2)/u := by ring
      exact (Real.exp_le_exp.mpr hs).trans ((exp_neg_sq_le_inv (c^2/4) u (by positivity) hu₁).trans_eq he)
    have hsqrt : 0 ≤ Real.sqrt 2*Z+D := by positivity
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hδu hD.le)
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl htail) hsqrt)).trans_eq ?_)
    dsimp [A,ε]
    ring
  let p := q m*σ
  let outer := 2*Real.exp (-(c^2*h/8))
  have hpm : p*M = ∑ j ∈ S, q j := by
    have hpos := sum_congr rfl fun j hj => (hp j hj).2.2
    have hneg := sum_congr rfl fun j hj => (hn j hj).2.2
    rw [he,hpos,hneg,← mul_sum,← mul_sum,← mul_add]
    dsimp [p,M,δ]
    field_simp [hσ.ne']
  have hpr : 1-outer ≤ p*M ∧ p*M ≤ 1 := by
    rw [hpm]
    exact split_count_core_probability (by omega) (by omega) c hc.1.le
  have hp₀ : 0 ≤ p := by
    have h := measureReal_nonneg (μ := splitCountLaw l h s) (s := {m})
    rw [split_count_law_atom (by omega)] at h
    exact mul_nonneg h hσ.le
  have hKu : 0 ≤ K/u ∧ K/u ≤ 1/2 := by
    refine ⟨by positivity,(div_le_iff₀ hu).mpr ?_⟩
    linarith [(le_max_right 4000 (2*K)).trans hH]
  have hdiff' : |M-Z| ≤ (K/u)*Z := by
    refine hdiff.trans_eq ?_
    dsimp [K]
    field_simp [hZ.ne',hu.ne']
  have hamp := split_profile_amplitude p Z M (K/u) outer hp₀ hZ hKu (by positivity) hdiff' hpr
  have houter : outer ≤ (16/c^2)/u := by
    dsimp [outer]
    rw [← hu₂,show c^2*u^2/8 = c^2/8*u^2 by ring]
    have h := exp_neg_sq_le_inv (c^2/8) u (by positivity) hu₁
    have he : 2*((1/(c^2/8))/u) = (16/c^2)/u := by ring
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq he
  change |p*Z-1| ≤ (2*K+16/c^2)/u
  rw [add_div, mul_div_assoc]
  exact hamp.trans (add_le_add le_rfl houter)

end Diffuse
