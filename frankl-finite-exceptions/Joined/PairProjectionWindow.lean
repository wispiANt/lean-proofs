module

public import Joined.PairAggregateProjection

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

/-- Any fixed multiple of the cutoff width eventually fits in each
observed part, and both observed slices are sparse. -/
theorem pair_window_room (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (q : ℕ) :
    ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      b.m ≤ (D.s.params i).n ∧ 0 < b.K ∧ 0 < b.g ∧
      9*b.K ≤ b.m ∧ 9*b.g ≤ b.N ∧ q*(D.M i+1) ≤ b.K ∧ q*(D.M i+1) ≤ b.g := by
  let b (i : ℕ) := Split.pure (D.s.params i) (D.K i)
  let C : ℝ := min 1 c₁
  have hC : 0 < C := lt_min (by norm_num) hc
  let Q := max q 1
  let δ := C/(2*(Q : ℝ))
  have hQ : 0 < (Q : ℝ) := by
    exact_mod_cast (show 0 < Q from lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hδ : 0 < δ := div_pos hC (by positivity)
  have hK := tendsto_atTop.mp hD.2.2.1.1 (max 1 ⌈(2*(Q : ℝ))/C⌉₊)
  have hM := hD.2.2.2.1 δ hδ
  have hRate : ∀ᶠ i in atTop, (b i).α+(b i).β < (1 : ℝ) :=
    hD.2.2.1.2.2.1.eventually (gt_mem_nhds (by norm_num))
  have hr := tendsto_atTop.mp hD.1.2.1 18
  filter_upwards [hD.2.1,hD.2.2.1.2.1,hRate,hK,hM,hr]
    with i hw hg hRate hK hM hr
  have hK₁ : 1 ≤ D.K i := (le_max_left _ _).trans hK
  have hm : (b i).m ≤ (D.s.params i).n := hw.2.le
  have hN : 0 < (b i).N := by
    change 0 < (D.s.params i).n - width (D.s.params i) (D.K i)
    omega
  have hG : 0 < (b i).g := by
    have H : 0 < ((b i).g : ℝ) :=
      (mul_pos hc (by exact_mod_cast (show 0 < D.K i by omega))).trans_le hg
    exact_mod_cast H
  have hI₀ : 0 < (b i).m := by
    change 0 < width (D.s.params i) (D.K i)
    unfold width
    have h := (hD.1.1 i).1.2.1
    omega
  let r := (D.s.params i).r
  have hr' : (18 : ℝ) ≤ r := by exact_mod_cast hr
  have hα : (r : ℝ)*(b i).a ≤ 1 := by
    rw [Split.a,← mul_div_assoc]
    have H : r*D.K i ≤ (b i).m := by
      change r*D.K i ≤ (D.s.params i).t+r*D.K i
      omega
    apply (div_le_iff₀ (by exact_mod_cast hI₀)).mpr
    rw [one_mul]
    change (r : ℝ)*(D.K i : ℝ) ≤ (b i).m
    exact_mod_cast H
  have hβ : (r : ℝ)*(b i).e ≤ 2 := by
    change 1-(r : ℝ)*(b i).a+((r : ℝ)*(b i).e-1) < 1 at hRate
    linarith
  have hI : 9*(b i).K ≤ (b i).m := by
    have hA : 0 ≤ (b i).a := by unfold Split.a; positivity
    have hh := mul_le_mul_of_nonneg_right (show (9 : ℝ) ≤ r by linarith) hA
    have H : (9 : ℝ)*(b i).a ≤ 1 := hh.trans hα
    rw [Split.a,← mul_div_assoc] at H
    have HH := (div_le_iff₀ (show 0 < ((b i).m : ℝ) by exact_mod_cast hI₀)).mp H
    rw [one_mul] at HH
    exact_mod_cast HH
  have hO : 9*(b i).g ≤ (b i).N := by
    have hE : 0 ≤ (b i).e := by unfold Split.e; positivity
    have hh := mul_le_mul_of_nonneg_right hr' hE
    have H : (9 : ℝ)*(b i).e ≤ 1 := by linarith only [hh,hβ]
    rw [Split.e,← mul_div_assoc] at H
    have HH := (div_le_iff₀ (show 0 < ((b i).N : ℝ) by exact_mod_cast hN)).mp H
    rw [one_mul] at HH
    exact_mod_cast HH
  have hOne : (2*(Q : ℝ))/C ≤ D.K i :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈(2*(Q : ℝ))/C⌉₊).trans hK)
  have hKReal : (1 : ℝ) ≤ D.K i := by exact_mod_cast hK₁
  have hSqrt : Real.sqrt (D.K i : ℝ) ≤ D.K i := by
    rw [Real.sqrt_le_left (by positivity : 0 ≤ (D.K i : ℝ))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hKReal) (Nat.cast_nonneg (α := ℝ) (D.K i))]
  change |(D.M i : ℝ)| ≤ δ*|Real.sqrt (D.K i : ℝ)| at hM
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)] at hM
  have hMReal := hM.trans (mul_le_mul_of_nonneg_left hSqrt hδ.le)
  have hOne' : 2*(Q : ℝ) ≤ (D.K i : ℝ)*C := (div_le_iff₀ hC).mp hOne
  have hM' : (2*(Q : ℝ))*(D.M i : ℝ) ≤ C*D.K i := by
    have H : (D.M i : ℝ) ≤ (C*D.K i)/(2*(Q : ℝ)) := by
      rw [mul_div_assoc C]
      unfold δ at hMReal
      convert hMReal using 1 <;> ring
    have H' := (le_div_iff₀ (by positivity : 0 < 2*(Q : ℝ))).mp H
    simpa only [mul_comm (D.M i : ℝ)] using H'
  have hCap : (Q : ℝ)*((D.M i : ℝ)+1) ≤ C*D.K i := by linarith only [hOne',hM']
  have hQ' : (q : ℝ) ≤ Q := by exact_mod_cast le_max_left q 1
  have hCap' := (mul_le_mul_of_nonneg_right hQ' (by positivity : 0 ≤ (D.M i : ℝ)+1)).trans hCap
  have hCapK := hCap'.trans (mul_le_mul_of_nonneg_right (min_le_left 1 c₁) (Nat.cast_nonneg _))
  have hCapG := hCap'.trans ((mul_le_mul_of_nonneg_right (min_le_right 1 c₁) (Nat.cast_nonneg _)).trans hg)
  refine ⟨hm,?_,hG,hI,hO,?_,?_⟩
  · exact hK₁
  · have H : (q : ℝ)*((D.M i : ℝ)+1) ≤ D.K i := by simpa only [one_mul] using hCapK
    exact_mod_cast H
  · exact_mod_cast hCapG

/-- In the short-cutoff window the projection variance bound applies
eventually to every experiment, with the original hypotheses. -/
theorem pair_projection_variance_window (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (hProj : D.Projected) :
    ∀ᶠ i in atTop,
      (D.tests i).average (fun o u => (D.residual i o u)^2) ≤
        2*pairAggregateError (D.tests i) := by
  filter_upwards [pair_window_room D c₁ hc hD 1,hD.2.2.2.2,hProj] with i hRoom ht hp
  exact pair_aggregate_projection_variance (D.tests i) ht hRoom.1 hRoom.2.1 hRoom.2.2.1
    hRoom.2.2.2.1 hRoom.2.2.2.2.1 (D.mean i) (D.coeff i) hp

end WindowRanks
