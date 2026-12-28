module

public import FixedProof.RangeThreeUniformScales
public import FixedProof.ZeroTilt
public import FixedProof.CompositionTailBudget
public import FixedProof.SignUniformNumerics
public import FixedProof.CompositionRangeThree
public import FixedProof.RangeThreeCutoffMoments
public import FixedProof.DesignationAtCut

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last.Signs

/-- Uniform Corollary 59 conclusion for the actual clipped cutoff. -/
def RangeThreeSignUniformUpper (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
  ∀ δ ε : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 → 0 < ε →
    RangeThreeUniform r ξ (fun x m K _ cut =>
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      let S : ℝ := transition r m x.d K x.F δ₀
      x.h * S ^ 2 ≤ 1 →
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
      r * (curvedCutMeans cut f c).2 ≤ ε)

end Last.Signs

namespace Last.Signs

set_option maxHeartbeats 1800000 in
/-- At fixed δ, the uniform Corollary 59 error tends to zero at the
actual long clip on the branch h S² ≤ 1. -/
theorem range_three_sign_uniform_upper {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1) : RangeThreeSignUniformUpper r ξ := by
  obtain ⟨Cn, δn, Cn0, δn0, norm⟩ := location_cutoff_projection hr ξ0 ξ1
  obtain ⟨Cc, Td, γd, Cc0, γd0, direction⟩ := normalized_location_scores hr ξ0 ξ1
  obtain ⟨M4, δ4, M40, δ40, fourth⟩ := range_three_cutoff_moments hr ξ0 ξ1 3
  obtain ⟨M16, δ16, M160, δ160, sixteenth⟩ := range_three_cutoff_moments hr ξ0 ξ1 15
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  let δ₁ := min δn (min δ4 δ16)
  refine ⟨δ₁, lt_min δn0 (lt_min δ40 δ160), ?_⟩
  intro δ₀ δ00 bound δ ε δ0 band ε0
  have rf : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith only [rf]
  let A := 1 + 2 * (r : ℝ) + Cn ^ 2 + Cc + M4 + M16
  have A1 : 1 ≤ A := by dsimp [A]; nlinarith only [r0, sq_nonneg Cn, Cc0, M40, M160]
  have A0 : 0 < A := by linarith only [A1]
  have Ab : 2 * (r : ℝ) ≤ A ∧ Cn ^ 2 ≤ A ∧ Cc ≤ A ∧ M4 ≤ A ∧ M16 ≤ A := by
    dsimp [A]
    constructor
    · nlinarith only [sq_nonneg Cn, Cc0, M40, M160]
    constructor
    · linarith only [r0, Cc0, M40, M160]
    constructor
    · nlinarith only [r0, sq_nonneg Cn, M40, M160]
    constructor
    · nlinarith only [r0, sq_nonneg Cn, Cc0, M160]
    · nlinarith only [r0, sq_nonneg Cn, Cc0, M40]
  obtain ⟨C, C0, compare⟩ := uniform_corollary59 (r := r) (A := A) (hi := 12 * r) one_pos
  obtain ⟨D, D0, scores⟩ := uniform_score_budget (r := r) A1
  obtain ⟨Te, designation⟩ := uniform_designation_exception_in_range_three (C := Cc) hr ξ0 A0 δ0
  let H := C * ((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A))
  let J := 12 / (δ / 4) ^ 3
  have J0 : 0 < J := by dsimp [J]; positivity
  let q := min (min (1 / 2) (ε / (6 * (1 + |H|) + 4 * D)))
    (min (1 / (8 * (r : ℝ) ^ 2)) (1 / (192 * A * (r : ℝ) ^ 2)))
  let qTail := min q (q / J)
  have qTail0 : 0 < qTail := by dsimp [qTail, q]; positivity
  have qTailLe : qTail ≤ q := min_le_left _ _
  have q0 : 0 < q := by dsimp [q]; positivity
  have q1 : q ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have qBudget : (6 * (1 + |H|) + 4 * D) * q ≤ ε := by
    have h := (le_div_iff₀ (show 0 < 6 * (1 + |H|) + 4 * D by positivity)).mp
      ((min_le_left _ _).trans (min_le_right _ _) : q ≤ ε / (6 * (1 + |H|) + 4 * D))
    linarith only [h, mul_comm q (6 * (1 + |H|) + 4 * D)]
  obtain ⟨Ts, γs, γs0, scales⟩ := range_three_uniform_scales hr ξ0 δ00 qTail0 (qTailLe.trans (q1.trans (by norm_num)))
  obtain ⟨Tn, γn, γn0, scoreNorm⟩ := norm δ₀ δ00 (bound.trans (min_le_left _ _)) 1 one_pos
  obtain ⟨T4, γ4, γ40, moment4⟩ := fourth δ₀ δ00
    (bound.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨T16, γ16, γ160, moment16⟩ := sixteenth δ₀ δ00
    (bound.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let T := max (max (max Tn Td) (max T4 T16)) (max (max Te Ts) 2)
  let γ := min (min (min γn γd) (min γ4 γ16)) (min γs γf)
  refine ⟨T, γ, lt_min (lt_min (lt_min γn0 γd0) (lt_min γ40 γ160))
    (lt_min γs0 γf0), ?_⟩
  intro x K₀ m K η ht hlog hw hn hη cut L c S scale cross f
  let P := √(m : ℝ)
  let B := 1 + x.h * S ^ 2
  let w := 2 * lam r x.n m * ((r : ℝ) - 1) / r
  let rep := range 2
  let e := Real.exp (-(δ * P / 4))
  let U := M4 * S ^ 4
  let E := avg x.n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m x.d σ K)) ^ 2)
  have P0 : 0 < P := cut.P0
  have h0 := cut.hh.le
  have tl := (le_max_left _ _).trans ht
  have tr := (le_max_right _ _).trans ht
  have gl := hη.trans (min_le_left _ _)
  have gr := hη.trans (min_le_right _ _)
  have tn := (le_max_left _ _).trans tl
  have tm := (le_max_right _ _).trans tl
  have gn := gl.trans (min_le_left _ _)
  have gm := gl.trans (min_le_right _ _)
  have ht₂ : 2 ≤ x.t := by exact_mod_cast ((le_max_right _ _ : (2 : ℝ) ≤ _).trans tr)
  have ⟨_, frame, fit, _⟩ := geom cut (gr.trans (min_le_right _ _))
  obtain ⟨S1, _, sp, hs, _, pi, ηq⟩ := scales x K₀ m K η
    ((le_max_right _ _).trans ((le_max_left _ _).trans tr))
    hlog hw hn (gr.trans (min_le_left _ _)) cut
  have piq := pi.trans qTailLe
  have sp := sp.trans qTailLe
  have hs := hs.trans qTailLe
  have ηq := ηq.trans qTailLe
  have S0 : 0 ≤ S := by linarith only [S1]
  have SP : S ≤ P := (div_le_one P0).mp (sp.trans (q1.trans (by norm_num)))
  have ⟨_, coords, centre, _, _, _⟩ := direction x K₀ m K η
    ((le_max_right _ _).trans tn) hlog hw hn (gn.trans (min_le_right _ _)) cut
  have nc := (scoreNorm x K₀ m K η ((le_max_left _ _).trans tn)
    hlog hw hn (gn.trans (min_le_left _ _)) cut).1
  have nA : normSq c ≤ A * S ^ 2 := by
    have p := (Real.sqrt_le_left (show 0 ≤ Cn * S by positivity)).mp nc
    rw [mul_pow] at p
    exact p.trans (mul_le_mul_of_nonneg_right Ab.2.1 (sq_nonneg S))
  have hbig : 8 * (r : ℝ) ^ 2 ≤ P := by
    apply le_of_one_div_le_one_div P0
    exact piq.trans ((min_le_right _ _ : q ≤ _).trans (min_le_left _ _))
  have hsmall : 192 * A * (r : ℝ) ^ 2 * η ≤ 1 := by
    have b := ηq.trans ((min_le_right _ _ : q ≤ _).trans (min_le_right _ _))
    have p := (le_div_iff₀ (show 0 < 192 * A * (r : ℝ) ^ 2 by positivity)).mp b
    linarith only [p, mul_comm η (192 * A * (r : ℝ) ^ 2)]
  have long := cut.composition_long frame Ab.1 S1 SP hsmall hbig centre
    (fun i => (coords i).trans Ab.2.2.1) nA
  have repS : rep ⊆ range r := range_mono (by omega)
  have rep2 : rep.card = 2 := card_range 2
  have repeatCount : x.u + x.t - 1 ≤ x.n - m := by
    have := long.frame.mn
    omega
  have exc : dmean x.n m x.t x.u (fun H R => if f.NoPartition r rep H R then 0 else 1)
      (fun _ => 1) ≤ e := by
    have S2 := pow_le_pow_left₀ S0 SP 2
    rw [Real.sq_sqrt cut.m0'.le] at S2
    exact designation (L := L) x.toData ((le_max_left _ _).trans ((le_max_left _ _).trans tr))
      hlog cut centre coords cross (nA.trans (mul_le_mul_of_nonneg_left S2 A0.le))
      repeatCount repS rep2
  have band4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [band]
  have m4 := (moment4 x K₀ m K η ((le_max_left _ _).trans tm)
    hlog hw hn (gm.trans (min_le_left _ _)) cut δ δ0.le band4 cross).1
  have m16 := (moment16 x K₀ m K η ((le_max_right _ _).trans tm)
    hlog hw hn (gm.trans (min_le_right _ _)) cut δ δ0.le band4 cross).2.1
  have evenPow (u : ℝ) (k : ℕ) : |u| ^ (2 * k) = u ^ (2 * k) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  have u4 : avg x.n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U := by
    simpa only [Nat.reduceAdd, show ∀ y : ℝ, |y| ^ 4 = y ^ 4 from fun y => evenPow y 2] using m4
  have rows (i : ℕ) (_ : i < r) :
      dmean x.n m x.t x.u (fun _ _ => 1)
        (fun σ => (f.rowCut (repN x.t x.u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16 := by
    have le : repN x.t x.u rep i ≤ x.u + x.t - 1 := by unfold repN; split <;> omega
    have b : avg x.n m (fun σ => (f.rowCut (repN x.t x.u rep i) σ : ℝ) ^ 16) ≤ M16 * S ^ 16 := by
      simpa only [Nat.reduceAdd, show ∀ y : ℝ, |y| ^ 16 = y ^ 16 from fun y => evenPow y 8] using
        m16 _ le
    simpa only [dmean, one_mul] using b.trans (mul_le_mul_of_nonneg_right Ab.2.2.2.2 (by positivity))
  have w1 : 1 ≤ w := by
    dsimp [w]
    apply (le_div_iff₀ r0).mpr
    have p := mul_le_mul_of_nonneg_right cut.lam_ge (show 0 ≤ 2 * ((r : ℝ) - 1) by linarith only [rf])
    nlinarith only [p, rf, sq_nonneg ((r : ℝ) - 2)]
  have wh : w ≤ 12 * (r : ℝ) := by
    have frac : ((r : ℝ) - 1) / r ≤ 1 := (div_le_one r0).mpr (by linarith)
    have eq : w = (2 * lam r x.n m) * (((r : ℝ) - 1) / r) := by dsimp [w]; ring
    rw [eq]
    exact (mul_le_of_le_one_right (by have := cut.lam_pos; positivity) frac).trans (by linarith only [cut.lam_le])
  have rate : w * ((r : ℝ) / ((r : ℝ) - 1)) = 2 * lam r x.n m := by
    dsimp [w]
    field_simp [show (r : ℝ) ≠ 0 from r0.ne', show (r : ℝ) - 1 ≠ 0 by linarith only [rf]]
  have main := compare w1 wh long f ht₂ repS rep2 u4 (show _ ≤ E from le_rfl) rows exc
  rw [show scalarGaussian r w = fun y => Real.exp (-2 * lam r x.n m * y ^ 2) from
    funext (scalarGaussian_sign hr (lam r x.n m)), rate] at main
  have sz : scoreComparisonError r (2 * (2 * lam r x.n m)) 1
      (tiltVariance r (A * x.h) 1 (fun _ : Fin x.n => 0)) U (scoreEight m c)
      (designationGap m A (A * x.h) 1 (fun _ : Fin x.n => 0) c) E
      (tiltShiftError m (x.n - m) (A * x.h) (A * x.h) 1 (fun _ : Fin x.n => 0) c) ≤
        D * ((2 * q) * B) := by
    have B2 : B ≤ 2 := by dsimp [B]; linarith only [scale]
    have bp : B / P ≤ 2 * q := by
      refine (div_le_div_of_nonneg_right B2 P0.le).trans ?_
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left piq (by norm_num)
    exact scores cut.m0 S0 h0 (by positivity) (by linarith only [q1]) scale nA
      (sp.trans (by linarith only [q0])) bp (by dsimp [U]; positivity)
      (mul_le_mul_of_nonneg_right Ab.2.2.2.1 (by positivity))
      (by have := cut.lam_pos; positivity) (by linarith only [cut.lam_le])
  have P1 : 1 ≤ P := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m from cut.m0)))
  have tail : (P + (((r - 1) * L : ℕ) : ℝ)) * e ≤ q := by
    have b : (((r - 1) * L : ℕ) : ℝ) ≤ P ^ 2 := by
      rw [Real.sq_sqrt cut.m0'.le]
      exact fit.trans (div_le_self cut.m0'.le (by nlinarith only [rf]))
    have jq : J * (1 / P) ≤ q := by
      have h := (le_div_iff₀ J0).mp (min_le_right _ _ : qTail ≤ q / J)
      exact (mul_le_mul_of_nonneg_left pi J0.le).trans (by linarith only [h, mul_comm J qTail])
    have p := composition_tail_width_budget (B := (((r - 1) * L : ℕ) : ℝ))
      (C := 1) (a := δ / 4) (by positivity) b P1 (by norm_num) (by positivity)
      (by simpa only [mul_one] using jq)
    simpa only [one_mul, show -(δ / 4) * P = -(δ * P / 4) by ring] using p
  have comp : Comp.Rr S x.h P ≤ 5 * q :=
    composition_scale_budget h0 S0 P0 q0.le (q1.trans (by norm_num)) hs sp
  have z : 0 ≤ Comp.Rr S x.h P + (P + (((r - 1) * L : ℕ) : ℝ)) * e := by
    unfold Comp.Rr
    dsimp [e]
    positivity
  have cb : H * (Comp.Rr S x.h P + (P + (((r - 1) * L : ℕ) : ℝ)) * e) ≤
      6 * (1 + |H|) * q := by
    calc
      _ ≤ (1 + |H|) * (Comp.Rr S x.h P + (P + (((r - 1) * L : ℕ) : ℝ)) * e) :=
        mul_le_mul_of_nonneg_right (by linarith only [le_abs_self H]) z
      _ ≤ (1 + |H|) * (6 * q) := mul_le_mul_of_nonneg_left (by linarith only [comp, tail]) (by positivity)
      _ = _ := by ring
  change (r : ℝ) * (curvedCutMeans cut f c).2 ≤ _
  change (r : ℝ) * (curvedCutMeans cut f c).2 ≤ _ at main
  have B2 : B ≤ 2 := by dsimp [B]; linarith only [scale]
  have sb := mul_le_mul_of_nonneg_left B2 (show 0 ≤ D * (2 * q) by positivity)
  dsimp only [H] at cb
  nlinarith only [main, cb, sz, sb, qBudget]

end Last.Signs
