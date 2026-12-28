module

public import FixedProof.RangeThreeCorollary59
public import FixedProof.CapScoreErrorAtCut
public import FixedProof.CompositionTailBudget
public import FixedProof.RangeThreeUniformScales
public import FixedProof.Lemma62Exceptions
public import FixedProof.RangeThreeCutoffApproximation
public import FixedProof.TiltExceptions

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1800000 in
/-- Corollary 59 supplies the first case's cap comparison for the
true modified test, with error arbitrarily small in units of 1+hS². -/
theorem range_three_cap_upper {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) : RangeThreeCapUpper r ξ := by
  obtain ⟨Cn, δn, Cn0, δn0, norm⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨Cc, Td, γd, Cc0, γd0, direction⟩ := normalized_location_scores hr hξ0 hξ1
  obtain ⟨M4, δ4, M40, δ40, m4⟩ := range_three_cutoff_moments hr hξ0 hξ1 3
  obtain ⟨M32, δ32, M320, δ320, m32⟩ := range_three_cutoff_moments hr hξ0 hξ1 31
  obtain ⟨δa, δa0, approximate⟩ := range_three_modified_score_approximation hr hξ0 hξ1
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  let δ₁ := min (min δn δa) (min δ4 δ32)
  refine ⟨δ₁, lt_min (lt_min δn0 δa0) (lt_min δ40 δ320), ?_⟩
  intro δ₀ δ00 δbase δ e θ δ0 band e0 e1 θ0
  have rf : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  let A := 2 + 2 * (r : ℝ) + (Cn + Cn ^ 2) + (1 + 2 * Cc) + M4 + 2 * (1 + M32) + 1 / e
  have A1 : 1 ≤ A := by
    dsimp [A]
    linarith only [r0, Cn0, sq_nonneg Cn, Cc0, M40, M320, one_div_nonneg.mpr e0.le]
  have A0 : 0 < A := by linarith
  have cA : Cn ≤ A ∧ Cn ^ 2 ≤ A ∧ 1 + 2 * Cc ≤ A ∧ M4 ≤ A ∧
      2 * (1 + M32) ≤ A ∧ 1 / e ≤ A ∧ 2 * (r : ℝ) ≤ A := by
    dsimp [A]
    have ei := one_div_nonneg.mpr e0.le
    constructor
    · linarith only [ei, Cc0, M40, M320, sq_nonneg Cn, r0]
    constructor
    · linarith only [ei, Cn0, Cc0, M40, M320, r0]
    constructor
    · linarith only [ei, Cn0, M40, M320, sq_nonneg Cn, r0]
    constructor
    · linarith only [ei, Cn0, Cc0, M320, sq_nonneg Cn, r0]
    constructor
    · linarith only [ei, Cn0, Cc0, M40, sq_nonneg Cn, r0]
    constructor
    · linarith only [Cn0, Cc0, M40, M320, sq_nonneg Cn, r0]
    · linarith only [ei, Cn0, Cc0, M40, M320, sq_nonneg Cn]
  obtain ⟨Cr, Cr0, comp⟩ := corollary59_phi_two_at_cut (A := A) hr
  obtain ⟨Ce, z₁, Ce0, z₁0, z₁one, num⟩ := cap_score_error_at_cut hr A1
    (by linarith only [cA.2.2.2.2.2.2, r0]) e0 cA.2.2.2.2.2.1
  let K₁ := 1 + |Cr * ((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A))|
  have K₁0 : 0 < K₁ := by dsimp [K₁]; positivity
  let z := min z₁ (θ / (6 * K₁ + Ce))
  have z0 : 0 < z := lt_min z₁0 (by positivity)
  have z1 : z ≤ 1 := (min_le_left _ _).trans z₁one
  have final_budget : (6 * K₁ + Ce) * z ≤ θ := by
    have q := (le_div_iff₀ (show 0 < 6 * K₁ + Ce by positivity)).mp (min_le_right _ _ : z ≤ _)
    linarith only [q]
  obtain ⟨a, M, Tq, γq, a0, M0, γq0, designation⟩ := range_three_lemma62a hr hξ0 hξ1 δ δ0 band 0
  let H := 64 * (r : ℝ) * A ^ 2 / e ^ 2 * Real.exp (4 * A / e)
  have H0 : 0 < H := by dsimp [H]; positivity
  let J := 12 * √M / (a / 4) ^ 3
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  let q := min (min (z / 2) (e / (100 * r ^ 2 * (1 + Cn))))
    (min (min (e / (40 * r ^ 2 * (1 + 2 * Cn))) (z / (2 * r * (1 + 2 * Cn))))
      (min (min (a / (2 * H)) (z / (1 + J)))
        (min (1 / (8 * r ^ 2)) (1 / (192 * A * r ^ 2)))))
  have q0 : 0 < q := by dsimp [q]; positivity
  have qz : q ≤ z / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have q1 : q ≤ 1 := qz.trans (by linarith only [z1])
  obtain ⟨Ts, γs, γs0, scales⟩ := range_three_uniform_scales hr hξ0 δ00 q0 q1
  have δl := δbase.trans (min_le_left _ _)
  have δr := δbase.trans (min_le_right _ _)
  have band4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [band]
  obtain ⟨Tn, γn, γn0, cn⟩ := norm δ₀ δ00 (δl.trans (min_le_left _ _)) 1 one_pos
  obtain ⟨Ta, γa, γa0, l2⟩ := approximate δ₀ δ00 (δl.trans (min_le_right _ _)) δ (z ^ 2) δ0 band4 (by positivity)
  obtain ⟨T4, γ4, γ40, mom4⟩ := m4 δ₀ δ00 (δr.trans (min_le_left _ _))
  obtain ⟨T32, γ32, γ320, mom32⟩ := m32 δ₀ δ00 (δr.trans (min_le_right _ _))
  let T := max (max (max Tn Ta) (max T4 T32)) (max (max Td Tq) (max Ts 2))
  let γ := min (min (min γn γa) (min γ4 γ32)) (min (min γd γq) (min γs γf))
  refine ⟨T, γ, lt_min (lt_min (lt_min γn0 γa0) (lt_min γ40 γ320))
    (lt_min (lt_min γd0 γq0) (lt_min γs0 γf0)), ?_⟩
  intro x K₀ m K η ht hl hw hn hη cut L c cross f S
  let P := √(m : ℝ)
  let B := 1 + x.h * S ^ 2
  let φ := cap m e c
  let κ := 2 * (r : ℝ) * x.h
  let β := 2 * (r : ℝ) * (1 + 2 * Cn) * (S * HH x.h m)
  let W := 1 + 2 * Cc
  let ε := √M * Real.exp (-(a / 4) * P)
  let U4 := M4 * S ^ 4
  have P0 : 0 < P := cut.P0
  have h0 := x.h_pos.le
  have B1 : 1 ≤ B := by dsimp [B]; nlinarith only [mul_nonneg h0 (sq_nonneg S)]
  have T₁ := (le_max_left _ _).trans ht
  have T₂ := (le_max_right _ _).trans ht
  have η₁ := hη.trans (min_le_left _ _)
  have η₂ := hη.trans (min_le_right _ _)
  have tn := (le_max_left _ _).trans T₁
  have tm := (le_max_right _ _).trans T₁
  have td := (le_max_left _ _).trans T₂
  have ts := (le_max_right _ _).trans T₂
  have gn := η₁.trans (min_le_left _ _)
  have gm := η₁.trans (min_le_right _ _)
  have gd := η₂.trans (min_le_left _ _)
  have gs := η₂.trans (min_le_right _ _)
  have ⟨_, frame, fit, _⟩ := geom cut (gs.trans (min_le_right _ _))
  obtain ⟨S1, SH, SP, hS, hP, Pi, ηq⟩ := scales x K₀ m K η
    ((le_max_left _ _).trans ts) hl hw hn (gs.trans (min_le_left _ _)) cut
  have S0 : 0 ≤ S := by linarith
  have SP' : S ≤ P := (div_le_one P0).mp (SP.trans q1)
  have β0 : 0 ≤ β := by dsimp [β]; have := cut.HH0; positivity
  obtain ⟨_, coords, centre, _, _, _⟩ := direction x K₀ m K η ((le_max_left _ _).trans td)
    hl hw hn (gd.trans (min_le_left _ _)) cut
  have normc := (cn x K₀ m K η ((le_max_left _ _).trans tn) hl hw hn (gn.trans (min_le_left _ _)) cut).1
  have normA : √(normSq c) ≤ A * S := normc.trans (mul_le_mul_of_nonneg_right cA.1 S0)
  have cap2 := cap_normSq m (e1.trans (by norm_num)) c
  have φNorm : √(normSq φ) ≤ 2 * A * S := by
    refine (Real.sqrt_le_sqrt cap2).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
    nlinarith only [normA]
  have til : Mildly r x.n x.t x.u m φ e κ β := by
    apply cut.composition_cap e0 (e1.trans (by norm_num)) Cn0.le S1 normc
    have l : q ≤ e / (40 * (r : ℝ) ^ 2 * (1 + 2 * Cn)) :=
      (min_le_right _ _ : q ≤ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have z := (le_div_iff₀ (by positivity : 0 < 40 * (r : ℝ) ^ 2 * (1 + 2 * Cn))).mp (SH.trans l)
    nlinarith only [z]
  have βz : β ≤ z := by
    have t : q ≤ z / (2 * (r : ℝ) * (1 + 2 * Cn)) :=
      (min_le_right _ _ : q ≤ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have k := (le_div_iff₀ (by positivity : 0 < 2 * (r : ℝ) * (1 + 2 * Cn))).mp (SH.trans t)
    dsimp [β]
    linarith only [k]
  have φBound (i : Fin x.n) : |φ i| ≤ 2 * Cc := by
    have s := cap_sq m (e1.trans (by norm_num)) c i
    have z : (φ i) ^ 2 ≤ (2 * Cc) ^ 2 := by
      have b := pow_le_pow_left₀ (abs_nonneg _) (coords i) 2
      rw [sq_abs] at b
      nlinarith only [s, b]
    exact abs_le_of_sq_le_sq z (by positivity)
  have wtB (i : Fin x.n) : wt m φ i ≤ W := by
    dsimp [wt, W]
    split_ifs <;> linarith only [(abs_le.mp (φBound i)).1, (abs_le.mp (φBound i)).2]
  have big : 8 * r ^ 2 ≤ P := by
    apply le_of_one_div_le_one_div P0
    exact Pi.trans ((min_le_right _ _ : q ≤ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have small : 192 * A * (r : ℝ) ^ 2 * η ≤ 1 := by
    have z' := ηq.trans ((min_le_right _ _ : q ≤ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    have k := (le_div_iff₀ (by positivity : 0 < 192 * A * (r : ℝ) ^ 2)).mp z'
    linarith only [k]
  have cBig : normSq c ≤ A * S ^ 2 := by
    have s := (Real.sqrt_le_left (show 0 ≤ Cn * S by positivity)).mp normc
    exact (s.trans_eq (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_right cA.2.1 (sq_nonneg _))
  have long := cut.composition_long frame cA.2.2.2.2.2.2 S1 SP' small big centre
    (fun j => (coords j).trans (by linarith only [cA.2.2.1, Cc0])) cBig
  let rep := range 2
  have repS : rep ⊆ range r := range_mono (by omega)
  have rep2 : rep.card = 2 := card_range 2
  have mt := (mom4 x K₀ m K η ((le_max_left _ _).trans tm) hl hw hn
    (gm.trans (min_le_left _ _)) cut δ δ0.le band4 cross).1
  have m32t := (mom32 x K₀ m K η ((le_max_right _ _).trans tm) hl hw hn
    (gm.trans (min_le_right _ _)) cut δ δ0.le band4 cross).1
  have tv : tiltVariance r κ e φ ≤ 1 := by
    have td : (20 * (r : ℝ) ^ 2 / e) * (x.h * S) ≤ 1 / (5 * (1 + Cn)) := by
      have l := hS.trans ((min_le_left _ _ : q ≤ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)]
      have k := (le_div_iff₀ (by positivity : 0 < 100 * (r : ℝ) ^ 2 * (1 + Cn))).mp l
      have eq : (20 * (r : ℝ) ^ 2 / e) * (x.h * S) * (5 * (1 + Cn)) =
          ((x.h * S) * (100 * (r : ℝ) ^ 2 * (1 + Cn))) / e := by ring
      rw [eq, div_le_one e0]
      exact k
    have pn : normSq φ ≤ (2 * Cn * S) ^ 2 := by
      have qn := (Real.sqrt_le_left (show 0 ≤ Cn * S by positivity)).mp normc
      exact cap2.trans ((mul_le_mul_of_nonneg_left qn (by norm_num)).trans_eq (by ring))
    have b : 2 * Cn / (5 * (1 + Cn)) ≤ 2 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
      linarith only [Cn0]
    have scale : (10 * (r : ℝ) * κ / e) * (2 * Cn * S) ≤ 2 / 5 := by
      have w := mul_le_mul_of_nonneg_left td (show 0 ≤ 2 * Cn by positivity)
      have eq : (10 * (r : ℝ) * κ / e) * (2 * Cn * S) =
          2 * Cn * ((20 * (r : ℝ) ^ 2 / e) * (x.h * S)) := by dsimp [κ]; ring
      rw [eq]
      exact w.trans (by simpa only [div_eq_mul_inv, one_mul] using b)
    calc
      tiltVariance r κ e φ ≤ 5 * (10 * (r : ℝ) * κ / e) ^ 2 * (2 * Cn * S) ^ 2 :=
        mul_le_mul_of_nonneg_left pn (by positivity)
      _ = 5 * ((10 * (r : ℝ) * κ / e) * (2 * Cn * S)) ^ 2 := by ring
      _ ≤ 5 * (2 / 5 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by dsimp [κ]; positivity) scale 2) (by norm_num)
      _ ≤ 1 := by norm_num
  have momTilt (i : ℕ) (_ : i < r) : dmean x.n m x.t x.u (tilt x.n m x.t x.u φ)
      (fun σ => (f.rowCut (repN x.t x.u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16 := by
    obtain ⟨Tf, eq, eq'⟩ := f.cut_fun
    have rcase : repN x.t x.u rep i = x.u + x.t - 1 ∨ repN x.t x.u rep i = 0 := by
      rw [repN_cases]
      split <;> simp
    have m32' : avg x.n m (fun σ => (f.cut σ : ℝ) ^ 32) ≤ M32 * S ^ 32 := by
      simpa only [show (31 : ℕ) + 1 = 32 by decide, show ∀ t : ℝ, |t| ^ 32 = t ^ 32 from
        fun t => by rw [show (32 : ℕ) = 2 * 16 by decide, pow_mul, sq_abs, ← pow_mul]] using m32t
    have m32T : avg x.n m (fun σ => (Tf (chainSets x.n m x.d K L r σ) ^ 16) ^ 2) ≤ M32 * S ^ 32 := by
      refine le_trans (le_of_eq (avg_congr (fun σ _ => ?_))) m32'
      rw [← eq σ, ← pow_mul, show (16 : ℕ) * 2 = 32 by decide]
    have d := tilted_moment frame til rcase (fun V => Tf V ^ 16) m32T
    have rowEq : (fun σ => (f.rowCut (repN x.t x.u rep i) σ : ℝ) ^ 16) =
        fun σ => Tf (rowSets x.n m x.d K L r (repN x.t x.u rep i) σ) ^ 16 := by
      funext σ
      rw [eq']
    rw [rowEq]
    have s : √(1 + tiltVariance r κ e φ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    have qn : √(M32 * S ^ 32) ≤ (1 + M32) * S ^ 16 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, ← pow_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [sq_nonneg M32, M320]
    refine (d.trans (mul_le_mul s qn (Real.sqrt_nonneg _) (by norm_num))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cA.2.2.2.2.1 (by positivity)
  have unif := (designation x K₀ m K η ((le_max_right _ _).trans td)
    hl hw hn (gd.trans (min_le_right _ _)) cut cross).1 rep repS rep2
  have mass : dmean x.n m x.t x.u (fun H R => if f.NoPartition r rep H R then 0 else tilt x.n m x.t x.u φ H R)
      (fun _ => 1) ≤ ε := by
    have cap : ∀ i, |φ i| ≤ A := fun i => (φBound i).trans (by linarith only [cA.2.2.1])
    have en := (Real.sqrt_le_left (show 0 ≤ 2 * A * S by positivity)).mp φNorm
    have ex := tilted_designation_exception f rep til cap
      (Q := 8 * (r : ℝ) * A ^ 2 * (x.h * S ^ 2))
      (by dsimp [κ]; nlinarith only [mul_le_mul_of_nonneg_left en (show 0 ≤ 2 * (r : ℝ) * x.h by positivity)])
      cut.ht cut.m0 (by have := cut.N0; omega) (by have := cut.hm; omega)
      (by have := frame.he; have := cut.hdm; omega) unif
    have equ : 8 * ((8 * (r : ℝ) * A ^ 2 * (x.h * S ^ 2)) / e ^ 2) * Real.exp (4 * A / e) =
        H * (x.h * S ^ 2) := by dsimp [H]; ring
    rw [equ] at ex
    have h : H * (x.h * P) ≤ a / 2 := by
      have z := hP.trans ((min_le_right _ _ : q ≤ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _))))
      have k := (le_div_iff₀ (show 0 < 2 * H by positivity)).mp z
      linarith only [k]
    exact ex.trans (composition_tilt_tail_budget H0.le M0.le S0 h0 P0 SP' h)
  have Ub : avg x.n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U4 := by
    simpa only [show (3 : ℕ) + 1 = 4 by decide, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from
      fun x => by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]] using mt
  have approx := l2 x K₀ m K η ((le_max_right _ _).trans tn) hl hw hn (gn.trans (min_le_right _ _)) cut cross
  have ht2 : 2 ≤ x.t := by exact_mod_cast ((le_max_right _ _ : (2 : ℝ) ≤ _).trans ts)
  have main := comp cut long f til ht2 repS rep2 (by dsimp [W]; positivity) wtB Ub approx momTilt mass
  have hzB : B / P ≤ z := by
    have eP : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
    have w : x.h * S ^ 2 / P ≤ x.h * P := by
      rw [div_le_iff₀ P0]
      have b := pow_le_pow_left₀ S0 SP' 2
      nlinarith only [mul_le_mul_of_nonneg_left b h0]
    dsimp only [B]
    rw [add_div]
    linarith only [w, hP, Pi, qz]
  have eCost := num cut.m0' (by
      rw [cut.N_cast]
      have aa := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [cut.η1]) cut.m0'.le
      linarith only [cut.hN, aa]) h0 (h0.trans cut.hhη) S0 z0.le (min_le_left _ _) β0 βz
      (ηq.trans (by linarith only [qz, z0])) (SP.trans (by linarith only [qz, z0]))
      (hS.trans (by linarith only [qz, z0])) hzB (Pi.trans (by linarith only [qz, z0])) (by positivity) cA.2.2.1
      normA φNorm (show 0 ≤ U4 by positivity) (by
        dsimp [U4]
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right (cA.2.2.2.1.trans ?_) (by positivity)
        simpa only [pow_one] using pow_le_pow_right₀ A1 (by norm_num : (1 : ℕ) ≤ 4))
      (show 0 ≤ z ^ 2 * S ^ 2 by positivity) (by rw [mul_pow])
      (4 * lam r x.n m) (by have := cut.lam_pos; positivity) (by linarith only [cut.lam_le])
  have bWidth : (P + ((r - 1) * L : ℕ)) * ε ≤ z := by
    have aZ := Pi.trans ((min_le_right _ _ : q ≤ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _))))
    have hh := mul_le_mul_of_nonneg_left aZ J0
    have ee : J * (z / (1 + J)) ≤ z := by
      have j : J / (1 + J) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [show J * (z / (1 + J)) = z * (J / (1 + J)) by ring]
      exact mul_le_of_le_one_right z0.le j
    exact composition_tail_width_budget (Nat.cast_nonneg _) (by
      rw [Real.sq_sqrt cut.m0'.le]
      exact fit.trans (div_le_self cut.m0'.le (by linarith))) (by
      have hP := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast cut.m0)
      simpa only [Real.sqrt_one] using hP) (Real.sqrt_nonneg M) (show 0 < a / 4 by positivity) (hh.trans ee)
  have smallR := composition_scale_budget h0 S0 P0 z0.le z1
    (hS.trans (by linarith only [qz, z0])) (SP.trans (by linarith only [qz, z0]))
  have qnon : 0 ≤ Comp.Rr S x.h P + (P + ((r - 1) * L : ℕ)) * ε := by
    dsimp [Comp.Rr, ε]; positivity
  have scal : Cr * ((r * Comp.cst r (6 * A) + r * (6 * A)) *
        (Comp.Rr S x.h P + (P + ((r - 1) * L : ℕ)) * ε)) ≤ 6 * K₁ * z := by
    rw [← mul_assoc]
    have hK : Cr * ((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A)) ≤ K₁ :=
      (le_abs_self _).trans (by dsimp only [K₁]; linarith)
    have b := mul_le_mul_of_nonneg_right hK qnon
    have sumBudget : Comp.Rr S x.h P + (P + ((r - 1) * L : ℕ)) * ε ≤ 6 * z :=
      (add_le_add smallR bWidth).trans_eq (by ring)
    exact b.trans ((mul_le_mul_of_nonneg_left sumBudget K₁0.le).trans_eq (by ring))
  have budget' : 6 * K₁ * z + Ce * (z * B) ≤ θ * B := by
    nlinarith only [mul_le_mul_of_nonneg_right final_budget (show 0 ≤ B by linarith),
      mul_le_mul_of_nonneg_left B1 (show 0 ≤ 6 * K₁ * z by positivity)]
  have q := main.trans ((add_le_add scal eCost).trans budget')
  change (r : ℝ) * ((curvedCutMeans cut f c).2 + x.h * (∑ i, φ i * c i)) ≤ θ * B at q
  have b : (curvedCutMeans cut f c).2 + x.h * (∑ i, φ i * c i) ≤ θ * B / r :=
    (le_div_iff₀ r0).mpr (by simpa only [mul_comm _ (r : ℝ)] using q)
  have c' := b.trans (div_le_self (by positivity) (by linarith only [rf] : (1 : ℝ) ≤ r))
  change (curvedCutMeans cut f c).2 ≤ -(x.h * (∑ i, φ i * c i)) + θ * B
  linarith only [c']

end Last
