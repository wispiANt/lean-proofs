module

public import FixedProof.BoundedTiltCharge
public import FixedProof.ClippedMomentData
public import FixedProof.ClippedParameters
public import FixedProof.TiltedResidualBudget

@[expose] public section

open Finset Last Last.Comp
open scoped Pointwise

namespace Nonlinear

noncomputable def finiteTiltedError {n : ℕ} (r m L : ℕ) (c φ : Fin n → ℝ)
    (κ rate h S A ε ε₀ β W C C₁ δ M₄ M₆ V E R₆₂ E₄ q η : ℝ) : ℝ :=
  let P : ℝ := √(m : ℝ)
  let C₀ : ℝ := 48 * (r : ℝ)
  let tail : ℝ := readingTail r C₀ (5 / 6) δ (normSq c / m)
  let budget : ℝ := tiltChargeScale r A ε₀ M₄ V
  let bComp : ℝ := ((r : ℝ) + 1) * (((r : ℝ) * cst r (6 * A) + (r : ℝ) * (6 * A)) *
    (Rr S h P + (P + ((r - 1) * L : ℕ)) * ε))
  let bLinear : ℝ := scoreComparisonError r ((1 + 4 * κ) * rate) (1 - κ)
    (tiltVariance r (2 * (r : ℝ) * h) ε₀ φ) (M₄ * S ^ (4 : ℕ)) (scoreEight m c)
    (designationGap m A (2 * (r : ℝ) * h) W φ c) E
    (tiltShiftError m (n - m) (2 * (r : ℝ) * h) β η φ c)
  let B : ℝ := 1 + h * S ^ (2 : ℕ)
  let D : ℝ := Real.exp (3 * C₀ + (3 * C₀) ^ (2 : ℕ) / (2 * (r : ℝ))) + tail
  (-(1 - κ) * (q * ∑ x, φ x * c x) + bComp + bLinear) / r +
    (10 * C * (2 * budget) ^ (2 : ℕ) + D * budget ^ (2 : ℕ)) * (B * (S / P)) +
    720 * rate * A * normSq c / P ^ (2 : ℕ) + Curved.cost rate C₁ ((r : ℝ) - 1) * δ * R₆₂ +
    √(E₄ * (64 * rate ^ (2 : ℕ) * (M₆ + scoreMoment V 6))) / P ^ (2 : ℕ) + tail * R₆₂

set_option maxHeartbeats 2300000 in
/-- The finite tilted comparison. Its score, cutoff and Taylor inputs
are moments on the actual clipped chain, and its linear term is kept
with the coefficient of the contrast. -/
theorem finite_tilted_comparison {r : ℕ} (hr : 3 ≤ r) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧
    ∀ {C₁ : ℝ}, 0 ≤ C₁ → ∀ {δ : ℝ}, 0 < δ →
    ∃ qmax A₀ C : ℝ, 0 < C ∧ 0 < qmax ∧ 0 < A₀ ∧
    ∀ {n m d K L t u : ℕ} {c φ : Fin n → ℝ}
      {S h A ε ε₀ β W rate M₄ M₆ V E R₆₂ E₄ q η : ℝ}
      (frame : Long r n t u d m K L c S h A)
      (f : Test n m d K ((r - 1) * L) L)
      (g : Mildly r n t u m φ ε₀ (2 * (r : ℝ) * h) β) (ht : 2 ≤ t)
      (hA : A₀ ≤ A) (rA : (r : ℝ) ≤ A) (hl : (r : ℝ) ≤ rate) (hu : rate ≤ 6 * (r : ℝ))
      (hQ : normSq c / m ≤ qmax) (hm : 0 < m) (hWS : h * S ≤ 1)
      (hW0 : 0 ≤ W) (hWA : W ≤ A) (hW : ∀ x, wt m φ x ≤ W)
      (hV : V ≤ A) (hφ : √(normSq φ) ≤ 2 * A * S)
      (hV₁ : tiltVariance r (2 * (r : ℝ) * h) ε₀ φ ≤ 1)
      (hδ' : 2 * δ ≤ 1) (hband : 3 * ((r : ℝ) - 1) * δ ≤ 1)
      {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
      (moment : ∀ i < r, dmean n m t u (tilt n m t u φ)
        (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
      (exc : dmean n m t u (fun H R => by classical
        exact if f.NoPartition r rep H R then 0 else tilt n m t u φ H R) (fun _ => 1) ≤ ε)
      (data : ClippedMomentData (r := r) f c S M₄ M₆ V E)
      (q₁ : |((t - 1 : ℕ) : ℝ) / m - q| ≤ η)
      (q₂ : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ η)
      (hE₄ : 0 ≤ E₄),
      clippedWeightMoment f c rate C₁ ≤ R₆₂ →
      clippedResidualTail f c (3 * ((r : ℝ) - 1) * δ) ≤ E₄ / (m : ℝ) ^ (3 : ℕ) →
      clippedCurvedMean f rate - κ * clippedPhiTwoMean f c rate ≤
      finiteTiltedError r m L c φ κ rate h S A ε ε₀ β W C C₁ δ M₄ M₆ V E R₆₂ E₄ q η := by
  obtain ⟨κ, κ0, κ4, parameters⟩ := clipped_parameters hr
  refine ⟨κ, κ0, κ4, ?_⟩
  intro C₁ C10 δ δ0
  obtain ⟨qmax, A₀, Apos, qpos, params⟩ := parameters C10 δ0
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have C00 : 0 ≤ 48 * (r : ℝ) := by positivity
  choose C C0 trans using fun i : Fin r => bounded_tilt_charge_transport
    (by omega : 2 ≤ r) (aMax := 3 * (r : ℝ)) (α' := (2 : ℝ) / 3) (α := 5 / 6) one_pos δ0 C00 i
  let Cmax := ∑ i, C i
  have Cmax0 : 0 < Cmax := sum_pos (fun i _ => C0 i) ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨qmax, A₀, Cmax, Cmax0, qpos, Apos, ?_⟩
  intro n m d K L t u c φ S h A ε ε₀ β W rate M₄ M₆ V E R₆₂ E₄ q η frame f g ht hA rA hl hu
    hQ hm hWS hW0 hWA hW hV hφ hV₁ hδ' hband rep hrep hrep2 moment exc data q₁ q₂ hE₄
    weighted rare
  let P : ℝ := √(m : ℝ)
  let y : Equiv.Perm (Fin n) → ℝ := fun σ => lin c (chain m d σ K) / P
  let z : Equiv.Perm (Fin n) → ℝ := fun σ => (f.cut σ : ℝ) / P
  have rare' : avg n m (fun σ => if |z σ - y σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else 1) ≤
      E₄ / P ^ (6 : ℕ) := by
    rwa [show P ^ (6 : ℕ) = (m : ℝ) ^ (3 : ℕ) by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]

  let B : ℝ := 1 + h * S ^ (2 : ℕ)
  let C₀ : ℝ := 48 * (r : ℝ)
  let tail : ℝ := readingTail r C₀ (5 / 6) δ (normSq c / m)
  let budget : ℝ := tiltChargeScale r A ε₀ M₄ V
  let a := radialRate r rate
  let j : Fin r := ⟨0, by omega⟩
  let α' : ℝ := 2 / 3
  let α : ℝ := 5 / 6
  let Q₀ := normSq c / m
  let F := uniformCharge rate C₀ C₁ δ tail
  have hlam : 0 ≤ rate := r0.le.trans hl
  have Q00 : 0 ≤ Q₀ := by unfold Q₀ normSq; positivity
  have htail := (readingTail_le_energy (r := r) (C₀ := C₀) (α := α) Q00 (by dsimp [α]; linarith) (by omega) δ0).1
  let D := Real.exp (3 * C₀ + (3 * C₀) ^ (2 : ℕ) / (2 * (r : ℝ))) + tail
  have D0 : 0 ≤ D := add_nonneg (Real.exp_pos _).le htail
  have ha := radial_rate_interval hr hl hu
  have a0 : 0 ≤ a := zero_le_one.trans ha.1
  have hQ' (H R : Finset (Fin n)) : 0 ≤ freeQ m c H R := by unfold freeQ; positivity
  have Hpar (H R : Finset (Fin n)) :=
    params hl hu (hQ' H R) (freeQ_le_norm c H R) hQ j
  have hsmall (H R : Finset (Fin n)) := (Hpar H R).1
  have read := tilted_reading_comparison frame f g ht hrep hrep2 moment exc C00 δ0
    (by norm_num : 0 ≤ α') (by norm_num : α' < α) (by norm_num : α < 1) a0 κ0.le κ4 j
    hsmall (fun H R => (Hpar H R).2.1.mono hA)
    (fun H R i l => ((Hpar H R).2.2.1 i l).mono hA) hW0 hW q₁ q₂ data.fourth data.approximation
  rw [ha.2.2] at read
  have S0 : 0 ≤ S := zero_le_one.trans frame.hS
  have P0 : 0 < P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have S1 : S ≤ P := (Real.le_sqrt S0 (Nat.cast_nonneg _)).mpr frame.hSm
  have A0 : 0 < A := Apos.trans_le hA
  let M := budget * (S / P) ^ (2 : ℕ)
  have budget1 : 1 ≤ budget := le_max_left _ _
  have budget0 : 0 ≤ budget := zero_le_one.trans budget1
  have M0 : 0 ≤ M := by unfold M; positivity
  have Mbound : avg n m (fun σ => (z σ - y σ) ^ (4 : ℕ)) ≤ M ^ (2 : ℕ) := by
    refine (cutoff_score_residual_fourth f frame.cen hm data.fourth data.energy).trans ?_
    have leB : √(16 * (M₄ + 64 * LastTools.momC 4 * V ^ (4 : ℕ))) ≤ budget :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have p : 0 ≤ 16 * (M₄ + 64 * LastTools.momC 4 * V ^ (4 : ℕ)) := by
      have := data.fourth_nonnegative
      have := (LastTools.momC_pos 4).le
      positivity
    have b := (Real.sqrt_le_left budget0).mp leB
    dsimp [M]
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  let gap := designationGap m A (2 * (r : ℝ) * h) W φ c
  have gapB : gap ≤ (budget * (B / P)) ^ (4 : ℕ) := by
    have e := data.energy.trans (mul_le_mul_of_nonneg_right hV S0)
    have b := designation_gap_cap_bound frame.A1 rA hW0 hWA frame.hh S0 hm e hφ
    have z : 1000 * A ^ (3 : ℕ) ≤ budget := (le_max_left _ _).trans (le_max_right _ _)
    have B0 : 0 ≤ B := by dsimp [B]; have := frame.hh; positivity
    have w0 := div_nonneg B0 P0.le
    exact b.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) w0)
      (mul_le_mul_of_nonneg_right z w0) _)
  let Vd := tiltVariance r (2 * (r : ℝ) * h) ε₀ φ
  have Vd0 : 0 ≤ Vd := by dsimp [Vd, tiltVariance, normSq]; positivity
  have Lb : √Vd ≤ budget * (h * S) :=
    (tilted_likelihood_scale g.e0 frame.hh S0 A0.le hφ).trans
      (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (mul_nonneg frame.hh S0))
  let X := (10 * Cmax * (2 * budget) ^ (2 : ℕ) + D * budget ^ (2 : ℕ)) * (B * (S / P))
  let rows := fun i : Fin r => dmean n m t u (tilt n m t u φ)
    (rowCharge t u c f rep δ α' α C₀ a κ j i)
  have cost (i : Fin r) : P * avg n m (fun σ => F (y σ) (z σ)) ≤ rows i + X := by
    have tr := trans i ha.1 ha.2.1 κ0.le κ4 frame.frame f g ht frame.cen A0 frame.cb
      hW0 hW rep hsmall j F D0 M0 (uniformCharge_quadratic r0 C00 C10 htail hl)
      (fun H R y z => (Hpar H R).2.2.2 i y z) Mbound
    have Cib : C i ≤ Cmax := single_le_sum (fun i _ => (C0 i).le) (mem_univ i)
    have ab := absorb_tilted_charge_error P0 frame.hS frame.hh hWS budget1 Cmax0.le D0 M0
      (Real.sqrt_nonneg Vd) gapB (le_refl M) Lb (by rwa [Real.sq_sqrt Vd0])
    refine tr.trans (add_le_add (le_refl _) ?_)
    apply le_trans ?_ (by simpa only [Real.sq_sqrt Vd0] using ab)
    apply mul_le_mul_of_nonneg_left _ P0.le
    exact add_le_add (mul_le_mul_of_nonneg_right Cib (by positivity)) (le_refl _)
  let shift := -(1 - κ) * (q * ∑ x, φ x * c x)
  let compErr := (((r : ℝ) + 1) * (((r : ℝ) * cst r (6 * A) + (r : ℝ) * (6 * A)) *
      (Rr S h P + (P + ((r - 1) * L : ℕ)) * ε))) +
    scoreComparisonError r ((1 + 4 * κ) * rate) (1 - κ)
      (tiltVariance r (2 * (r : ℝ) * h) ε₀ φ) (M₄ * S ^ (4 : ℕ)) (scoreEight m c)
      (designationGap m A (2 * (r : ℝ) * h) W φ c) E
      (tiltShiftError m (n - m) (2 * (r : ℝ) * h) β η φ c)
  have taylor := clipped_taylor (κ := κ) (shift := shift) (compErr := compErr) f (by omega : 0 < r) hm frame.frame.mln S0 S1 hlam
    (by dsimp [C₀]; linarith only [hu]) C10 δ0.le hδ' hband htail A0.le frame.cen frame.cb
    data.sixth_nonnegative (scoreMoment_nonneg data.energy_nonnegative 6) hE₄ rows (fun _ => X)
    weighted rare' data.sixth (clipped_score_moment frame.cen data.energy 6 (by decide)) cost
    (by simpa only [chainTestAvg, linearReading, rows, shift, compErr, add_assoc, P, y] using read)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at taylor
  unfold clippedCurvedMean clippedPhiTwoMean
  refine taylor.trans_eq ?_
  unfold finiteTiltedError
  dsimp only
  simp only [add_div, mul_div_cancel_left₀ _ r0.ne']
  dsimp [X, D, shift, compErr]
  ring

end Nonlinear
