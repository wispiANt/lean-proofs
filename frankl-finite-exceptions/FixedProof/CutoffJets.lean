module

public import FixedProof.DecayJets
public import FixedProof.CutoffDerivative

@[expose] public section

open Finset Function
open scoped ContDiff

namespace Nonlinear

variable {r : ℕ}

theorem radial_energy_growth : (fun x : Fin r → ℝ => ∑ l, x l ^ 2).HasTemperateGrowth := by
  apply HasTemperateGrowth.sum
  intro i _
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).hasTemperateGrowth.pow 2

theorem slope_upper {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (u : ℝ) :
    slope C₀ u ≤ C₀ * (1 + |u|) := by
  apply mul_le_mul_of_nonneg_left _ hC₀
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_abs u, abs_nonneg u]⟩

set_option maxHeartbeats 380000 in
/-- The cutoff derivative's spatial jets for one unnormalized Gaussian
weight. All the constants precede the rate and the cutoff value. -/
theorem radial_cutoff_jets (i j : Fin r) (N : ℕ) {aMin aMax B C₀ : ℝ}
    {M : (Fin r → ℝ) → ℝ} (hM : M.HasTemperateGrowth)
    (hmin : 0 < aMin) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ a ∈ Set.Icc aMin aMax, ∀ β : ℝ, |β| ≤ B → ∀ z : ℝ,
      ∀ k ≤ N, ∀ x : Fin r → ℝ,
      ‖iteratedFDeriv ℝ k
        (fun x => M x *
          Real.exp (-a * (∑ l, x l ^ 2) + slope C₀ (x i) * saturation (β * (z - x j)))) x‖ ≤
        C * Real.exp (-(aMin / 4) * ‖x‖ ^ 2) := by
  let I := Set.Icc aMin aMax × ({v : ℝ // |v| ≤ B} × ℝ)
  let E := fun x : Fin r → ℝ => ∑ l, x l ^ 2
  let A := fun x : Fin r → ℝ => slope C₀ (x i)
  let J := fun (p : I) (x : Fin r → ℝ) => saturation ((p.2.1 : ℝ) * (p.2.2 - x j))
  let T := fun (p : I) (x : Fin r → ℝ) => -(p.1 : ℝ) * E x + A x * J p x
  let W := fun (_ : I) => M
  have hE := SpatialBound.of_temperate (I := I) (radial_energy_growth (r := r)) N
  have hA : SpatialBound (I := I) N (fun _ => A) :=
    SpatialBound.of_temperate ((slope_growth C₀).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).hasTemperateGrowth) N
  obtain ⟨CB, CB0, HB⟩ := saturation_affine_jet r j B N
  have hJ : SpatialBound N J := by
    refine ⟨?_, 0, CB, CB0.le, fun p k hk x => by simpa [J] using HB p.2.1 p.2.1.2 k hk p.2.2 x⟩
    intro p
    exact smooth_saturation.comp (contDiff_const.mul
      (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin r => ℝ) j)))
  have ha : SpatialBound (I := I) N (fun p (_ : Fin r → ℝ) => -(p.1 : ℝ)) := by
    refine ⟨fun _ => contDiff_const, 0, 1 + |aMax|, by positivity, ?_⟩
    intro p k _ x
    have p0 : 0 ≤ (p.1 : ℝ) := hmin.le.trans p.1.2.1
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_neg, abs_of_nonneg p0, pow_zero, mul_one]
      exact p.1.2.2.trans ((le_abs_self _).trans (by linarith))
    | succ n => simp [iteratedFDeriv_const_of_ne, add_nonneg zero_le_one (abs_nonneg aMax)]
  obtain ⟨hT, d, C, C0, HC⟩ := (ha.mul hE).add (hA.mul hJ)
  have hW : SpatialBound N W := SpatialBound.of_temperate hM N
  have upper (p : I) (x : Fin r → ℝ) : T p x ≤ -aMin * ‖x‖ ^ 2 + (2 * C₀) * (1 + ‖x‖) := by
    have h1 : aMin * ‖x‖ ^ 2 ≤ (p.1 : ℝ) * E x :=
      mul_le_mul p.1.2.1 (norm_sq_le_energy x) (sq_nonneg _) (hmin.le.trans p.1.2.1)
    have hx : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hS := mul_le_mul_of_nonneg_left (add_le_add_right hx 1) hC₀
    have ha' := (slope_upper hC₀ (x i)).trans hS
    have hs : J p x ≤ 2 := (abs_le.mp (saturation_bound _)).2
    have h2 := mul_le_mul_of_nonneg_left hs (slope_nonneg hC₀ (x i))
    have hm := h2.trans (mul_le_mul_of_nonneg_right ha' (show (0 : ℝ) ≤ 2 by norm_num))
    change -(p.1 : ℝ) * E x + A x * J p x ≤ _
    calc
      _ ≤ -aMin * ‖x‖ ^ 2 + (C₀ * (1 + ‖x‖)) * 2 :=
        add_le_add (by linarith only [h1]) hm
      _ = _ := by ring
  obtain ⟨K, K0, HK⟩ := exp_weighted_jet_le T hT N d hmin
    (show 0 ≤ 2 * C₀ by positivity) (show 1 ≤ 1 + C by linarith) upper
    (fun p x k _ hk => (HC p k hk x).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  let X := fun p x => Real.exp (T p x)
  have hX (p : I) : ContDiff ℝ ∞ (X p) := (hT p).exp
  obtain ⟨D, D0, HM⟩ := decay_mul_temperate hX hW
    (show 0 < aMin / 2 by positivity) K0.le (fun p k hk x => by simpa only [X, neg_div] using HK p k hk x)
  refine ⟨D, D0, ?_⟩
  intro a ha β hβ z k hk x
  let p : I := (⟨a, ha⟩, ⟨β, hβ⟩, z)
  have H := HM p k hk x
  have eq : (fun y => X p y * W p y) = fun y => M y *
      Real.exp (-a * (∑ l, y l ^ 2) + slope C₀ (y i) * saturation (β * (z - y j))) := by
    funext y
    exact mul_comm _ _
  rw [eq, show aMin / 2 / 2 = aMin / 4 by ring] at H
  exact H

end Nonlinear
