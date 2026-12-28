module

public import Joined.CompactMixtureJets
public import Joined.CompactProfileJets
public import Joined.ContrastExpWindow
public import Joined.GaussianAbsorption
public import Joined.ProductJetBounds
public import Joined.ProfileLiftJets

@[expose] public section

open Filter
open scoped Topology NNReal ContDiff

namespace Window.Pairs
noncomputable section

set_option maxHeartbeats 0 in
/-- The non-compensating term in §32.3 has the required Gaussian
decay in every joint derivative through order eight, uniformly
in the small variance and the allowed correlation parameter. -/
theorem compact_localized_contrast_envelope (lo upper κ C R : ℝ) (l η : ℝ → ℝ)
    (hlo : 0 < lo) (hlh : lo ≤ upper) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1/4) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hl : ContDiff ℝ 8 l) (hη : ContDiff ℝ 8 η)
    (hlone : ∀ t, R < |t| → l t = 1) (hηzero : ∀ w, 2 ≤ |w| → η w = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, lo ≤ d → d ≤ upper → ∀ a : ℝ, 0 ≤ a → a ≤ 1/2 → ∀ v : ℝ≥0,
      d*(v : ℝ) ≤ 1/32 → ∀ i ≤ 8, ∀ t w : ℝ,
      let H := fun x => contrastWeight a d v x - κ*contrastWeight a (4*d) v x
      let A := fun x => C * Real.sqrt (1+x^2)
      ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ =>
        (H p.1*l p.1) * (η p.2 * (Real.exp (A p.1*p.2)-1))) (t,w)‖ ≤
          K * Real.exp (-(lo/10)*t^2) := by
  have hhi : 0 < upper := hlo.trans_le hlh
  obtain ⟨Kl,hKl,hljets⟩ := compact_profile_jet_bound l 8 hl R 1 hR hlone
  obtain ⟨Kη,hKη,hηjets⟩ := compact_profile_jet_bound η 8 hη 2 0 (by norm_num)
    (fun w hw => hηzero w hw.le)
  let F8 := ((8 : ℕ).factorial : ℝ)
  let K₁ := 3*F8*(1+8*upper)^8
  let K₂ := F8*(1+12*(1+C)*F8^2)^8
  let B := 2*(1+C)
  let D := lo/5
  let K₃ := (2 : ℝ)^24*(K₁*Kl)*(Kη*(1+K₂))
  let K := K₃*((24 : ℕ).factorial : ℝ)*Real.exp (1+B+(1+B)^2/(2*D))
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁,F8]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂,F8]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro d hld hdh a ha ha₁ v hv i hi t w H A
  let π : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let ρ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let X (p : ℝ × ℝ) := H p.1*l p.1
  let Y (p : ℝ × ℝ) := η p.2 * (Real.exp (A p.1*p.2)-1)
  let E (p : ℝ × ℝ) := Real.exp (A p.1*p.2)
  change ‖iteratedFDeriv ℝ i (fun p => X p*Y p) (t,w)‖ ≤ _
  by_cases hw : |w| ≤ 2
  · let q := 1+|t|
    have hq : 1 ≤ q := by dsimp [q]; linarith [abs_nonneg t]
    have hq₀ : 0 ≤ q := by linarith
    let J₁ := K₁ * Real.exp (-D*t^2) * q^8
    let J₂ := (1+K₂) * Real.exp (B*q) * q^16
    have hJ₁ : 0 ≤ J₁ := by dsimp [J₁]; positivity
    have hJ₂ : 0 ≤ J₂ := by dsimp [J₂]; positivity
    have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
    have hρ : ‖ρ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
    have hH : ContDiff ℝ ⊤ H := by dsimp [H,contrastWeight]; fun_prop
    have hA : ContDiff ℝ ⊤ A := contDiff_const.mul
      ((show ContDiff ℝ ⊤ (fun t : ℝ => 1+t^2) by fun_prop).sqrt (fun t => by positivity))
    have hE : ContDiff ℝ ⊤ E := Real.contDiff_exp.comp
      ((hA.comp π.contDiff).mul ρ.contDiff)
    have hX : ContDiff ℝ 8 X := ((hH.of_le (by simp)).comp π.contDiff).mul (hl.comp π.contDiff)
    have hY : ContDiff ℝ 8 Y :=
      (hη.comp ρ.contDiff).mul ((hE.of_le (by simp)).sub contDiff_const)
    have hL (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j (l ∘ π) (t,w)‖ ≤ Kl :=
      (profile_lift_jet_bound l π hπ j (hl.of_le (by exact_mod_cast hj)) (t,w)).trans (hljets j hj t)
    have hEη (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j (η ∘ ρ) (t,w)‖ ≤ Kη :=
      (profile_lift_jet_bound η ρ hρ j (hη.of_le (by exact_mod_cast hj)) (t,w)).trans (hηjets j hj w)
    have hfac (j : ℕ) (hj : j ≤ 8) : (j.factorial : ℝ) ≤ F8 := by
      dsimp [F8]
      exact_mod_cast Nat.factorial_le hj
    have hHj (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j (H ∘ π) (t,w)‖ ≤ J₁ := by
      refine (profile_lift_jet_bound H π hπ j (hH.of_le (by simp)) (t,w)).trans ?_
      change ‖iteratedFDeriv ℝ j H t‖ ≤ _
      refine (compact_mixture_jets lo upper d a κ v hlo hld hdh ha ha₁ hκ hκ₁ hv j t).trans ?_
      have hh : 1+8*upper*q ≤ (1+8*upper)*q := by linarith
      have hp : (1+8*upper*q)^j ≤ ((1+8*upper)*q)^8 := by
        refine (pow_le_pow_left₀ (by positivity) hh j).trans (pow_le_pow_right₀ ?_ hj)
        nlinarith only [hq, hhi, mul_nonneg (show 0 ≤ 8*upper by positivity) (show 0 ≤ q-1 by linarith)]
      rw [mul_pow] at hp
      change 3*(j.factorial : ℝ)*Real.exp (-D*t^2)*(1+8*upper*q)^j ≤ _
      dsimp only [J₁,K₁]
      calc
        _ ≤ 3*F8*Real.exp (-D*t^2)*((1+8*upper)^8*q^8) := by gcongr; exact hfac j hj
        _ = _ := by ring
    have hEj (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j (E - fun _ => 1) (t,w)‖ ≤ J₂ := by
      have hE0 : ‖iteratedFDeriv ℝ j E (t,w)‖ ≤ K₂*Real.exp (B*q)*q^16 := by
        refine (contrast_exp_window_bound C hC t w hw j hj).trans ?_
        let Q := 12*(1+C)*F8^2
        have hQ : 0 ≤ Q := by dsimp [Q,F8]; positivity
        have hpow : Q^j ≤ (1+Q)^8 :=
          (pow_le_pow_left₀ hQ (by linarith) j).trans
            (pow_le_pow_right₀ (by linarith) hj)
        have hqpow := pow_le_pow_right₀ hq (show 2*j ≤ 16 by omega)
        change (j.factorial : ℝ)*Real.exp (B*q)*Q^j*q^(2*j) ≤ _
        dsimp only [K₂]
        calc
          _ ≤ F8*Real.exp (B*q)*(1+Q)^8*q^16 := by gcongr; exact hfac j hj
          _ = _ := by dsimp only [Q]; ring
      rw [iteratedFDeriv_sub (hE.of_le (by simp)) contDiff_const, Pi.sub_apply]
      refine (norm_sub_le _ _).trans ?_
      have hcst : ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => (1 : ℝ)) (t,w)‖ ≤ 1 := by
        cases j <;> simp [norm_iteratedFDeriv_zero, iteratedFDeriv_const_of_ne]
      have hex : 1 ≤ Real.exp (B*q)*q^16 :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (mul_nonneg hB hq₀))
          (one_le_pow₀ hq)
      refine (add_le_add hE0 (hcst.trans hex)).trans_eq ?_
      dsimp only [J₂]
      ring
    let P₈ := (2 : ℝ)^8
    have hXj (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j X (t,w)‖ ≤ P₈*J₁*Kl := by
      refine (product_jet_bound (H ∘ π) (l ∘ π) j
        ((hH.of_le (by simp)).comp π.contDiff) ((hl.of_le (by exact_mod_cast hj)).comp π.contDiff)
        (t,w) J₁ Kl hJ₁ (fun k hk => hHj k (hk.trans hj)) (fun k hk => hL k (hk.trans hj))).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hJ₁) hKl
    have hYj (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j Y (t,w)‖ ≤ P₈*Kη*J₂ := by
      refine (product_jet_bound (η ∘ ρ) (E-fun _ => 1) j
        ((hη.of_le (by exact_mod_cast hj)).comp ρ.contDiff)
        ((hE.of_le (by simp)).sub contDiff_const) (t,w) Kη J₂ hKη
        (fun k hk => hEη k (hk.trans hj)) (fun k hk => hEj k (hk.trans hj))).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hKη) hJ₂
    refine (product_jet_bound X Y i (hX.of_le (by exact_mod_cast hi)) (hY.of_le (by exact_mod_cast hi))
      (t,w) (P₈*J₁*Kl) (P₈*Kη*J₂) (by dsimp [P₈]; positivity)
      (fun j hj => hXj j (hj.trans hi)) (fun j hj => hYj j (hj.trans hi))).trans ?_
    have hp : (2 : ℝ)^i ≤ P₈ := pow_le_pow_right₀ (by norm_num) hi
    calc
      _ ≤ P₈*(P₈*J₁*Kl)*(P₈*Kη*J₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
          (by dsimp [P₈]; positivity)) (by dsimp [P₈]; positivity)
      _ = K₃*(q^24*Real.exp (-D*t^2+B*q)) := by
        rw [Real.exp_add, show q^24 = q^8*q^16 by rw [← pow_add]]
        dsimp only [K₃,J₁,J₂]
        rw [show (2:ℝ)^24 = P₈*P₈*P₈ by norm_num [P₈]]
        ac_rfl
      _ ≤ K₃*((24 : ℕ).factorial * Real.exp (1+B+(1+B)^2/(2*D)) *
          Real.exp (-(D/2)*t^2)) := by
        exact mul_le_mul_of_nonneg_left (gaussian_absorbs_polynomial_exp D B t hD 24) hK₃
      _ = _ := by
        rw [show D/2 = lo/10 by dsimp [D]; ring]
        dsimp only [K]; ring
  · have hopen : IsOpen {p : ℝ × ℝ | 2 < |p.2|} :=
      isOpen_lt continuous_const (continuous_snd.abs)
    have he : (fun p => X p*Y p) =ᶠ[𝓝 (t,w)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds (lt_of_not_ge hw)] with p hp
      have hh : 2 ≤ |p.2| := (show 2 < |p.2| from hp).le
      simp [Y,hηzero _ hh]
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    cases i <;> simp [norm_iteratedFDeriv_zero, iteratedFDeriv_const_of_ne] <;>
      dsimp only [K] <;> positivity

end
end Window.Pairs
