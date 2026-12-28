module

public import Joined.Window.CaseE
public import Joined.Window.RankCentral

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window

theorem transition_bound_of_relative_error {s : Sequence} (hs : s.Base) {K : ℕ → ℕ}
    (hPure : PureWidths s K) {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ₀)
    (hA : AssumptionA s K c₁) (hClose : RelClose s K) (err : ℕ → ℝ)
    (hErrPos : ∀ᶠ i in atTop, 0 ≤ err i)
    (hErr : ∀ᶠ i in atTop, (relDistance (s.family i) (block (s.params i) (K i)) : ℝ) ≤
      err i * (block (s.params i) (K i)).card) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤
      1 + L * err i * (Split.pure (s.params i) (K i)).P := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  let U i := (b i).transition (s.family i) δ₀
  obtain ⟨_, _, _, _, hRanks⟩ := rank_ratios.2.2 c₁ hc₁
  obtain ⟨C, hC, hB⟩ := (hRanks s K hs hPure hA).2.2.1.1
  obtain ⟨c, _, hc, _, hWin⟩ := central_rank_atoms c₁ hc₁ s K hs hPure hA 1 zero_lt_one
  have hSmall := short_width_scale_small hs hPure hc₁ hδ hA rank_ratios hClose
  let L := C / (c * δ₀)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  filter_upwards [hB, (central_scale hs hPure hA).2, hWin, hErr, hErrPos,
    hSmall.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with i hB hi hWin hErr hErr₀ hsU
  obtain ⟨hH, hEll, hP, hW, _, _⟩ := hi
  have hDen : (0 : ℝ) < (slice (a i).n (a i).d).card := by
    by_contra! hd
    have hz : ((slice (a i).n (a i).d).card : ℝ) = 0 := le_antisymm hd (Nat.cast_nonneg _)
    unfold Split.W at hW
    rw [hz, div_zero] at hW
    exact (lt_irrefl _ hW).elim
  let I := Icc 1 (U i - 1)
  have hI : I.card = U i - 1 := by simp [I, Nat.card_Icc]
  have hU : 1 ≤ U i := (transition_spec (b i) (s.family i) hδ.le).1
  have hLower : ((U i : ℝ) - 1) * (c * (b i).W 0 * δ₀) ≤
      ∑ l ∈ I, (b i).W (-(l : ℤ)) * (b i).reject (s.family i) l := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hU, ← hI, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro l hl
    obtain ⟨hl₀, hl₁⟩ := mem_Icc.mp hl
    have hlU : l < U i := by omega
    have hrej := (transition_spec (b i) (s.family i) hδ.le).2.2 l hl₀ hlU
    have hsUi : (U i : ℝ) * (b i).H < 1 := hsU
    have hwin : |((-(l : ℤ) : ℤ) : ℝ)| ≤ 1 / (b i).H := by
      push_cast
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      apply (le_div_iff₀ hH).mpr
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlU.le) hH.le).trans hsUi.le
    exact mul_le_mul (hWin _ hwin).1 hrej.le hδ.le
      ((mul_nonneg hc.le hW.le).trans (hWin _ hwin).1)
  change |((block (a i) (K i)).card : ℝ) / (slice (a i).n (a i).d).card| ≤
    C * |(b i).W 0 / (b i).H| at hB
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hDen.le),
    abs_of_nonneg (div_nonneg hW.le hH.le)] at hB
  have hUpper := (sum_missing_rank_mass (a i) (K i) (s.family i) I).trans
    ((div_le_div_of_nonneg_right hErr hDen.le).trans
      (by simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hB hErr₀))
  have hBound : ((U i : ℝ) - 1) * (c * δ₀) ≤ err i * C / (b i).H := by
    apply (mul_le_mul_iff_right₀ hW).mp
    convert hLower.trans hUpper using 1 <;> ring
  have hpH : 1 ≤ (b i).H * (b i).P := by
    unfold Split.H
    rw [add_mul, one_div_mul_cancel hP.ne']
    exact le_add_of_nonneg_left (mul_nonneg hEll hP.le)
  have hInvH : 1 / (b i).H ≤ (b i).P := (div_le_iff₀ hH).mpr (by simpa [mul_comm] using hpH)
  have h₁ : ((U i : ℝ) - 1) ≤ err i * C / (b i).H / (c * δ₀) :=
    (le_div_iff₀ (mul_pos hc hδ)).mpr hBound
  have h₂ : err i * C / (b i).H / (c * δ₀) ≤ L * err i * (b i).P := by
    calc
      _ = L * err i * (1 / (b i).H) := by unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hInvH (mul_nonneg hL.le hErr₀)
  change (U i : ℝ) ≤ 1 + L * err i * (b i).P
  linarith only [h₁.trans h₂]

theorem caseE_error_power {s : Sequence} (hs : s.Base)
    (hZ : Tendsto (fun i => (s.params i).Z) atTop (𝓝 0)) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C)
    (hPow : ∀ᶠ i in atTop, (s.params i).W ^ ρ ≤ (s.params i).lam) :
    ∀ᶠ i in atTop, 0 ≤ caseE_error (s.params i) C ∧
      caseE_error (s.params i) C ≤ 2 * C * (s.params i).W ^ (-(ρ / 8)) := by
  have hW := Sequence.width_tendsto hs
  have hLog := (isLittleO_log_rpow_atTop (r := ρ/2) (by positivity)).bound
    (zero_lt_one : (0 : ℝ) < 1)
  filter_upwards [hW.eventually_gt_atTop 1, hW.eventually hLog, hPow,
    hZ.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with i hWi hl hp hz
  let a := s.params i
  have hw : 0 < a.W := zero_lt_one.trans hWi
  have hh : 0 ≤ Real.log a.W := Real.log_nonneg hWi.le
  have hl' : Real.log a.W ≤ a.W ^ (ρ / 2) := by
    change ‖Real.log a.W‖ ≤ 1 * ‖a.W ^ (ρ/2)‖ at hl
    simpa [Real.norm_eq_abs, abs_of_nonneg hh, abs_of_nonneg (Real.rpow_nonneg hw.le _)] using hl
  have hLam : 0 < a.lam := (Real.rpow_pos_of_pos hw _).trans_le hp
  have hb : 0 ≤ Real.log a.W / a.lam := div_nonneg hh hLam.le
  refine ⟨mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hb _)) (by unfold Parameters.Z; positivity), ?_⟩
  have hDiv : Real.log a.W / a.lam ≤ a.W ^ (-(ρ / 2)) := by
    calc
      _ ≤ a.W ^ (ρ/2) / a.W ^ ρ :=
        (div_le_div_of_nonneg_right hl' hLam.le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hw.le _) (Real.rpow_pos_of_pos hw _) hp)
      _ = _ := by rw [← Real.rpow_sub hw]; congr 1; ring
  have hRoot : (Real.log a.W / a.lam) ^ (1/4 : ℝ) ≤ a.W ^ (-(ρ / 8)) := by
    refine (Real.rpow_le_rpow hb hDiv (by norm_num : (0 : ℝ) ≤ 1/4)).trans_eq ?_
    rw [← Real.rpow_mul hw.le]
    congr 1
    ring
  unfold caseE_error
  calc
    _ ≤ (C * a.W ^ (-(ρ / 8))) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRoot hC.le) (by linarith : 1 + a.Z ≤ 2)
        (by unfold Parameters.Z; positivity) (by positivity)
    _ = _ := by ring

theorem caseE_smallZ_block {s : Sequence} (hs : s.Base) (hm : s.Maximum)
    (hE : CaseE s) (hZ : Tendsto (fun i => (s.params i).Z) atTop (𝓝 0))
    (hG3 : Stmt_G3) {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3)
    (hδ : 0 < δ₀) (hX1 : Stmt_X1 c₁ δ₀) : s.EventuallyBlock := by
  obtain ⟨ρ₀, hρ₀, hPow₀⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ i in atTop, (s.params i).W ^ ρ ≤ (s.params i).lam := by
    rcases hE.2.2 with ⟨c, hc, hLower⟩ | hPow
    · have hf := hZ.eventually (gt_mem_nhds hc)
      obtain ⟨i, hi, hj⟩ := (hLower.and hf).exists
      exact (not_lt_of_ge hi hj).elim
    · exact hPow
  let ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ zero_lt_one
  have hρ₁ : ρ ≤ 1 := min_le_right _ _
  have hPow : ∀ᶠ i in atTop, (s.params i).W ^ ρ ≤ (s.params i).lam := by
    filter_upwards [hPow₀, (Sequence.width_tendsto hs).eventually_ge_atTop 1] with i hi hw
    exact (Real.rpow_le_rpow_of_exponent_le hw (min_le_left _ _)).trans hi
  obtain ⟨K, hPure, hNear, hn⟩ := nearest_width_sequence hs
  obtain ⟨hA, _⟩ := near_width_A hs hPure hc₁' hn
  obtain ⟨C, hC, hG3⟩ := hG3 s hs hE.1 hE.2.1 (caseE_log_width hs hE)
  let err i := caseE_error (s.params i) C
  have hErr := hG3 K (Eventually.of_forall hNear)
  have hrate := caseE_error_power hs hZ hρ hC hPow
  have hClose : RelClose s K := by
    intro ε hε
    have he := (caseE_error_tendsto hs hE hC).eventually (gt_mem_nhds hε)
    filter_upwards [hErr, he] with i hi hei
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using
      hi.trans (mul_le_mul_of_nonneg_right hei.le (Nat.cast_nonneg _))
  obtain ⟨L, hL, hWidth⟩ := transition_bound_of_relative_error hs hPure hc₁ hδ hA hClose
    err (hrate.mono fun _ hi => hi.1) hErr
  have hKW := (near_width_rates hs hPure hn).1.eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  let γ := ρ / 16
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hExp : 0 < 1/2 - γ := by dsimp [γ]; linarith
  have hKT : Tendsto (fun i => (K i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hA.1
  let M := L * (2 * C) * 2 ^ (ρ / 8)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hGrow := ((tendsto_rpow_atTop hγ).comp hKT).eventually_ge_atTop (2 * M)
  have hGrow' := ((tendsto_rpow_atTop hExp).comp hKT).eventually_ge_atTop 2
  have hShort : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1/2 - ρ) := by
    refine ⟨γ, hγ, ?_⟩
    filter_upwards [hWidth, hrate, hKW, hGrow, hGrow', hKT.eventually_gt_atTop 0,
      (Sequence.width_tendsto hs).eventually_gt_atTop 0] with i hi hrate hKW hGrow hGrow' hk hw
    let k : ℝ := K i
    let a := s.params i
    have hb : k / 2 ≤ a.W := by
      have h := (div_lt_iff₀ hw).mp hKW
      linarith
    have hr : a.W ^ (-(ρ / 8)) ≤ 2 ^ (ρ / 8) * k ^ (-(ρ / 8)) := by
      have h := Real.rpow_le_rpow_of_nonpos (show 0 < k / 2 by positivity) hb
        (show -(ρ / 8) ≤ 0 by linarith)
      refine h.trans_eq ?_
      rw [Real.div_rpow hk.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have hp : (Split.pure a (K i)).P = k ^ (1/2 : ℝ) := Real.sqrt_eq_rpow _
    have h₁ : L * err i * (Split.pure a (K i)).P ≤ M * k ^ (1/2 - 2 * γ) := by
      calc
        _ ≤ L * (2 * C * (2 ^ (ρ / 8) * k ^ (-(ρ / 8)))) * (Split.pure a (K i)).P :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hrate.2.trans (mul_le_mul_of_nonneg_left hr (by positivity))) hL.le)
            (Real.sqrt_nonneg _)
        _ = _ := by
          rw [hp, show 1/2 - 2*γ = -(ρ / 8) + 1/2 by unfold γ; ring, Real.rpow_add hk]
          unfold M
          ring
    have h₂ : M * k ^ (1/2 - 2 * γ) ≤ k ^ (1/2 - γ) / 2 := by
      have hm : M ≤ k ^ γ / 2 := by change 2 * M ≤ k ^ γ at hGrow; linarith
      calc
        _ ≤ (k ^ γ / 2) * k ^ (1/2 - 2 * γ) :=
          mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hk.le _)
        _ = _ := by rw [div_mul_eq_mul_div, ← Real.rpow_add hk]; congr 2; ring
    change 2 ≤ k ^ (1/2 - γ) at hGrow'
    change ShortWidth s δ₀ K i ≤ k ^ (1/2 - γ)
    linarith only [hi, h₁, h₂, hGrow']
  exact hX1 s K hs hm hPure hClose hA (Or.inr hShort) (fun _ => hShort)

end Window
