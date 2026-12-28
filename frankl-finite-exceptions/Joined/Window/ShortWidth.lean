module

public import Joined.Window.Parameters
public import Joined.Window.Ranks
public import Joined.Window.WidthChoice

@[expose] public section

open Filter Finset
open scoped Topology BigOperators

namespace Window

theorem short_width_scales {s : Sequence} (hs : s.Base) {K : ℕ → ℕ}
    (hPure : PureWidths s K) {c₁ : ℝ} (hc₁ : 0 < c₁) (hA : AssumptionA s K c₁)
    (hRank : Stmt_21_1) :
    let b i := Split.pure (s.params i) (K i)
    Tendsto (fun i => (b i).H) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop, 0 < (b i).H ∧ 0 < (b i).W 0 ∧ 0 < (b i).ell) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  obtain ⟨c, C, _, _, h⟩ := hRank.2.2 c₁ hc₁
  have hEll := (h s K hs hPure hA).2.1
  have hLpos := hEll.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hK : Tendsto K atTop atTop := hA.1
  have hKt : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hP := Real.tendsto_sqrt_atTop.comp hKt
  have hβ : ∀ᶠ i in atTop, (b i).β < 1 := by
    have ht := hA.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [ht, hPure] with i hi hp
    obtain ⟨ha, _⟩ := width_identities (hs.1 i).1 (K i) hp.2 hp.1
    have han : 0 ≤ (b i).α := by rw [ha]; positivity
    exact lt_of_le_of_lt (by linarith) hi
  have hL : Tendsto (fun i => (b i).ell) atTop (𝓝 0) := by
    have ht := hEll.mul hA.2.2.1
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hPure] with i hi
    obtain ⟨hα, hβ⟩ := width_identities (hs.1 i).1 (K i) hi.2 hi.1
    have ht : (0 : ℝ) < (a i).t := by exact_mod_cast (show 0 < (a i).t from (hs.1 i).1.2.1)
    have hm : (0 : ℝ) < (b i).m := by
      have hp : 0 < (a i).t + (a i).r * K i := Nat.add_pos_left (hs.1 i).1.2.1 _
      exact_mod_cast hp
    have hu : (0 : ℝ) ≤ (a i).u := by exact_mod_cast (hs.1 i).2.2.1
    have ha : 0 < (b i).α + (b i).β := by
      rw [hα, hβ]
      positivity
    exact div_mul_cancel₀ _ ha.ne'
  have hH : Tendsto (fun i => (b i).H) atTop (𝓝 0) := by
    have ht := hL.add hP.inv_tendsto_atTop
    rw [add_zero] at ht
    change Tendsto (fun i => (b i).ell + 1 / Real.sqrt (K i)) atTop (𝓝 0)
    simpa only [one_div, Function.comp_apply, Pi.inv_apply] using ht
  refine ⟨hH, ?_⟩
  filter_upwards [hPure, hβ, hLpos, hK.eventually_ge_atTop 1] with i hi hb hiEll hKi
  have hv := (hs.1 i).1
  have ht : (0 : ℝ) < (a i).t := by exact_mod_cast (show 0 < (a i).t from hv.2.1)
  have hm : (0 : ℝ) < (b i).m := by
    have hp : 0 < (a i).t + (a i).r * K i := Nat.add_pos_left hv.2.1 _
    exact_mod_cast hp
  have hu : (0 : ℝ) ≤ (a i).u := by exact_mod_cast (hs.1 i).2.2.1
  obtain ⟨hα, hβ'⟩ := width_identities hv (K i) hi.2 hi.1
  have ha : 0 < (b i).α + (b i).β := by
    rw [hα, hβ']
    positivity
  have hEpos : 0 < (b i).ell := by simpa using (lt_div_iff₀ ha).mp hiEll
  have hKℝ : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i from hKi)
  have hHpos : 0 < (b i).H := add_pos hEpos (div_pos zero_lt_one (Real.sqrt_pos.mpr hKℝ))
  have hN : (0 : ℝ) < (b i).N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hgr : (3 : ℝ) ≤ (a i).r := by exact_mod_cast hv.1
  have hb' : ((a i).r : ℝ) * ((b i).g : ℝ) < 2 * ((b i).N : ℝ) := by
    unfold Split.β Split.e at hb
    have he : ((a i).r : ℝ) * ((b i).g : ℝ) / (b i).N < 2 := by
      rw [mul_div_assoc]
      linarith
    exact (div_lt_iff₀ hN).mp he
  have hgN : (b i).g ≤ (b i).N := by
    exact_mod_cast (show ((b i).g : ℝ) ≤ (b i).N by nlinarith [Nat.cast_nonneg (α := ℝ) (b i).g])
  have hkm : K i ≤ (b i).m := by
    have hf := Nat.mul_le_mul_right (K i) (show 1 ≤ (a i).r from (by decide : 1 ≤ 3).trans hv.1)
    change K i ≤ (a i).t + (a i).r * K i
    omega
  have hcard := rank_card (b i) hi.2.le (K i) (b i).g (by
    change K i + ((a i).d - K i) = (a i).d
    exact Nat.add_sub_of_le hi.1)
  rw [show ((K i : ℤ) - (b i).K) = 0 by change ((K i : ℤ) - K i) = 0; simp] at hcard
  have hden : 0 < (slice (a i).n (a i).d).card := by
    unfold slice
    rw [card_powersetCard, card_fin]
    exact Nat.choose_pos (le_trans (Nat.le_add_left _ _) hv.2.2)
  refine ⟨hHpos, ?_, hEpos⟩
  unfold Split.W
  rw [hcard]
  exact div_pos (by exact_mod_cast Nat.mul_pos (Nat.choose_pos hkm) (Nat.choose_pos hgN))
    (by exact_mod_cast hden)


theorem short_width_scale_small {s : Sequence} (hs : s.Base) {K : ℕ → ℕ}
    (hPure : PureWidths s K) {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ₀)
    (hA : AssumptionA s K c₁) (hRank : Stmt_21_1) (hClose : RelClose s K) :
    Tendsto (fun i => ShortWidth s δ₀ K i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  let U i := (b i).transition (s.family i) δ₀
  obtain ⟨_, _, _, _, hRanks⟩ := hRank.2.2 c₁ hc₁
  have h := hRanks s K hs hPure hA
  obtain ⟨C, hC, hB⟩ := h.2.2.1.1
  obtain ⟨hHT, hPos⟩ := short_width_scales hs hPure hc₁ hA hRank
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c', _, hc', _, hWin⟩ := h.2.2.2.1 ε hε
  have hsmallH := hHT.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  let τ := δ₀ * c' * ε / (8 * C)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hRel := hClose τ hτ
  filter_upwards [hB, hPos, hWin, hsmallH, hRel] with i hB hPos hWin hHi hRel
  obtain ⟨hpH, hpW, _⟩ := hPos
  have hDen : (0 : ℝ) < (slice (a i).n (a i).d).card := by
    by_contra! hbad
    have hz : ((slice (a i).n (a i).d).card : ℝ) = 0 := le_antisymm hbad (Nat.cast_nonneg _)
    change 0 < (b i).W 0 at hpW
    unfold Split.W at hpW
    rw [hz, div_zero] at hpW
    exact (lt_irrefl _ hpW).elim
  have hUpos : (0 : ℝ) ≤ U i := Nat.cast_nonneg _
  have hDhi :
      (relDistance (s.family i) (block (a i) (K i)) : ℝ) /
        (slice (a i).n (a i).d).card ≤ τ * C * (b i).W 0 / (b i).H := by
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hRel
    change |((block (a i) (K i)).card : ℝ) / (slice (a i).n (a i).d).card| ≤
      C * |(b i).W 0 / (b i).H| at hB
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hDen.le),
      abs_of_nonneg (div_nonneg hpW.le hpH.le)] at hB
    exact (div_le_div_of_nonneg_right hRel hDen.le).trans
      (by simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hB hτ.le)
  change dist ((U i : ℝ) * (b i).H) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hUpos hpH.le)]
  by_contra! hBig
  let Q := ⌊ε / (2 * (b i).H)⌋₊
  have hpD : 0 < 2 * (b i).H := by positivity
  have hQlo := (div_lt_iff₀ hpD).mp (Nat.lt_floor_add_one (ε / (2 * (b i).H)))
  have hQhi := (le_div_iff₀ hpD).mp (Nat.floor_le (show 0 ≤ ε / (2 * (b i).H) by positivity))
  have hQlt : Q < U i := by
    change ((Q : ℝ) * (2 * (b i).H) ≤ ε) at hQhi
    exact_mod_cast (show (Q : ℝ) < U i by
      apply (mul_lt_mul_iff_right₀ hpH).mp
      linarith)
  have hQH : ε / 4 < (Q : ℝ) * (b i).H := by
    change ε < ((Q : ℝ) + 1) * (2 * (b i).H) at hQlo
    nlinarith only [hQlo, hHi]
  let I := Finset.Icc 1 Q
  have hI : I.card = Q := by simp [I, Nat.card_Icc]
  have hLower :
      (Q : ℝ) * (c' * (b i).W 0 * δ₀) ≤
        ∑ l ∈ I, (b i).W (-(l : ℤ)) * (b i).reject (s.family i) l := by
    rw [← hI, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro l hl
    obtain ⟨hl₀, hlQ⟩ := mem_Icc.mp hl
    have hrej := (transition_spec (b i) (s.family i) hδ.le).2.2 l hl₀ (hlQ.trans_lt hQlt)
    have hlR : (l : ℝ) ≤ Q := by exact_mod_cast hlQ
    have hwin : |((-(l : ℤ) : ℤ) : ℝ)| ≤ ε / (b i).H := by
      push_cast
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      apply (le_div_iff₀ hpH).mpr
      exact (mul_le_mul_of_nonneg_right hlR hpH.le).trans (by linarith)
    exact mul_le_mul (hWin _ hwin).1 hrej.le hδ.le
      ((mul_nonneg hc'.le hpW.le).trans (hWin _ hwin).1)
  have hTotal := hLower.trans ((sum_missing_rank_mass (a i) (K i) (s.family i) I).trans hDhi)
  have hTotal' := mul_le_mul_of_nonneg_right hTotal hpH.le
  rw [div_mul_cancel₀ _ hpH.ne'] at hTotal'
  have hScaled : (Q : ℝ) * (b i).H * (δ₀ * c') ≤ τ * C := by
    apply (mul_le_mul_iff_right₀ hpW).mp
    nlinarith only [hTotal']
  have hτC : τ * C = δ₀ * c' * ε / 8 := by
    unfold τ
    field_simp
  have hcδ : 0 < δ₀ * c' := mul_pos hδ hc'
  rw [hτC] at hScaled
  have hContradiction := mul_lt_mul_of_pos_right hQH hcδ
  nlinarith only [hScaled, hContradiction, mul_pos hcδ hε]

end Window
