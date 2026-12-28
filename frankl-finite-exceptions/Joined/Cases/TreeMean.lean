module

public import Joined.Cases.GainTransfer
public import Joined.Cases.GrowingClip
public import Joined.Cases.Statements
public import Joined.Tree.PureTreeMean
public import Joined.Tree.TreeMeanCoefficients
public import Joined.Tree.TreeRankWindow

@[expose] public section

/-! 25.2 on the growing clip: for each fixed group count `q`, the mean and the gain of the
chain cutoff are at most `(C / q) (1 + H s²)`, with `C` independent of `q`. -/

open Filter Finset Window WindowRanks WindowShort WindowTree
open scoped BigOperators Topology

namespace WindowCases

/-- The largest group count of 26.2. -/
noncomputable def clipGroups (s : Sequence) (K : ℕ → ℕ) (δ₀ : ℝ) (i : ℕ) : ℕ :=
  let S := ShortWidth s δ₀ K i
  2 * ⌊(S / budgetOne (Split.pure (s.params i) (K i)) S)^(1/100 : ℝ)⌋₊

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

theorem width_slope (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (hset : TailSetting s K c₁ δ₀) :
    Tendsto (fun i => ShortWidth s δ₀ K i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0) :=
  short_width_scale_small hset.1 hset.2.2.1 hc₁ hδ.1 hset.2.2.2.2.1 rank_ratios hset.2.2.2.1

theorem slope_pos (hc₁ : 0 < c₁) (hset : TailSetting s K c₁ δ₀) :
    ∀ᶠ i in atTop, 0 < (Split.pure (s.params i) (K i)).H :=
  (eventual_clipped_rank_window c₁ δ₀ hc₁ s K hset).mono fun _ h => h.2.2.1

theorem width_ratio_top (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (hset : TailSetting s K c₁ δ₀)
    (hw : Tendsto (ShortWidth s δ₀ K) atTop atTop) :
    Tendsto (fun i => ShortWidth s δ₀ K i /
      budgetOne (Split.pure (s.params i) (K i)) (ShortWidth s δ₀ K i)) atTop atTop :=
  growing_clip_effective_width _ _ hw
    (by simpa only [mul_comm] using width_slope hc₁ hδ hset)
    ((slope_pos hc₁ hset).mono fun _ h => h.le)

theorem clipGroups_top (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (hset : TailSetting s K c₁ δ₀)
    (hw : Tendsto (ShortWidth s δ₀ K) atTop atTop) :
    Tendsto (clipGroups s K δ₀) atTop atTop := by
  have h := (tendsto_nat_floor_atTop (α := ℝ)).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/100 by norm_num)).comp (width_ratio_top hc₁ hδ hset hw))
  refine tendsto_atTop_mono (fun i => ?_) h
  exact Nat.le_mul_of_pos_left _ two_pos

set_option maxHeartbeats 1000000 in
/-- 25.2 for each fixed `q`, with a constant independent of `q`. -/
theorem growing_tree_mean (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) (hw : Tendsto (ShortWidth s δ₀ K) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 8000 < q → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let L := clipLength s K δ₀ i
      let M := 4 * q * L
      expectation (univ : Finset (ChainOrders b)) (fun o => (familyCutoff b (s.family i) M L o : ℝ)) +
        mergerGain (familyTests b (s.family i) M L) / 3 ≤
          C / q * budgetOne b (ShortWidth s δ₀ K i) := by
  let v i := Split.pure (s.params i) (K i)
  let L := clipLength s K δ₀
  let B i := budgetOne (v i) (ShortWidth s δ₀ K i)
  have hG := clipGroups_top hc₁ hδ hset hw
  have hA := width_ratio_top hc₁ hδ hset hw
  have hclip (q : ℕ) (hq : 1 ≤ q) := growing_clip_of c₁ hc₁ δ₀ hδ h22 s K hset hw (fun _ => q) L
    ((hG.eventually_ge_atTop q).mono fun i hi => ⟨hq, hi⟩) (Eventually.of_forall fun _ => rfl)
  obtain ⟨C₁, hC₁, hrej⟩ := (hclip 1 le_rfl).2.2.2.2.1
  let C := 11 + 640 * (C₁ + 1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun q hq => ?_⟩
  have hq₀ : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq₀
  let h : ℝ := 513/256
  obtain ⟨C₀, c₀, κ, δtree, ε, k₀, T, hC₀, hc₀, hκ, hδtree, hε, htree⟩ :=
    pure_tree_mean_density 8 q le_rfl (by omega) h (by norm_num [h]) (by norm_num [h])
  obtain ⟨C₂, E, hC₂, hE, hcoeff⟩ := tree_mean_coefficients q 8 T h (by norm_num [h]) C₀ c₀ hC₀.le
  let e := min c₀ 1
  have he : 0 < e := lt_min hc₀ one_pos
  obtain ⟨_, hslope, _, _, _, ⟨_, hgeo⟩, hwide, _⟩ := hclip (2*q) (by omega)
  obtain ⟨_, _, hcube, _⟩ := hclip q hq₀
  have hL₁ : ∀ᶠ i in atTop, 1 ≤ L i := hgeo.mono fun i h => h.1
  have hB₁ : ∀ᶠ i in atTop, 1 ≤ B i := (slope_pos hc₁ hset).mono fun i hi => by
    change 1 ≤ 1 + (v i).H * _
    have : 0 ≤ (v i).H * (ShortWidth s δ₀ K i)^2 := mul_nonneg hi.le (sq_nonneg _)
    linarith
  let d i := (C₁ + 1) * B i / L i
  have hd : Tendsto d atTop (𝓝 0) := by
    have h₁ : Tendsto (fun i => (C₁ + 1) * (ShortWidth s δ₀ K i / B i)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hA).const_mul (C₁ + 1)
    refine squeeze_zero' ?_ ?_ h₁
    · filter_upwards [hB₁] with i hb
      dsimp only [d]; positivity
    · filter_upwards [hB₁, hwide 1, tendsto_atTop.mp hw 1] with i hb hl hw
      have hw₀ : 0 < ShortWidth s δ₀ K i := by linarith
      rw [inv_div, mul_div_assoc']
      dsimp only [d]
      rw [one_mul] at hl
      exact div_le_div_of_nonneg_left (by positivity) hw₀ hl.le
  have hdp : Tendsto (fun i => (d i)^e) atTop (𝓝 0) := by
    have := hd.rpow_const (Or.inr he.le : (0 : ℝ) ≠ 0 ∨ 0 ≤ e)
    rwa [Real.zero_rpow he.ne'] at this
  have hη₁ : 0 < 1 / (q * (4 * q * (E + 1) * (C₁ + 1))) := by positivity
  have hη₂ : 0 < 1 / (q * (C₂ + 1)) := by positivity
  filter_upwards [hrej, hL₁, hB₁, hd.eventually (gt_mem_nhds hδtree),
    hdp.eventually (gt_mem_nhds hη₁), hcube.eventually (gt_mem_nhds hη₂),
    hslope.eventually (gt_mem_nhds one_pos), slope_pos hc₁ hset,
    eventual_pure_tree_rank_window c₁ δ₀ ε hc₁ hε s K hset q k₀ hq₀, hset.2.2.1,
    hset.1.2.1.eventually_ge_atTop (max q 5), hL₁, hwide 2, tendsto_atTop.mp hw 1]
    with i hrej hL hB hdt hdp hcube hslope hH hwin ⟨hK, hm⟩ hr hL₁ hLw hw₁
  intro b L' M
  change (L i : ℝ) * b.reject (s.family i) (L i) ≤ C₁ * B i at hrej
  have hLr : (1 : ℝ) ≤ L i := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L i := by linarith
  have hk : ((8*q*L i : ℕ) : ℝ) ≤ 1 / b.H := by
    rw [le_div_iff₀ hH]
    have e₁ : b.H * ((4*(2*q)*L i : ℕ) : ℝ) = ((8*q*L i : ℕ) : ℝ) * b.H := by push_cast; ring
    rw [← e₁]; exact hslope.le
  have hL₂ : 2 ≤ L i := by
    have : (2 : ℝ) ≤ L i := by linarith
    exact_mod_cast this
  have hwin := hwin (8*q*L i) hk (by nlinarith)
  rw [Nat.mul_div_cancel_left (L i) (by omega : 0 < 8*q)] at hwin
  obtain ⟨hqr, -, hMK, hMg, hO, hlarge, hk₀, hg₀, hRatio, hSq⟩ := hwin
  change 8*M ≤ K i at hMK
  change 8*M ≤ b.g at hMg
  have hd₀ : 0 < d i := by dsimp only [d]; positivity
  have hdr : b.reject (s.family i) (L i) ≤ d i := by
    change _ ≤ (C₁ + 1) * B i / L i
    rw [le_div_iff₀ hL₀]
    linarith
  have hbase := hset.1.1 i
  have hr5 : 5 ≤ (s.params i).r := (le_max_right _ _).trans hr
  have hqr' : (q : ℝ) ≤ (s.params i).r := by exact_mod_cast (le_max_left _ _).trans hr
  have ht := htree (s.params i) (K i) (L i) (s.family i) hbase.2.2.2.2.2.1 hbase.2.2.2.2.1 hm.le hK
    hbase.2.1 hbase.2.2.1 hqr hL hMK hMg hO hlarge hk₀ hg₀ hRatio (d i) hd₀ hdt.le hdr
  dsimp only at ht
  have hc := hcoeff (M : ℝ) (L i) (K i) (d i) hL₀.le (by
      dsimp only [M]; push_cast
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
      nlinarith) (by exact_mod_cast (show 0 < K i by omega)) hd₀.le
  have hLM : L i ≤ M := by dsimp only [M]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hIm : 5 * K i ≤ b.m := by
    change 5 * K i ≤ (s.params i).t + (s.params i).r * K i
    nlinarith
  have hOm : 4 * b.g ≤ b.N := by
    change 4*((s.params i).r*b.g) ≤ 5*b.N at hO
    nlinarith
  rw [← expectation_familyCutoff b hm.le hK hbase.2.2.2.2.2.1 8 q (M := M) (L := L i)
      (by change M ≤ K i; omega) (by omega) (by change K i + L i ≤ b.m; omega) (by omega)
      (fun z => (z : ℝ)),
    ← mergerGain_eq_pairGain b hm.le hK hbase.2.2.2.2.2.1 8 q (M := M) (L := L i)
      (by change M ≤ K i; omega) (by omega)] at ht
  refine ht.trans ?_
  have ht₂ := add_le_add_right hc ((8 : ℕ) / (q : ℝ) + 1 / ((s.params i).r : ℝ))
  refine (le_trans (le_of_eq ?_) ht₂).trans ?_
  · rfl
  have hMd : (M : ℝ) * d i = 4 * q * (C₁ + 1) * B i := by
    dsimp only [M, d, L']; push_cast
    change 4 * (q : ℝ) * (L i : ℝ) * _ = _
    field_simp
  have hB₀ : 0 < B i := by linarith
  have hK₀ : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i by omega)
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hL.trans hLM
  have t₁ : (M : ℝ)^2 / K i ≤ 1 / (q * (C₂ + 1)) * B i := by
    have h₁ : (M : ℝ)^3 / K i / B i < 1 / (q * (C₂ + 1)) := hcube
    rw [div_lt_iff₀ hB₀] at h₁
    refine le_trans ?_ h₁.le
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hM₁ (by norm_num)) hK₀.le
  have hq6 : (q : ℝ) * q ≤ (q : ℝ)^7 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
    calc (q : ℝ) * q = (q : ℝ)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ this (by norm_num)
  have t₂ : 160 * (M : ℝ) * (d i / (q : ℝ)^(8-1)) ≤ 640 * (C₁ + 1) / q * B i := by
    have e₁ : 160 * (M : ℝ) * (d i / (q : ℝ)^(8-1)) = 160 * (M * d i) / (q : ℝ)^7 := by
      norm_num; ring
    rw [e₁, hMd, div_le_iff₀ (by positivity)]
    have e₂ : 640 * (C₁ + 1) / q * B i * (q : ℝ)^7 = 640 * (C₁ + 1) * B i / q * (q : ℝ)^7 := by ring
    have e₃ : 160 * (4 * q * (C₁ + 1) * B i) = 640 * (C₁ + 1) * B i / q * (q * q) := by
      field_simp; ring
    rw [e₂, e₃]
    exact mul_le_mul_of_nonneg_left hq6 (by positivity)
  have t₃ : E * M * (d i)^(1 + e) ≤ 1 / q * B i := by
    rw [Real.rpow_add hd₀, Real.rpow_one]
    have e₁ : E * M * (d i * (d i)^e) = E * (M * d i) * (d i)^e := by ring
    rw [e₁, hMd]
    calc
      _ ≤ (E + 1) * (4 * q * (C₁ + 1) * B i) * (1 / (q * (4 * q * (E + 1) * (C₁ + 1)))) := by
        gcongr
        · linarith
      _ = _ := by field_simp
  have t₄ : C₂ * ((M : ℝ)^2 / K i) ≤ 1 / q * B i := by
    calc
      _ ≤ (C₂ + 1) * (1 / (q * (C₂ + 1)) * B i) := by gcongr; linarith
      _ = _ := by field_simp
  have t₅ : ((8 : ℕ) : ℝ) / q + 1 / ((s.params i).r : ℝ) ≤ 9 / q * B i := by
    have h₁ : 1 / ((s.params i).r : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hq' hqr'
    have h₂ : 9 / (q : ℝ) ≤ 9 / q * B i := le_mul_of_one_le_right (by positivity) hB
    have h₃ : ((8 : ℕ) : ℝ) / q + 1 / q = 9 / q := by push_cast; ring
    linarith
  have e₀ : C / q * budgetOne b (ShortWidth s δ₀ K i) = 9 / q * B i + (1 / q * B i +
      640 * (C₁ + 1) / q * B i + 1 / q * B i) := by
    change C / q * B i = _
    dsimp only [C]; ring
  rw [e₀]
  exact add_le_add t₅ (add_le_add (add_le_add t₄ t₂) t₃)

end WindowCases
