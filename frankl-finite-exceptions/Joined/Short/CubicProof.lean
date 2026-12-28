module

public import Joined.Full.Designation
public import Joined.Short.CubicAux
public import Joined.Short.CurvatureStep

@[expose] public section

/-! **27.1(a)**: `𝖰 = o(𝖣₁)` on every clip of the range. -/

open Filter Finset Window WindowRanks WindowTree WindowCases WindowFull
open scoped BigOperators Topology

namespace WindowShort

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
theorem cubic_estimate (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) (hcase : CurvatureCase δ₀ s K) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₄ : ρ ≤ 1/4) (hsc : CurvatureScales s K (ShortWidth s δ₀ K) ρ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    CubicEstimate s K (ShortWidth s δ₀ K) ε₀ (ρ / 11) := by
  intro J q hJ hq L hL₁ hL μ c hproj hμ ε hε
  obtain ⟨F₁₂, _, hF₁₂, _, hclip⟩ := curvature_clip hc₁ hδ h22 hset hcase hρ hρ₄ hsc hε₀
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  let S := ShortWidth s δ₀ K
  let v i := Split.pure (s.params i) (K i)
  let M i := 4 * q * L i
  have hq₁ : 1 ≤ q := by omega
  have hS (i : ℕ) : 1 ≤ S i := shortWidth_pos s hδ.1.le K i
  have hLM (i : ℕ) : L i ≤ M i := Nat.le_mul_of_pos_left _ (by omega)
  have hM (i : ℕ) : 1 ≤ M i := (hL₁ i).trans (hLM i)
  obtain ⟨hLt, hwide, hMH, hd, -, -, h12⟩ := hclip q hq₁ L hL
  change Tendsto (fun i => (M i : ℝ) * (v i).H) atTop (𝓝 0) at hMH
  have hMP : LittleO (fun i => (M i : ℝ)) fun i => (v i).P :=
    scale_of_slope hs hP hA (fun i => by exact_mod_cast hM i) hMH
  have hV := cutoffSequence_valid (L := L) (μ := μ) (c := c) hs hc₁ hP hA hM
    (Eventually.of_forall hLM) hMP hMH
  have h4 : FourthMoment s K S M L := fourth_of_twelfth' hS ⟨F₁₂, hF₁₂, h12⟩
  obtain ⟨F, hF, h2⟩ := second_of_fourth h4 (Eventually.of_forall hS)
  have hcurv : Tendsto (fun i => (M i : ℝ)^2 / K i) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun i => hx.trans_le (by positivity),
      fun η hη => ?_⟩
    filter_upwards [hMP (min 1 (η/2)) (by positivity), (central_scale hs hP hA).2,
      hA.1.eventually_ge_atTop 1] with i h hsc hK
    have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
    have hP₀ : 0 < (v i).P := hsc.2.2.1
    have hP₂ : (v i).P^2 = K i := Real.sq_sqrt hK₀.le
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hP₀] at h
    rw [div_lt_iff₀ hK₀, ← hP₂]
    have hm : 0 < min 1 (η/2) := by positivity
    calc (M i : ℝ)^2 ≤ (min 1 (η/2) * (v i).P)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
      _ = min 1 (η/2) * min 1 (η/2) * (v i).P^2 := by ring
      _ ≤ 1 * (η/2) * (v i).P^2 := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
      _ < _ := by have : 0 < (v i).P^2 := by positivity
                  nlinarith
  obtain ⟨C, c', κ, κ', δ₁, k₀, hC, hc', hκ, hκ', hδ₁, hcore⟩ := core_index_J J q hJ hq
  obtain ⟨C₃, hC₃, hres⟩ := residual_bound hc₁ hV hproj
  let B₀ := ⌈4 / κ⌉₊
  have hB₀ : 2 ≤ (κ/2) * B₀ := by
    have h₁ : 4 / κ ≤ B₀ := Nat.le_ceil _
    rw [div_le_iff₀ hκ] at h₁
    linarith
  let T := tiltConstant 1
  have hT : 0 < T := tiltConstant_pos one_pos
  let A := 1 + 4 * 5200000 / ε
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hAε : 5200000 / A ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have e : ε / 4 * A = ε / 4 + 5200000 := by dsimp only [A]; field_simp
    rw [e]; linarith
  obtain ⟨W₁, hW₁, hfail⟩ := failure_cubic C c' T A B₀ J q hC hT (by linarith) hq₁
  obtain ⟨W₂, hW₂, hrows⟩ := rows_cubic T A (C₃ * 485) (12 * F) hT (by linarith) (by positivity)
    (by positivity)
  obtain ⟨η₁, hη₁, hsmall⟩ := small_missing (h := 2.01) 1 hκ hκ' hδ₁ (by norm_num)
  let c₂ := min c' 1
  have hc₂ : 0 < c₂ := lt_min hc' one_pos
  let Y := 2 * ((C*B₀+18*(B₀ : ℝ)^2)*B₀+2) * (q : ℝ)^(J - 1)
  have hY : 0 < Y := by
    have : (0 : ℝ) < q := by exact_mod_cast hq₁
    positivity
  have hdp : Tendsto (fun i => Y * ((v i).reject (s.family i) (L i))^c₂) atTop (𝓝 0) := by
    have := (hd.rpow_const (Or.inr hc₂.le : (0 : ℝ) ≠ 0 ∨ 0 ≤ c₂)).const_mul Y
    rwa [Real.zero_rpow hc₂.ne', mul_zero] at this
  let W := W₁ + W₂
  obtain ⟨Z, hZ, hξZ⟩ := small_scale (W := W) (by linarith : 0 ≤ A) hF.le hT.le hε
  have hSH := width_slope hc₁ hδ hset
  filter_upwards [rooms_J hs hc₁ hP hA hL₁ J q k₀ hJ hq hcurv 2.01,
    curvature_budget_small hA q hq₁ hcurv 2.01 1 one_pos,
    hd.eventually (gt_mem_nhds hη₁), hdp.eventually (gt_mem_nhds one_pos),
    slots_eventually hs hc₁ hP hA hS hSH (1/24) (by norm_num), hres, h2, hV.2.2.2.2, hproj,
    sampling_fractions hs hc₁ hP hA (Eventually.of_forall hS) hSH,
    hcurv.eventually (gt_mem_nhds (show 0 < 1 / Z by positivity)),
    free_slots hs hP hA (curvature_rates hset hcase), (central_scale hs hP hA).2,
    clip_tree_bound hc₁ hset hJ hq hLt hMH hd, hμ, hwide 1, hs.2.1.eventually_ge_atTop 2000]
    with i hroom hcur hdη hdp hslot hres h2 hv hp hsf hξ hfree hscale htree hμi hw hr2000
  let a := s.params i
  let b := v i
  let δ := b.reject (s.family i) (L i)
  let td := treeDelta b (s.family i) J q (L i)
  let D := budgetD s K μ J q L i
  have hDe : D = 1 + |μ i| + td := rfl
  have htd : 0 ≤ td := treeDelta_nonneg _ _ _ _ _
  have hD : 1 ≤ D := by rw [hDe]; linarith [abs_nonneg (μ i)]
  have hδ₀' : 0 ≤ δ := reject_nonneg _ _
  obtain ⟨-, -, hρ₁, hρ₂, -⟩ := hslot
  obtain ⟨hcen, hres₀, hres⟩ := hres
  obtain ⟨hr, k₂, g₂, m₀, n₀, km, gN, f₁, f₂, f₃, f₄⟩ := hsf
  have hm : b.m ≤ a.n := hroom.m_le
  have k₂ : 2 ≤ b.K := k₂
  have g₂ : 2 ≤ b.g := g₂
  have m₀ : 0 < b.m := m₀
  have n₀ : 0 < b.N := n₀
  have km : b.K ≤ b.m := km
  have gN : b.g ≤ b.N := gN
  have hr' : (0 : ℝ) < a.r := hr
  have hM₁ : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
  have hK₁ : (1 : ℝ) ≤ K i := by exact_mod_cast (show 1 ≤ K i from (by omega : 1 ≤ 2).trans k₂)
  have hK₀ : (0 : ℝ) < K i := by linarith
  have hP₀ : 0 < b.P := hscale.2.2.1
  have hP₂ : b.P^2 = K i := Real.sq_sqrt hK₀.le
  -- the small parameter
  let ξ := (M i : ℝ)^2 / K i
  have hξ₀ : 0 ≤ ξ := by positivity
  obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆⟩ := hξZ ξ hξ₀ hξ
  have eξ : ξ * K i = (M i : ℝ)^2 := by dsimp only [ξ]; field_simp
  have hMK : (M i : ℝ) ≤ K i := by nlinarith
  let x := (M i : ℝ) / b.P
  have hx : 0 ≤ x := by positivity
  have hx₂ : x^2 = ξ := by dsimp only [x, ξ]; rw [div_pow, hP₂]
  have hW₀ : 0 ≤ W := add_nonneg hW₁ hW₂
  have hWx : W * x ≤ 1/32000 := by
    have h₁ : (32000 * W * x)^2 ≤ 1^2 := by
      rw [mul_pow, hx₂]; simpa using z₅
    have h₂ := abs_le_of_sq_le_sq h₁ zero_le_one
    linarith [(abs_le.mp h₂).2]
  -- the coefficients
  have h2' : expectation (univ : Finset (ChainOrders b)) (fun o =>
      (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) ≤ F * (M i : ℝ)^2 := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hF.le)
    have : (L i : ℝ) ≤ M i := by exact_mod_cast hLM i
    exact pow_le_pow_left₀ (by linarith [hS i]) (by linarith) 2
  have hp' : (familyTests b (s.family i) (M i) (L i)).Projected (μ i) (c i) := hp
  have hsq : ∑ x, (c i x)^2 ≤ 4 * a.r * (F * (M i : ℝ)^2) :=
    (projected_square hv hp' hm hr k₂ g₂ km gN f₃ f₄).trans
      (mul_le_mul_of_nonneg_left h2' (by positivity))
  obtain ⟨hKm, hcm⟩ := part_size (by exact_mod_cast hr') k₂ km f₃
  obtain ⟨hgN, hcN⟩ := part_size (by exact_mod_cast hr') g₂ gN f₄
  have hKp : 0 < b.K := by omega
  have hgp : 0 < b.g := by omega
  have hcoef := (projected_coefficients hv hp' hKp hKm hgp hgN).2
  have habs x : |c i x| ≤ 3 * (M i : ℝ) := by
    have h : |c i x| ≤ 2 * (M i : ℝ) + 1 := projected_abs hv hp' hKp hKm hgp hgN x
    linarith
  -- the variances
  have hpre : ∀ hm : b.m ≤ a.n, _ := fun hm =>
    prefix_pair (T := (M i : ℝ)) hv hp' hm hr k₂ g₂ km gN f₁ f₂ f₃ f₄ h2'
  -- the gain
  have hgain : (cutoffSequence s K M L μ c).gain i ≤ 484 * D := by
    have h : expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)) +
        (cutoffSequence s K M L μ c).gain i / 3 ≤ (J + 163) / q + 161 * td := htree
    rw [← hμi] at h
    have hJq : ((J : ℝ) + 163) / q ≤ 1 := by
      have h₁ : (1000 : ℝ) * J < q := by exact_mod_cast hq
      have h₂ : (8 : ℝ) ≤ J := by exact_mod_cast hJ
      rw [div_le_one (by linarith)]; linarith
    rw [hDe]
    linarith [neg_abs_le (μ i), abs_nonneg (μ i)]
  have hres' : (𝔼 o : ChainOrders b, (cutoffResidual b (s.family i) (M i) (L i) (μ i) (c i) o)^2) ≤
      C₃ * 485 * (M i : ℝ) * D := by
    refine hres.trans ?_
    calc _ ≤ C₃ * (M i : ℝ) * (485 * D) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          change _ + ξ ≤ _
          linarith
      _ = _ := by ring
  -- the tilted mean bound
  let z := J * a.r / q + 1
  let f (N₁ N₂ : ℕ) : ℝ := ((a.t : ℝ) - N₁) / (a.r * b.K) +
    (((a.t + a.u.toNat : ℕ) : ℝ) - N₂) / (a.r * b.g)
  let RHS (N₁ N₂ : ℕ) (τ : ℝ) : ℝ := ((J : ℕ) : ℝ) / q + (curvatureBudget (M i) (L i) (K i) q 2.01 +
      2 * (M i : ℝ) * failureJ C c' 1 B₀ J q (Real.sqrt (T * τ^2 + T * τ^2)) δ) +
    rowsError b a.t (a.t + a.u.toNat) N₁ N₂ (T * τ^2) (C₃ * 485 * (M i : ℝ) * D)
      (12 * F * (M i : ℝ)^2)
  have hTM : TiltedMean b z (μ i) (c i) RHS := by
    intro w N₁ N₂ τ hN₁ hN₂ hw₁ hw₂ hroot
    have mpos : (0 : ℝ) < b.m := by exact_mod_cast m₀
    have npos : (0 : ℝ) < b.N := by exact_mod_cast n₀
    have r₁ : 24 * (((N₁ : ℝ) + a.r) / b.m) ≤ 1 := by
      have hN : N₁ ≤ a.t := hN₁.trans (Nat.sub_le _ _)
      have h₁ : ((N₁ : ℝ) + a.r) / b.m ≤ ((a.t : ℝ) + a.r) / b.m := by gcongr
      linarith
    have r₂ : 24 * (((N₂ : ℝ) + a.r) / b.N) ≤ 1 := by
      have hN : N₂ ≤ a.t + a.u.toNat := hN₂.trans (Nat.sub_le _ _)
      have h₁ : ((N₂ : ℝ) + a.r) / b.N ≤ (((a.t + a.u.toNat : ℕ) : ℝ) + a.r) / b.N := by gcongr
      linarith
    exact hcore hroom (hs.1 i).2.2.2.2.2.1 (hs.1 i).2.2.2.2.1 (by norm_num) (by norm_num) hB₀
      hcen one_pos hN₁ hN₂ hw₁ hw₂ r₁ r₂ hres₀ hres' hpre hroot (hsmall _ hδ₀' hdη.le)
  have hzt : a.r / 1000 ≤ a.t - z := root_room hr2000 (hs.1 i).2.1 hJ hq
  have hX (P : Row a.n) (N₁ N₂ : ℕ) (τ : ℝ) (h₁ : N₁ ≤ a.t) (h₂ : N₂ ≤ a.t + a.u.toNat)
      (hG : T * τ^2 ≤ 1/2) (hτ : τ^2 = 36 * A^2 * (3 * (M i : ℝ)) *
        partCubic P (signedCoeff b.m (c i)) a.r (K i) / K i) :
      RHS N₁ N₂ τ ≤ 2 + 161 * td + W * x * (partCubic P (signedCoeff b.m (c i)) a.r (K i) + D) := by
    set Qh := partCubic P (signedCoeff b.m (c i)) a.r (K i)
    have hQh : 0 ≤ Qh := div_nonneg (sum_nonneg fun x _ => pow_nonneg (le_max_left _ _) 3)
      (by positivity)
    have hGe : T * τ^2 ≤ T * (36 * A^2 * (3 * (M i : ℝ)) * Qh / K i) := by rw [hτ]
    have k₁ := hfail (L i) δ (K i) Qh D x (T * τ^2) hδ₀' hM₁ hK₀ hQh (by linarith) hx hx₂ hGe
      (show td ≤ D by rw [hDe]; linarith [abs_nonneg (μ i)]) hdp.le hc₂
    have hf₀ : 0 ≤ f N₁ N₂ := by
      have a₁ : (N₁ : ℝ) ≤ a.t := by exact_mod_cast h₁
      have a₂ : (N₂ : ℝ) ≤ ((a.t + a.u.toNat : ℕ) : ℝ) := by exact_mod_cast h₂
      exact add_nonneg (div_nonneg (by linarith) (by positivity))
        (div_nonneg (by linarith) (by positivity))
    have hf₁ : f N₁ N₂ * b.P ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hP₀.le) hfree
      · exact div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
      · exact div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    have hf₂ : (f N₁ N₂)^2 * K i ≤ 1 := by
      rw [← hP₂, ← mul_pow]
      exact pow_le_one₀ (mul_nonneg hf₀ hP₀.le) hf₁
    have k₂ := hrows (M i) (K i) Qh D x (T * τ^2) (f N₁ N₂) hM₁ hK₀ hMK hQh hD hx hx₂
      (by positivity) (by linarith) hGe hf₀ hf₂
    have k₃ : ((J : ℕ) : ℝ) / q ≤ 1 := by
      have h₁ : (1000 : ℝ) * J < q := by exact_mod_cast hq
      have h₂ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      rw [div_le_one (by linarith)]; linarith
    have e : W * x * (Qh + D) = W₁ * x * (Qh + D) + W₂ * x * (Qh + D) := by
      dsimp only [W]; ring
    rw [e]
    have k₁' : 2 * (M i : ℝ) * failureJ C c' 1 B₀ J q (Real.sqrt (T * τ^2 + T * τ^2)) δ ≤
      161 * td + W₁ * x * (Qh + D) := k₁
    have k₂' : rowsError b a.t (a.t + a.u.toNat) N₁ N₂ (T * τ^2) (C₃ * 485 * (M i : ℝ) * D)
      (12 * F * (M i : ℝ)^2) ≤ W₂ * x * (Qh + D) := k₂
    have hcur' : curvatureBudget (M i) (L i) (K i) q 2.01 ≤ 1 := hcur
    dsimp only [RHS]
    linarith
  -- both parts
  have hpart (side : Bool) (k : ℕ) (hk : 1 ≤ k) (P : Row a.n)
      (hPs : P = if side then initialSegment a.n b.m else (initialSegment a.n b.m)ᶜ)
      (hm₁ : (a.r : ℝ) * k ≤ 3 * P.card) (hm₂ : (P.card : ℝ) ≤ 4 * a.r * k) :
      partCubic P (signedCoeff b.m (c i)) a.r (K i) ≤ ε / 4 * D := by
    have hQh : 0 ≤ partCubic P (signedCoeff b.m (c i)) a.r (K i) :=
      div_nonneg (sum_nonneg fun x _ => pow_nonneg (le_max_left _ _) 3) (by positivity)
    have key := part_cubic_bound hTM side (U := 3 * (M i : ℝ)) (κ := K i)
      (V := 4 * a.r * (F * (M i : ℝ)^2)) hA₁ hK₁ (by linarith) hr2000 hzt hcen habs hsq
      (by
        rw [← eξ]
        calc _ = 4 * A * F * ξ * (a.r * K i) := by ring
          _ ≤ 1 * (a.r * K i) := mul_le_mul_of_nonneg_right z₂ (by positivity)
          _ = _ := one_mul _)
      (by
        calc _ = 54 * A * (M i : ℝ)^2 := by ring
          _ = 54 * A * ξ * K i := by rw [← eξ]; ring
          _ ≤ 1 * K i := mul_le_mul_of_nonneg_right z₁ hK₀.le
          _ = _ := one_mul _) hk P hPs hm₁ hm₂
      (by
        have e : tiltConstant 1 * (36 * A^2 * (3 * (M i : ℝ)) *
            (3 * (M i : ℝ) * (4 * a.r * (F * (M i : ℝ)^2)) / (a.r * K i)) / K i) =
            1/2 * (2592 * T * A^2 * F * ξ) * ξ := by
          dsimp only [ξ, T]; field_simp; ring
        rw [e]
        have := mul_le_mul z₃ z₆ hξ₀ zero_le_one
        linarith)
      (hX P)
    exact (absorb_cubic hA₁ hQh htd hDe hWx key rfl).trans
      (mul_le_mul_of_nonneg_right hAε (by linarith))
  have mpos : (0 : ℝ) < b.m := by exact_mod_cast m₀
  have npos : (0 : ℝ) < b.N := by exact_mod_cast n₀
  have hcI : ((initialSegment a.n b.m).card : ℝ) = b.m := by
    have : (initialSegment a.n b.m).card = b.m := by
      rw [← map_insideLabel_univ hm]; simp
    exact_mod_cast this
  have hcO : ((initialSegment a.n b.m)ᶜ.card : ℝ) = b.N := by
    have : (initialSegment a.n b.m)ᶜ.card = b.N := by
      rw [← map_outsideLabel_univ hm]; simp
    exact_mod_cast this
  have q₁ := hpart true b.K (by omega) (initialSegment a.n b.m) (by simp)
    (by rw [hcI]; rw [div_le_div_iff₀ mpos hr'] at f₁; linarith)
    (by rw [hcI]; exact hcm)
  have q₂ := hpart false b.g (by omega) (initialSegment a.n b.m)ᶜ (by simp)
    (by rw [hcO]; rw [div_le_div_iff₀ npos hr'] at f₂; linarith)
    (by rw [hcO]; exact hcN)
  have htot := cubic_split (b := b) (κ := K i) (by exact_mod_cast hr') hK₀ hcoef hsq
  have hlast : 4 * (a.r : ℝ) * (F * (M i : ℝ)^2) / (a.r * K i) ≤ ε / 4 := by
    have e : 4 * (a.r : ℝ) * (F * (M i : ℝ)^2) / (a.r * K i) = ε / 4 * (16 * F / ε * ξ) := by
      dsimp only [ξ]; field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left z₄ (show 0 ≤ ε / 4 by positivity)
    linarith
  have hDε : ε / 4 ≤ ε / 4 * D := le_mul_of_one_le_right (by positivity) hD
  have hlhs : curvatureCubicBudget (cutoffSequence s K M L μ c) i =
      (∑ x, |c i x|^3) / (a.r * K i) := rfl
  change |curvatureCubicBudget (cutoffSequence s K M L μ c) i| ≤ ε * |D|
  rw [hlhs, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith : 0 ≤ D)]
  have hD' : 0 ≤ ε * D := by positivity
  linarith

end WindowShort
