module

public import Joined.Cases.Common
public import Joined.Cases.GainTransfer
public import Joined.Tree.PureTreeMean
public import Joined.Tree.TreeMeanCoefficients
public import Joined.Tree.TreeRankWindow

@[expose] public section

open Filter Finset Window WindowRanks WindowTree WindowCases
open scoped BigOperators Topology

namespace WindowShort

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

/-- The rejection term `q^{1-J} M d_L` of 25.2. -/
noncomputable def treeDelta {a : Parameters} (b : Split a) (D : Family a.n) (J q L : ℕ) : ℝ :=
  (4 * q * L : ℕ) * b.reject D L / (q : ℝ)^(J - 1)

theorem treeDelta_nonneg {a : Parameters} (b : Split a) (D : Family a.n) (J q L : ℕ) :
    0 ≤ treeDelta b D J q L := by
  unfold treeDelta Split.reject; positivity

set_option maxHeartbeats 1000000 in
/-- **25.2 on a clip**, with explicit constants. -/
theorem clip_tree_bound (hc₁ : 0 < c₁) (hset : TailSetting s K c₁ δ₀) {J q : ℕ} (hJ : 8 ≤ J)
    (hq : 1000 * J < q) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hMH : Tendsto (fun i => ((4 * q * L i : ℕ) : ℝ) * (Split.pure (s.params i) (K i)).H)
      atTop (𝓝 0))
    (hd : Tendsto (fun i => (Split.pure (s.params i) (K i)).reject (s.family i) (L i))
      atTop (𝓝 0)) :
    ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
          (familyCutoff b (s.family i) (4 * q * L i) (L i) o : ℝ)) +
        mergerGain (familyTests b (s.family i) (4 * q * L i) (L i)) / 3 ≤
          (J + 163) / q + 161 * treeDelta b (s.family i) J q (L i) := by
  let v i := Split.pure (s.params i) (K i)
  let M i := 4 * q * L i
  have hq₀ : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq₀
  let Q : ℝ := (q : ℝ)^(J - 1)
  have hQ : 0 < Q := by positivity
  let h : ℝ := 513/256
  obtain ⟨C₀, c₀, κ, δtree, ε, k₀, T, hC₀, hc₀, _, hδtree, hε, htree⟩ :=
    pure_tree_mean_density J q hJ hq h (by norm_num [h]) (by norm_num [h])
  obtain ⟨C₂, E, hC₂, hE, hcoeff⟩ := tree_mean_coefficients q J T h (by norm_num [h]) C₀ c₀ hC₀.le
  let e := min c₀ 1
  have he : 0 < e := lt_min hc₀ one_pos
  have hML (i : ℕ) : L i ≤ M i := Nat.le_mul_of_pos_left _ (by omega)
  have hLr : Tendsto (fun i => (L i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hMr : Tendsto (fun i => (M i : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => by exact_mod_cast hML i) hLr
  let d i := (v i).reject (s.family i) (L i) + 1 / M i
  have hd' : Tendsto d atTop (𝓝 0) := by
    simpa [d, one_div] using hd.add (tendsto_inv_atTop_zero.comp hMr)
  have hdp : Tendsto (fun i => (d i)^e) atTop (𝓝 0) := by
    have := hd'.rpow_const (Or.inr he.le : (0 : ℝ) ≠ 0 ∨ 0 ≤ e)
    rwa [Real.zero_rpow he.ne'] at this
  have hsc := (central_scale hset.1 hset.2.2.1 hset.2.2.2.2.1).2
  have hMK : Tendsto (fun i => (M i : ℝ)^2 / K i) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun i => ((M i : ℝ) * (v i).H)^2) atTop (𝓝 0) := by
      have := hMH.pow 2
      rwa [zero_pow two_ne_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h₀
    filter_upwards [hsc, hset.2.2.2.2.1.1.eventually_ge_atTop 1] with i hsc hK
    have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
    have hP₀ : 0 < (v i).P := hsc.2.2.1
    have hP₂ : (v i).P^2 = K i := Real.sq_sqrt hK₀.le
    have h₁ : 1 / (v i).P ≤ (v i).H := le_add_of_nonneg_left hsc.2.1
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow, div_eq_mul_one_div, ← hP₂]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h₂) (sq_nonneg _)
    rw [div_pow, one_pow]
  have hη₁ : 0 < 1 / (Q * (E + 1)) := by positivity
  have hη₂ : 0 < 1 / (q * (C₂ + 1)) := by positivity
  filter_upwards [hsc, hL.eventually_ge_atTop 2, hd'.eventually (gt_mem_nhds hδtree),
    hdp.eventually (gt_mem_nhds hη₁), hMK.eventually (gt_mem_nhds hη₂),
    hMH.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)),
    eventual_pure_tree_rank_window c₁ δ₀ ε hc₁ hε s K hset q k₀ hq₀, hset.2.2.1,
    hset.1.2.1.eventually_ge_atTop 5]
    with i hsc hL₂ hdt hdp hcurv hslope hwin ⟨hK, hm⟩ hr5
  intro b
  have hH : 0 < b.H := hsc.1
  have hM₁ : (1 : ℝ) ≤ M i := by exact_mod_cast (show 1 ≤ M i from (by omega : 1 ≤ L i).trans (hML i))
  have hk : ((8*q*L i : ℕ) : ℝ) ≤ 1 / b.H := by
    rw [le_div_iff₀ hH]
    have e₁ : ((8*q*L i : ℕ) : ℝ) * b.H = 2 * (((4*q*L i : ℕ) : ℝ) * b.H) := by push_cast; ring
    rw [e₁]
    change ((4*q*L i : ℕ) : ℝ) * b.H < 1/2 at hslope
    linarith
  have hwin := hwin (8*q*L i) hk (by nlinarith)
  rw [Nat.mul_div_cancel_left (L i) (by omega : 0 < 8*q)] at hwin
  obtain ⟨hqr, hL₀, hMK, hMg, hO, hlarge, hk₀, hg₀, hRatio, -⟩ := hwin
  change 8*M i ≤ K i at hMK
  change 8*M i ≤ b.g at hMg
  have hrj : 0 ≤ b.reject (s.family i) (L i) := by unfold Split.reject; positivity
  have hd₀ : 0 < d i := by
    change 0 < b.reject (s.family i) (L i) + 1 / M i
    positivity
  have hdr : b.reject (s.family i) (L i) ≤ d i := le_add_of_nonneg_right (by positivity)
  have hbase := hset.1.1 i
  have ht := htree (s.params i) (K i) (L i) (s.family i) hbase.2.2.2.2.2.1 hbase.2.2.2.2.1 hm.le hK
    hbase.2.1 hbase.2.2.1 hqr hL₀ hMK hMg hO hlarge hk₀ hg₀ hRatio (d i) hd₀ hdt.le hdr
  dsimp only at ht
  have hc := hcoeff (M i : ℝ) (L i) (K i) (d i) (Nat.cast_nonneg _) (by exact_mod_cast hML i)
    (by exact_mod_cast (show 0 < K i by omega)) hd₀.le
  have hLM := hML i
  have hIm : 5 * K i ≤ b.m := by
    change 5 * K i ≤ (s.params i).t + (s.params i).r * K i
    nlinarith
  have hOm : 4 * b.g ≤ b.N := by
    change 4*((s.params i).r*b.g) ≤ 5*b.N at hO
    nlinarith
  rw [← expectation_familyCutoff b hm.le hK hbase.2.2.2.2.2.1 J q (M := M i) (L := L i)
      (by change M i ≤ K i; omega) (by omega) (by change K i + L i ≤ b.m; omega) (by omega)
      (fun z => (z : ℝ)),
    ← mergerGain_eq_pairGain b hm.le hK hbase.2.2.2.2.2.1 J q (M := M i) (L := L i)
      (by change M i ≤ K i; omega) (by omega)] at ht
  refine ht.trans ?_
  have ht₂ := add_le_add_right hc ((J : ℝ) / (q : ℝ) + 1 / ((s.params i).r : ℝ))
  refine (le_trans (le_of_eq ?_) ht₂).trans ?_
  · rfl
  have hQ₁ : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast hq₀)
  let δ := treeDelta b (s.family i) J q (L i)
  have hMd : (M i : ℝ) * (d i / Q) = δ + 1 / Q := by
    change (M i : ℝ) * ((b.reject (s.family i) (L i) + 1 / M i) / Q) =
      (M i : ℝ) * b.reject (s.family i) (L i) / Q + 1 / Q
    field_simp
  have hδ : 0 ≤ δ := treeDelta_nonneg _ _ _ _ _
  have hQi : 1 / Q ≤ 1 / q := by
    refine one_div_le_one_div_of_le hq' ?_
    calc (q : ℝ) = (q : ℝ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hq₀) (by omega)
  have t₁ : C₂ * ((M i : ℝ)^2 / K i) ≤ 1 / q := by
    calc _ ≤ (C₂ + 1) * (1 / (q * (C₂ + 1))) := by gcongr; linarith
      _ = _ := by field_simp
  have t₂ : 160 * (M i : ℝ) * (d i / Q) ≤ 160 * (δ + 1 / q) := by
    rw [mul_assoc, hMd]; linarith
  have t₃ : E * M i * (d i)^(1 + e) ≤ δ + 1 / q := by
    rw [Real.rpow_add hd₀, Real.rpow_one]
    have e₁ : E * M i * (d i * (d i)^e) = E * (Q * (M i * (d i / Q))) * (d i)^e := by
      field_simp
    rw [e₁, hMd]
    calc
      _ ≤ (E + 1) * (Q * (δ + 1 / q)) * (1 / (Q * (E + 1))) := by
        gcongr
        linarith
      _ = _ := by field_simp
  have t₄ : (J : ℝ) / q + 1 / ((s.params i).r : ℝ) ≤ J / q + 1 / q := by
    have hqr' : (q : ℝ) ≤ (s.params i).r := by
      exact_mod_cast (Nat.le_mul_self q).trans hqr
    linarith [one_div_le_one_div_of_le hq' hqr']
  refine (add_le_add t₄ (add_le_add (add_le_add t₁ t₂) t₃)).trans (le_of_eq ?_)
  change _ = ((J : ℝ) + 163) / q + 161 * δ
  ring

end WindowShort
