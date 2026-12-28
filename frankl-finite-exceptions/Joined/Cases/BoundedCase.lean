module

public import Joined.Cases.Bounded
public import Joined.Tree.ActualPrivateTailLaw
public import Joined.Tree.RankTailInput

@[expose] public section

/-! Case (b) of Summary 27.2: the fields of the slowly growing clip. -/

open Filter Finset Window WindowRanks WindowShort WindowTree
open scoped BigOperators Topology

namespace WindowCases

variable {c₁ δ₀ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Case (b)**, together with any properties `R n` that hold eventually for fixed large even `q`
and `L ≥ L₀(q)`: the slowly growing `n`, `q`, `L` are chosen after `R`. -/
theorem bounded_case_with (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    {s : Sequence} {K : ℕ → ℕ} (hset : TailSetting s K c₁ δ₀) (hcase : BoundedCase δ₀ s K)
    (R : ℕ → ℕ → ℕ → ℕ → Prop) (hR : ∀ n, ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → Even q → ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∀ᶠ i in atTop, R n i q L) :
    ∃ (M L q : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      ClipCore s K (ShortWidth s δ₀ K) M L μ c ∧ ClipShape s K (ShortWidth s δ₀ K) M L q ∧
      ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ i in atTop, R (n i) i (q i) (L i) := by
  obtain ⟨B₀, hB₀⟩ := hcase
  let B := max 1 B₀
  have hB : 1 ≤ B := le_max_left _ _
  have hw : ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ B := hB₀.mono fun i h => h.trans (le_max_right _ _)
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  let S := ShortWidth s δ₀ K
  let v i := Split.pure (s.params i) (K i)
  have hS (i : ℕ) : 1 ≤ S i := shortWidth_pos s hδ.1.le K i
  have hrank := bounded_repartition_rank_powers c₁ δ₀ hc₁ hδ.1.le h22
    (bounded_first_clip_of c₁ hc₁ δ₀ hδ h22) (bounded_width_rank_limit_of c₁ hc₁ δ₀ hδ h22)
    s K hset B hB hw
  choose C hC hC' using fun p : ℕ => hrank (p : ℝ)
  have hpow : RankPowers s K C := by
    intro p k hk
    filter_upwards [hC' p k] with i hi
    rw [Real.rpow_natCast] at hi
    exact hi.trans (div_le_div_of_nonneg_left (hC p).le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _))
  choose Q Λ hQn hQe hQL hlev using fun n : ℕ =>
    level_exists hc₁ hδ h22 hset hB hw hC hpow n (1/((n : ℝ)+1)) (by positivity) (R n) (hR n)
  obtain ⟨n, hn, hlR⟩ := slow_choice _ hlev
  have hl := hlR.mono fun i h => h.1
  let q i := Q (n i)
  let L i := Λ (n i)
  let M i := 4*q i*L i
  let η i := 1/((n i : ℝ)+1)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  have hηs (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, η i ≤ ε :=
    (hη.eventually (gt_mem_nhds hε)).mono fun i h => le_of_lt h
  have hq₁ (i : ℕ) : 1 ≤ q i := by have := hQn (n i); dsimp only [q]; omega
  have hL₁ (i : ℕ) : 1 ≤ L i := (hq₁ i).trans (hQL _)
  have hM (i : ℕ) : 1 ≤ M i := by
    have := hq₁ i; have := hL₁ i
    exact Nat.one_le_iff_ne_zero.mpr (by dsimp only [M]; positivity)
  have hLM (i : ℕ) : L i ≤ M i := Nat.le_mul_of_pos_left _ (by have := hq₁ i; omega)
  have hMH : Tendsto (fun i => (M i : ℝ) * (v i).H) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ (hl.mono fun i h => h.slope) hη
    filter_upwards [slope_pos hc₁ hset] with i h
    exact mul_nonneg (Nat.cast_nonneg _) h.le
  have hMP : LittleO (fun i => (M i : ℝ)) fun i => (v i).P :=
    scale_of_slope hs hP hA (fun i => by exact_mod_cast hM i) hMH
  obtain ⟨μ, d, hproj, hμ⟩ := exists_projection (L := L) hs hc₁ hP hA hM
    (Eventually.of_forall hLM) hMP hMH
  have hG₀ (i : ℕ) : 0 ≤ (cutoffSequence s K M L μ d).gain i := gain_nonneg _ _ _ _
  have hMG : ∀ᶠ i in atTop, (M i : ℝ) * (cutoffSequence s K M L μ d).gain i ≤ η i :=
    hl.mono fun i h => h.gain
  have hmean : ∀ᶠ i in atTop, |μ i| ≤ η i := by
    filter_upwards [hl, hμ] with i h hm
    rw [hm]; exact h.mean
  have hα := pure_width_rates_pos hs hP
  obtain ⟨P, hP₀, hpos⟩ := growing_rank_positive_input_of_tail c₁ δ₀ hδ.1.le h22 13 (by decide)
  let F := max (C 13) (P*B^13)
  have hF : 0 < F := (hC 13).trans_le (le_max_left _ _)
  refine ⟨M, L, q, μ, d, ⟨hM, Eventually.of_forall hLM, ?_, hMP, hMH, hproj, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, n, hn, hlR.mono fun i h => h.2⟩
  · -- wide
    intro b
    filter_upwards [hw, hn.eventually_ge_atTop ⌈|b| * B⌉₊] with i hwi hni
    have h₁ : |b| * B ≤ n i := (Nat.le_ceil _).trans (by exact_mod_cast hni)
    have h₂ : (n i : ℝ) + 1 ≤ L i := by exact_mod_cast (hQn (n i)).trans (hQL _)
    have h₃ : b * S i ≤ |b| * B := by
      have hS₀ : 0 ≤ S i := by linarith [hS i]
      calc b * S i ≤ |b| * S i := mul_le_mul_of_nonneg_right (le_abs_self _) hS₀
        _ ≤ _ := mul_le_mul_of_nonneg_left hwi (abs_nonneg _)
    linarith
  · -- twelfth
    refine ⟨2*((12 : ℕ) : ℝ)*(2+F*2^13), by positivity, ?_⟩
    filter_upwards [hl, hP, hpos s K hset, hw, hn.eventually_ge_atTop 13] with i h ⟨hK, hm⟩ hp hwi hni
    have hbase := hs.1 i
    obtain ⟨_, r₁, r₂, r₃, r₄⟩ := h.room
    have hlm := hLM i
    change 8 * M i ≤ (v i).K at r₁
    change 8 * M i ≤ (v i).g at r₂
    change 5 * (v i).K ≤ (v i).m at r₃
    change 4 * (v i).g ≤ (v i).N at r₄
    have hm' : (v i).m ≤ (s.params i).n := hm.le
    have hD := hbase.2.2.2.2.2.1
    have hmom := bounded_actual_cutoff_moment (v i) hm' hK (s.family i) hD hbase.2.2.2.2.1
      (M i) (L i) 8 (q i) 12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      F hF.le (fun j hj hjL => by
        have hj' : (j : ℝ) ≤ 1/(v i).H := (by exact_mod_cast hjL : (j : ℝ) ≤ L i).trans h.short
        refine (hp.2.2 j hj hj').trans ?_
        rw [div_pow, ← mul_div_assoc]
        have hS₀ : 0 ≤ ShortWidth s δ₀ K i := by linarith [hp.1]
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hS₀ hwi 13) hP₀.le).trans (le_max_right _ _)) (by positivity))
      (fun j hj hjM => (h.powers 13 hni j (mem_Icc.mpr ⟨hj, hjM⟩)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
    have e := expectation_familyCutoff (v i) hm' hK hD (M := M i) (L := L i) 8 (q i)
      (by omega) (by omega) (by omega) (by omega) (fun t => |(t : ℝ)|^12)
    dsimp only at hmom ⊢
    refine (e.le.trans hmom).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hS i))
  · -- curvature
    exact squeeze_zero' (Eventually.of_forall fun i => by positivity)
      (hl.mono fun i h => h.second) hη
  · -- error
    intro ε hε
    filter_upwards [hl, hMG, hηs (ε/2) (by positivity)] with i h h₁ h₂
    have h₃ := h.third
    change (M i : ℝ)^3 / K i ≤ η i at h₃
    have h₄ : ε ≤ ε * (S i)^2 := le_mul_of_one_le_right hε.le (one_le_pow₀ (hS i))
    have e : (M i : ℝ) * ((cutoffSequence s K M L μ d).gain i + (M i : ℝ)^2 / K i) =
      M i * (cutoffSequence s K M L μ d).gain i + (M i : ℝ)^3 / K i := by ring
    rw [e]; linarith
  · -- gain_small
    intro ε hε
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hMG, hηs ε hε] with i h₁ h₂ _
    have : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
    nlinarith [hG₀ i]
  · -- mean
    intro ε hε
    filter_upwards [hmean, hηs ε hε] with i h₁ h₂
    have : ε ≤ ε * S i := le_mul_of_one_le_right hε.le (hS i)
    linarith
  · -- mean_lower
    intro ε hε
    filter_upwards [hmean, hηs ε hε, hα] with i h₁ h₂ h₃
    intro b
    have h₄ : 0 ≤ b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) :=
      mul_nonneg h₃.1.le (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    have h₅ : ε ≤ ε * budgetTwo b (S i) := by
      refine le_mul_of_one_le_right hε.le ?_
      have : 0 ≤ b.α * (S i)^2 := mul_nonneg h₃.1.le (sq_nonneg _)
      unfold budgetTwo; linarith
    have := (abs_le.mp h₁).1
    linarith
  · exact tendsto_atTop_mono (fun i => (Nat.le_succ _).trans (hQn (n i))) hn
  · exact Eventually.of_forall fun i => ⟨hQe _, rfl⟩
  · refine ⟨C 1, hC 1, ?_⟩
    filter_upwards [hl, hn.eventually_ge_atTop 1, hα] with i h hni h₃
    have h₁ := h.powers 1 hni (L i) (mem_Icc.mpr ⟨hL₁ i, hLM i⟩)
    have hL₀ : (0 : ℝ) < L i := by exact_mod_cast hL₁ i
    rw [pow_one, le_div_iff₀ hL₀] at h₁
    have h₅ : C 1 ≤ C 1 * budgetTwo (v i) (S i) := by
      refine le_mul_of_one_le_right (hC 1).le ?_
      have : 0 ≤ (v i).α * (S i)^2 := mul_nonneg h₃.1.le (sq_nonneg _)
      unfold budgetTwo; linarith
    change (L i : ℝ) * (v i).reject (s.family i) (L i) ≤ C 1 * budgetTwo (v i) (S i)
    linarith

theorem bounded_case (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀) :
    CoreEstimates c₁ δ₀ (BoundedCase δ₀) := by
  intro s K hset hcase
  obtain ⟨M, L, q, μ, c, h₁, h₂, _⟩ := bounded_case_with hc₁ hδ h22 hset hcase
    (fun _ _ _ _ => True) fun _ => ⟨0, fun _ _ _ => ⟨0, fun _ _ => Eventually.of_forall fun _ => trivial⟩⟩
  exact ⟨M, L, q, μ, c, h₁, h₂⟩

end WindowCases
