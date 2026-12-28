module

public import Joined.Cases.Common
public import Joined.Cases.FirstClip
public import Joined.Cases.GainBound
public import Joined.Cases.TreeMean
public import Joined.Tree.BoundedActualCutoffMoment
public import Joined.Tree.BoundedRepartitionRankPowers
public import Joined.Tree.ClipDiagonal

@[expose] public section

/-! Case (b) of Summary 27.2: `s` bounded (26.3). For each `n` one clip is fixed, and the
number `n` grows slowly with the sequence. -/

open Filter Finset Window WindowRanks WindowShort WindowTree
open scoped BigOperators Topology

namespace WindowCases

/-- A diagonal choice for countably many eventual properties. -/
theorem slow_choice (R : ℕ → ℕ → Prop) (h : ∀ n, ∀ᶠ i in atTop, R i n) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ i in atTop, R i (n i) := by
  obtain ⟨q, hq, _, hr⟩ := slow_even_group_choice (fun i m => R i (m/2)) id 0 tendsto_id
    (fun b => by simpa using h b)
  refine ⟨fun i => q i / 2, ?_, hr.mono fun i hi => hi.1⟩
  exact tendsto_atTop.mpr fun m => (hq.eventually_ge_atTop (2*m)).mono fun i hi => by omega

/-- On a nonempty rank the rejection is the complement of the passing probability. -/
theorem one_sub_p {a : Parameters} (b : Split a) (D : Family a.n) (l : ℕ)
    (h : (b.rank (-(l : ℤ))).Nonempty) : 1 - b.p D (-(l : ℤ)) = b.reject D l := by
  have hc : (0 : ℝ) < (b.rank (-(l : ℤ))).card := by exact_mod_cast h.card_pos
  have hs := card_sdiff_add_card_inter (b.rank (-(l : ℤ))) D
  have hs' : ((b.rank (-(l : ℤ)) \ D).card : ℝ) + (b.rank (-(l : ℤ)) ∩ D).card =
    (b.rank (-(l : ℤ))).card := by exact_mod_cast hs
  unfold Split.p Split.reject
  rw [eq_div_iff hc.ne', sub_mul, div_mul_cancel₀ _ hc.ne']
  linarith

/-- In any case the complement is the rejection or the rank is empty. -/
theorem rank_nonempty {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (l : ℕ)
    (h₁ : l ≤ b.K) (h₂ : b.K ≤ b.m) (h₃ : b.g + l ≤ b.N) : (b.rank (-(l : ℤ))).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h := uniform_order_rank_acceptance b hm hK univ (-(l : ℤ)) (by omega) (by omega) (by omega)
    (by omega)
  have h' : b.p univ (-(l : ℤ)) = 0 := by unfold Split.p; rw [hne]; simp
  rw [h'] at h
  simp only [mem_univ, if_true, Fintype.expect_const] at h
  exact one_ne_zero h

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

/-- The estimates kept at level `η`, for the powers up to `n`. -/
structure Level (s : Sequence) (K : ℕ → ℕ) (C : ℕ → ℝ) (i q L n : ℕ) (η : ℝ) : Prop where
  room : Room (Split.pure (s.params i) (K i)) (4*q*L) L
  short : (L : ℝ) ≤ 1 / (Split.pure (s.params i) (K i)).H
  slope : ((4*q*L : ℕ) : ℝ) * (Split.pure (s.params i) (K i)).H ≤ η
  second : ((4*q*L : ℕ) : ℝ)^2 / K i ≤ η
  third : ((4*q*L : ℕ) : ℝ)^3 / K i ≤ η
  powers : ∀ p ≤ n, ∀ k ∈ Icc 1 (4*q*L),
    (Split.pure (s.params i) (K i)).reject (s.family i) k ≤ C p / (k : ℝ)^p
  mean : |expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
    (familyCutoff _ (s.family i) (4*q*L) L o : ℝ))| ≤ η
  gain : ((4*q*L : ℕ) : ℝ) *
    mergerGain (familyTests (Split.pure (s.params i) (K i)) (s.family i) (4*q*L) L) ≤ η

/-- The rank powers used in 26.3, with one constant for each natural exponent. -/
def RankPowers (s : Sequence) (K : ℕ → ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ p k : ℕ, 1 ≤ k → ∀ᶠ i in atTop,
    (Split.pure (s.params i) (K i)).reject (s.family i) k ≤ C p / (k : ℝ)^p

theorem room_eventually (hc₁ : 0 < c₁) (hset : TailSetting s K c₁ δ₀) (M L : ℕ) (hL : L ≤ M) :
    ∀ᶠ i in atTop, Room (Split.pure (s.params i) (K i)) M L := by
  filter_upwards [bounded_repartition_fixed_room c₁ δ₀ hc₁ s K hset M,
    bounded_repartition_population c₁ δ₀ hc₁ s K hset, hset.1.2.1.eventually_ge_atTop 8]
    with i h₁ ⟨_, _, _, _, h₂, _, h₃⟩ hr
  refine ⟨hL, h₁.1, h₁.2, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- The numerical step: the correction of `gain_compare` for `M = 4 q L` and `q ≤ L`. -/
theorem correction_small {q L : ℕ} {P R η p r : ℝ} (hq : 1 ≤ q) (hqL : q ≤ L) (hP : 0 ≤ P)
    (hR : 0 ≤ R) (hp : p ≤ P / ((L : ℝ)+1)^8) (hr : r ≤ R / ((4*q*L : ℕ) : ℝ)^8)
    (hL : 2048 * (P + R) ≤ η * L) (hη : 0 ≤ η) :
    ((4*q*L : ℕ) : ℝ) * (2*(((4*q*L : ℕ) : ℝ)+L) * ((((4*q*L : ℕ) : ℝ)+L+2) * (p + r))) ≤ η / 2 := by
  set M : ℝ := ((4*q*L : ℕ) : ℝ) with hMdef
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hq.trans hqL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqL' : (q : ℝ) ≤ L := by exact_mod_cast hqL
  have hM : M = 4*q*L := by rw [hMdef]; push_cast; ring
  have hLM : 4 * (L : ℝ) ≤ M := by rw [hM]; nlinarith
  have hML : M ≤ 4*(L : ℝ)^2 := by rw [hM]; nlinarith
  have hM₀ : 0 < M := by linarith
  have hp' : p ≤ P / (L : ℝ)^8 := hp.trans
    (div_le_div_of_nonneg_left hP (by positivity) (pow_le_pow_left₀ hL₀.le (by linarith) 8))
  have hr' : r ≤ R / (L : ℝ)^8 := hr.trans
    (div_le_div_of_nonneg_left hR (by positivity) (pow_le_pow_left₀ hL₀.le (by linarith) 8))
  have hpr : p + r ≤ (P + R) / (L : ℝ)^8 := by rw [add_div]; exact add_le_add hp' hr'
  have h₁ : M + L ≤ 2*M := by linarith
  have h₂ : M + L + 2 ≤ 2*M := by linarith
  have hPR : 0 ≤ P + R := by positivity
  calc
    _ = M * (2*(M+L) * (M+L+2)) * (p + r) := by ring
    _ ≤ M * (2*(M+L) * (M+L+2)) * ((P + R) / (L : ℝ)^8) := by gcongr
    _ ≤ M * (2*(2*M) * (2*M)) * ((P + R) / (L : ℝ)^8) := by gcongr
    _ = 8 * M^3 * ((P + R) / (L : ℝ)^8) := by ring
    _ ≤ 8 * (4*(L : ℝ)^2)^3 * ((P + R) / (L : ℝ)^8) := by gcongr
    _ = 512 * (P + R) / (L : ℝ)^2 := by field_simp; ring
    _ ≤ η / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : η * L ≤ η * (L : ℝ)^2 := by
        refine mul_le_mul_of_nonneg_left ?_ hη
        nlinarith
      nlinarith

set_option maxHeartbeats 1000000 in
/-- Every level is reached by some clip. -/
theorem level_exists (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) {B : ℝ} (hB : 1 ≤ B)
    (hw : ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ B) {C : ℕ → ℝ} (hC : ∀ p, 0 < C p)
    (hrank : RankPowers s K C) (n : ℕ) (η : ℝ) (hη : 0 < η)
    (R : ℕ → ℕ → ℕ → Prop) (hR : ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → Even q → ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∀ᶠ i in atTop, R i q L) :
    ∃ q L : ℕ, n + 1 ≤ q ∧ Even q ∧ q ≤ L ∧ ∀ᶠ i in atTop, Level s K C i q L n η ∧ R i q L := by
  have hfirst := bounded_first_clip_of c₁ hc₁ δ₀ hδ h22
  obtain ⟨P, hP, hpos⟩ := growing_rank_positive_input_of_tail c₁ δ₀ hδ.1.le h22 8 (by decide)
  obtain ⟨q₀, hq₀⟩ := hfirst s K hset B hB hw η hη
  obtain ⟨qR, hqR⟩ := hR
  let q := 2 * (max q₀ (max qR (n+1)))
  have hqm := le_max_right q₀ (max qR (n+1))
  have hqq : q₀ ≤ q := by have := le_max_left q₀ (max qR (n+1)); omega
  have hqr : qR ≤ q := by have := le_max_left qR (n+1); omega
  have hqn : n + 1 ≤ q := by have := le_max_right qR (n+1); omega
  have hqe : Even q := ⟨max q₀ (max qR (n+1)), by dsimp only [q]; ring⟩
  obtain ⟨LR, hLR⟩ := hqR q hqr hqe
  obtain ⟨L₀, hL₀⟩ := hq₀ q hqq
  let L := max (max (max L₀ LR) q) ⌈2048 * (P * B^8 + C 8) / η⌉₊
  have hLL₀ : max L₀ LR ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hLL : L₀ ≤ L := (le_max_left _ _).trans hLL₀
  have hqL : q ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hLη : 2048 * (P * B^8 + C 8) ≤ η * L := by
    have h : 2048 * (P * B^8 + C 8) / η ≤ L := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _ : _ ≤ L))
    rw [div_le_iff₀ hη] at h
    linarith
  let M := 4*q*L
  have hL₁ : 1 ≤ L := by omega
  have hLM : L ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hL₁.trans hLM
  have hM₀ : (0 : ℝ) < M := by linarith
  -- the longer clip
  obtain ⟨q₁, hq₁⟩ := hfirst s K hset B hB hw (η / (2*M)) (by positivity)
  let q' := max q₁ (q+1)
  obtain ⟨L₁, hL₁'⟩ := hq₁ q' (le_max_left _ _)
  let L' := max L₁ (L+1)
  let M' := 4*q'*L'
  have hq' : q + 1 ≤ q' := le_max_right _ _
  have hL' : L + 1 ≤ L' := le_max_right _ _
  have hLM' : L' ≤ M' := Nat.le_mul_of_pos_left _ (by omega)
  have hMM : M < M' := by
    calc M < 4*q*L' := by dsimp only [M]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ M' := Nat.mul_le_mul_right _ (by omega)
  have hH : Tendsto (fun i => (Split.pure (s.params i) (K i)).H) atTop (𝓝 0) :=
    (short_width_scales hset.1 hset.2.2.1 hc₁ hset.2.2.2.2.1 rank_ratios).1
  have hKr : Tendsto (fun i => (K i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hset.2.2.2.2.1.1
  have hpow : ∀ᶠ i in atTop, ∀ p ∈ range (max n 8 + 1), ∀ k ∈ Icc 1 M,
      (Split.pure (s.params i) (K i)).reject (s.family i) k ≤ C p / (k : ℝ)^p :=
    (eventually_all_finset _).mpr fun p _ => (eventually_all_finset _).mpr fun k hk =>
      hrank p k (mem_Icc.mp hk).1
  refine ⟨q, L, hqn, hqe, hqL, Eventually.and ?_ (hLR L ((le_max_right _ _).trans hLL₀))⟩
  filter_upwards [room_eventually hc₁ hset M' L' hLM', hpow, hL₀ L hLL, hL₁' L' (le_max_left _ _),
    hH.eventually (gt_mem_nhds (show 0 < min (1 / ((L : ℝ)+1)) (η / M) by positivity)),
    hKr.eventually_ge_atTop ((M : ℝ)^3 / η), slope_pos hc₁ hset, hset.2.2.1, hpos s K hset, hw,
    hset.2.2.2.2.1.1.eventually_ge_atTop 1]
    with i hR hpow h₁ h₂ hHs hKs hH₀ ⟨hK, hm⟩ hp hwi hK₁
  let b := Split.pure (s.params i) (K i)
  have hm' : b.m ≤ (s.params i).n := hm.le
  have hbase := hset.1.1 i
  have hD : Admissible (s.params i) (s.family i) := hbase.2.2.2.2.2.1
  have hs : Shifted (s.family i) := hbase.2.2.2.2.1
  have hr := hR
  obtain ⟨_, r₁, r₂, r₃, r₄⟩ : Room b M' L' := hR
  have hRs : Room b M L := ⟨hLM, by omega, by omega, r₃, r₄⟩
  have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK₁
  have hH₁ : b.H * ((L : ℝ)+1) < 1 := by
    have := hHs.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have hH₂ : b.H * M < η := by
    have := hHs.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hM₀] at this
  have hL₂ : ((L+1 : ℕ) : ℝ) ≤ 1 / b.H := by
    rw [le_div_iff₀ hH₀]; push_cast; linarith
  have hcube : (M : ℝ)^3 / K i ≤ η := by
    rw [div_le_iff₀ hη] at hKs
    rw [div_le_iff₀ hK₀]; linarith
  have hC₀ : (h₁ hm').1 = (h₁ hm').1 := rfl
  have hmean := (h₁ hm').1.1
  have hgain := (h₂ hm').1.2
  rw [← mergerGain_eq_pairGain b hm' hK hD 8 q' (by omega) (by omega)] at hgain
  have hcomp := gain_compare b hm' hK hD hs hMM (by omega : L < L') hLM hr
  have hne := rank_nonempty b hm' hK M (by omega) (by omega) (by omega)
  rw [one_sub_p b _ M hne] at hcomp
  have hp₈ : b.p (s.family i) ((L+1 : ℕ) : ℤ) ≤ P * B^8 / ((L : ℝ)+1)^8 := by
    refine (hp.2.2 (L+1) (by omega) hL₂).trans ?_
    rw [div_pow, mul_div_assoc']
    push_cast
    have : 0 ≤ ShortWidth s δ₀ K i := by linarith [hp.1]
    gcongr
  have hr₈ : b.reject (s.family i) M ≤ C 8 / (M : ℝ)^8 :=
    hpow 8 (mem_range.mpr (by omega)) M (mem_Icc.mpr ⟨hL₁.trans hLM, le_rfl⟩)
  have hcorr := correction_small (η := η) (by omega : 1 ≤ q) hqL (by positivity) (hC 8).le hp₈ hr₈
    hLη hη.le
  refine ⟨hRs, ?_, ?_, ?_, hcube, fun p hp' => hpow p (mem_range.mpr (by omega)), ?_, ?_⟩
  · refine le_trans ?_ hL₂
    exact_mod_cast Nat.le_succ L
  · change (M : ℝ) * b.H ≤ η
    linarith
  · refine le_trans ?_ hcube
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hM₁ (by norm_num)) hK₀.le
  · rw [expectation_familyCutoff b hm' hK hD 8 q (M := 4*q*L) (L := L)
      (by change M ≤ _; omega) (by omega) (by omega) (by change b.g + M ≤ _; omega)
      (fun z => (z : ℝ))]
    exact hmean
  · change (M : ℝ) * mergerGain (familyTests b (s.family i) M L) ≤ η
    have h₃ := mul_le_mul_of_nonneg_left hcomp hM₀.le
    rw [mul_add] at h₃
    have h₄ : (M : ℝ) * mergerGain (familyTests b (s.family i) M' L') ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_left hgain hM₀.le
      refine this.trans (le_of_eq ?_)
      field_simp
    exact h₃.trans (by linarith [hcorr])

end WindowCases
