module

public import Joined.Join.Step

@[expose] public section

/-! **Lemma 33.5 in its local form** (`Stmt_33_5_local`) from the gain of (33.2) for uniform designs, and
the end of Theorem X2. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong WindowMean WindowLocal Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowJoin

variable {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ} {p : (i : ℕ) → PrecisionScore (s.params i).n}

/-- The range of the first stop. -/
noncomputable def stopRange (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n)
    (i : ℕ) : ℝ := Real.sqrt ((p i).scale * (Split.pure (s.params i) (K i)).P)

theorem eventually_index_good (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : UniformGain s K p) :
    ∃ H C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IndexGood (s.params i) (K i) (p i) (stopRange s K p i) H C₀ ε := by
  obtain ⟨C, H₁, hE⟩ := uniform_pair_data h hc hg
  obtain ⟨C', -, hrow⟩ := uniform_row h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  obtain ⟨_, -, hF⟩ := long_facts h
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  refine ⟨2*H₁+1, max 32 (2*C), fun ε hε => ?_⟩
  obtain ⟨Q, δ, hQ, hδ, hδ', hE⟩ := hE ε hε
  filter_upwards [hE, hrow Q hQ δ hδ hδ', hF 1 one_pos, hPT.eventually_ge_atTop 96,
    eventually_power_gap hPT (show (11/10:ℝ) < 2 by norm_num) (240*Q+24),
    eventually_power_gap hPT (show (1:ℝ) < 11/10 by norm_num) 4,
    eventually_power_gap hPT (show (8/5:ℝ) < 198/100 by norm_num) (1/ε^2),
    h.2.2.2.2.2.2.2.2.1, long_scale_le h.2.2.2.2.2.2.1 1 one_pos]
    with i hE hrow hF hP h1 h2 h3 hL hSP
  obtain ⟨E, rfl, rfl, hu⟩ := hE
  let b := Split.pure (s.params i) (K i)
  let S := (p i).scale
  have hP0 : 0 < b.P := by linarith
  have hS : 0 < S := hF.scale_pos
  have hPK : b.P^2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK : (b.K : ℝ) = K i := rfl
  rw [one_mul] at hSP
  rw [Real.rpow_one] at h2
  have hR : stopRange s K p i ≤ b.P := by
    unfold stopRange
    refine Real.sqrt_le_iff.mpr ⟨hP0.le, ?_⟩
    nlinarith only [hSP.2, hP0]
  have hp1 : 1 ≤ b.P^(11/10:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  refine index_good E hu ⟨hP, ?_, ?_, ?_⟩ hF.m_le hS hε hrow ?_ ?_
  · rw [hK]; linarith [hF.g_ge]
  · have h4 : (lowClip b : ℝ) ≤ b.P^(11/10:ℝ) := Nat.floor_le (by positivity)
    have h5 : (24:ℝ) * (10*E.Q*lowClip b + 1) ≤ b.K := by
      rw [← hPK, ← Real.rpow_natCast b.P 2]
      refine le_trans ?_ h1
      have := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 240*E.Q by positivity)
      push_cast
      nlinarith only [this, hp1]
    exact_mod_cast h5
  · refine Nat.le_floor ?_
    have h4 : 0 ≤ stopRange s K p i := Real.sqrt_nonneg _
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * stopRange s K p i by linarith)
    linarith
  · have h4 : b.P^2 * b.P^(-(2/5) : ℝ) = b.P^(8/5:ℝ) := by
      rw [← Real.rpow_natCast b.P 2, ← Real.rpow_add hP0]; norm_num
    have h5 : b.P^(198/100:ℝ) ≤ S^2 := by
      have : b.P^(198/100:ℝ) = (b.P^(99/100:ℝ))^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hL 2
    rw [h4]
    have h6 := mul_le_mul_of_nonneg_left (h3.trans h5) (sq_nonneg ε)
    have h7 : ε^2 * (1/ε^2 * b.P^(8/5:ℝ)) = b.P^(8/5:ℝ) := by field_simp
    rw [h7] at h6
    linarith only [h6]
  · have h4 := hF.outside_eq
    have : ((b.N + (s.params i).t + (s.params i).u : ℤ)) = ((s.params i).r * b.g : ℤ) := by
      exact_mod_cast h4.symm
    omega

/-- The ranges `1 ≤ S`, `S = o(R)`, `R = o(P)`. -/
theorem stop_rates (h : LongCounterexample δ₀ s K p) {K' : ℕ → ℝ} (hK : ∀ᶠ i in atTop, K' i = K i) :
    Rates (fun i => (p i).scale) (stopRange s K p) K' := by
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  have hST := long_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  have hle := long_scale_le h.2.2.2.2.2.2.1
  have hlim : Tendsto (fun i => Real.sqrt ((p i).scale / (Split.pure (s.params i) (K i)).P)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => (p i).scale / (Split.pure (s.params i) (K i)).P) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hle (ε/2) (by positivity)).and (hPT.eventually_gt_atTop 0))
      refine ⟨N, fun i hi => ?_⟩
      obtain ⟨⟨h2, h3⟩, h4⟩ := hN i hi.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h2 h4.le), div_lt_iff₀ h4]
      nlinarith only [h3, mul_pos hε h4]
    simpa using h1.sqrt
  have hPK (i) : (Split.pure (s.params i) (K i)).P = Real.sqrt (K i) := rfl
  have base : ∀ᶠ i in atTop, 1 ≤ (p i).scale ∧ (p i).scale ≤ (Split.pure (s.params i) (K i)).P := by
    filter_upwards [hST.eventually_ge_atTop 1, hle 1 one_pos] with i h1 h2
    exact ⟨h1, by linarith [h2.2]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun i => ((Split.pure (s.params i) (K i)).P)^2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hPT
    refine h1.congr' ?_
    filter_upwards [hK] with i hi
    rw [hi]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  · filter_upwards [base] with i hi
    refine ⟨hi.1, Real.le_sqrt_of_sq_le ?_⟩
    nlinarith only [hi.1, hi.2]
  · refine hlim.congr' ?_
    filter_upwards [base, hK] with i hi hk
    have hP : 0 < (Split.pure (s.params i) (K i)).P := by linarith
    rw [hk, ← hPK]
    unfold stopRange
    rw [eq_div_iff hP.ne']
    nth_rewrite 2 [← Real.sqrt_sq hP.le]
    rw [← Real.sqrt_mul (div_nonneg (by linarith [hi.1]) hP.le)]
    congr 1; field_simp
  · refine hlim.congr' ?_
    filter_upwards [base] with i hi
    have hP : 0 < (Split.pure (s.params i) (K i)).P := by linarith
    have hS : 0 < (p i).scale := by linarith
    unfold stopRange
    rw [eq_div_iff (Real.sqrt_pos.mpr (mul_pos hS hP)).ne', ← Real.sqrt_mul (div_nonneg hS.le hP.le)]
    rw [show (p i).scale / (Split.pure (s.params i) (K i)).P * ((p i).scale *
      (Split.pure (s.params i) (K i)).P) = (p i).scale^2 by field_simp]
    exact Real.sqrt_sq hS.le

/-- A sequence of objects from their existence at large indices, with a property at every index. -/
theorem exists_sequence {α : Type*} {P : ℕ → α → Prop} {W : α → Prop}
    (h : ∀ᶠ i in atTop, ∃ x, P i x ∧ W x) :
    ∃ X : ℕ → α, (∀ i, W (X i)) ∧ ∀ᶠ i in atTop, P i (X i) := by
  classical
  obtain ⟨i₀, x₀, -, h₀⟩ := h.exists
  refine ⟨fun i => if hi : ∃ x, P i x ∧ W x then hi.choose else x₀, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hi.choose_spec.2
    · exact h₀
  · filter_upwards [h] with i hi
    rw [dite_eq_left hi]
    exact hi.choose_spec.1

/-- The gain of (33.2) for uniform designs in the marked case. -/
def Stmt_uniform_gain (δ₀ : ℝ) : Prop :=
  ∀ s K p, LongCounterexample δ₀ s K p → Tendsto (slopeCost s K p) atTop (𝓝 0) → UniformGain s K p

/-- **Lemma 33.5, local form.** -/
theorem local_of_gain (hg : Stmt_uniform_gain δ₀) : Stmt_33_5_local δ₀ := by
  classical
  intro s K p h hc
  obtain ⟨H, C₀, hG⟩ := eventually_index_good h hc (hg s K p h hc)
  obtain ⟨e, -, he0, hG⟩ := exists_tolerance (fun ε i => IndexGood (s.params i) (K i) (p i)
    (stopRange s K p i) H C₀ ε) (fun ε ε' i hle hi => hi.mono hle) hG
  let z : ℕ → ℕ := fun i => if hi : IndexGood (s.params i) (K i) (p i) (stopRange s K p i) H C₀ (e i)
    then hi.choose else 0
  refine ⟨z, fun ε hε => ?_⟩
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ 2 * H / A^16 ≤ ε / 2 := by
    refine ⟨max 1 (4 * H / ε), le_max_left _ _, ?_⟩
    have h1 : 1 ≤ max 1 (4 * H / ε) := le_max_left _ _
    have h2 := le_max_right 1 (4 * H / ε)
    have h3 : max 1 (4 * H / ε) ≤ (max 1 (4 * H / ε))^16 := le_self_pow₀ h1 (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h2
    nlinarith only [h2, mul_le_mul_of_nonneg_left h3 hε.le]
  set C := max (max C₀ (16 * A + 3)) 1
  have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCA : 16 * A + 3 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_right _ _
  let Q (i : ℕ) := GoodSet (s.params i) (K i) (p i) (stopRange s K p i) H (e i) (z i) A C
  have hz : ∀ᶠ i in atTop, ∃ good, Q i good := by
    filter_upwards [hG] with i hi
    have h1 := hi.choose_spec A C hA1 hC₀
    have h2 : z i = hi.choose := dif_pos hi
    rw [← h2] at h1
    exact h1
  let good : (i : ℕ) → Finset (DesignSets (s.params i).n) := fun i =>
    if hi : ∃ good, Q i good then hi.choose else ∅
  have hgood : ∀ᶠ i in atTop, Q i (good i) := by
    filter_upwards [hz] with i hi
    have h2 : good i = hi.choose := dif_pos hi
    rw [h2]
    exact hi.choose_spec
  refine ⟨good, ?_, fun G hH => ?_⟩
  · filter_upwards [hgood, he0.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with i h1 h2
    exact h1.1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  obtain ⟨X, hW, hX⟩ := exists_sequence (α := IndexTrial)
    (P := fun i X => X.Fits (p i).scale (stopRange s K p i) A C (1/4) (e i) (e i) ∧
      X.a.r = (s.params i).r ∧ X.b.K = K i ∧
      let I := initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
      ∀ M ∈ [I \ (G i).1, Iᶜ \ (G i).2], ∃ (φ : Fin (s.params i).n → Fin X.a.n) (μ : ℝ),
        Set.InjOn φ M ∧ ∀ x ∈ M, X.coeff (φ x) = (p i).coeff x - μ)
    (W := fun X => ∀ t, X.weight t ∈ Set.Icc (0:ℝ) 2 ∧ (|t| ≤ 4 → Real.exp (-256) ≤ X.weight t)) (by
      filter_upwards [hgood, hH] with i h1 h2
      obtain ⟨X, x1, x2, x3⟩ := h1.2 (G i) h2.2
      exact ⟨X, ⟨x1, x3⟩, x2⟩)
  have hrate := stop_rates h (K' := fun i => ((X i).b.K : ℝ)) (by
    filter_upwards [hX] with i hi
    rw [hi.2.2.1])
  have hrows : Tendsto (fun i => ((X i).a.r : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp h.1.2.1
    refine h1.congr' ?_
    filter_upwards [hX] with i hi
    rw [hi.2.1]
  obtain ⟨F, χ, χ', u, τ, A', e', hA', hrec⟩ := index_local_recovery X (by norm_num : (0:ℝ) < 1/4)
    hA1 hCA (Real.exp_pos (-256)) (Real.exp_le_one_iff.mpr (by norm_num)) (fun i t => (hW i t).1)
    (fun i t => (hW i t).2) hrows hrate he0 he0 (hX.mono fun i hi => hi.1)
  refine ⟨clipExperiment X (stopRange s K p), F, χ, χ', u, τ, A', C, 1/4, 1/4,
    fun i => (p i).scale, stopRange s K p, e', hA', hC1, by norm_num, by norm_num, hrec, ?_⟩
  obtain ⟨_, -, hF⟩ := long_facts h
  filter_upwards [hX, hF 1 one_pos] with i hi hF
  refine ⟨le_mul_of_one_le_left hF.scale_pos.le hC1, ?_, hi.2.2.2⟩
  change ((X i).a.r : ℝ) ≤ _
  rw [hi.2.1]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hC1

/-- **Theorem X2** from the two mean bounds and the gain of (33.2) for uniform designs. -/
theorem long_transition_of_gain (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20) (hfull : Stmt_mean_full δ₀)
    (hmark : Stmt_mean_marked δ₀) (hg : Stmt_uniform_gain δ₀) : Stmt_X2 δ₀ :=
  long_transition_of_local_fields hδ hδ' hfull hmark (local_of_gain hg)

end WindowJoin
