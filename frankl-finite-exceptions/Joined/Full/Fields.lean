module

public import Joined.Full.Missing
public import Joined.Full.Scales
public import Joined.Short.JoinSummary

@[expose] public section

/-! What the tree needs from the fields of `ClipEstimates` other than `designation`. -/

open Finset Filter Window WindowTree WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowFull

variable {s : Sequence} {K : ℕ → ℕ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ} {c₁ : ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

theorem fields_second (hS : ∀ i, 1 ≤ S i) (h : ClipFields s K S M L μ c) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) ≤ F * (S i)^2 := by
  obtain ⟨F, hF, h⟩ := h.twelfth
  refine ⟨1 + F, by linarith, ?_⟩
  filter_upwards [h] with i h
  let b := Split.pure (s.params i) (K i)
  have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
  have hpt (t : ℝ) : t^2 ≤ (S i)^2 * 1 + 1 / (S i)^10 * |t|^12 := by
    have hx : 0 ≤ |t| / S i := by positivity
    have h₁ : (|t| / S i)^2 ≤ 1 + (|t| / S i)^12 := by
      rcases le_total (|t| / S i) 1 with h | h
      · linarith [pow_le_one₀ (n := 2) hx h, pow_nonneg hx 12]
      · linarith [pow_le_pow_right₀ h (show 2 ≤ 12 by norm_num)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (S i)^2 by positivity)
    have e₁ : (S i)^2 * (|t| / S i)^2 = t^2 := by
      rw [div_pow, sq_abs]; field_simp
    rw [e₁] at h₂
    exact h₂.trans (le_of_eq (by field_simp))
  have h₁ : expectation (univ : Finset (ChainOrders b)) (fun _ => (1 : ℝ)) = 1 := by
    rw [expectation_univ]; exact expect_const univ_nonempty _
  refine (expectation_mono' fun o _ => hpt _).trans ?_
  rw [expectation_add', expectation_mul', expectation_mul', h₁]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / (S i)^10 by positivity)
  have e : 1 / (S i)^10 * (F * (S i)^12) = F * (S i)^2 := by field_simp
  linarith

/-- 24.3 on the clip, from the fields without `designation`: the proof of `clip_residual`. -/
theorem fields_residual (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (h : ClipFields s K S M L μ c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      CenteredOnParts b (c i) ∧
      (𝔼 o : ChainOrders b, cutoffResidual b (s.family i) (M i) (L i) (μ i) (c i) o) = 0 ∧
      (𝔼 o : ChainOrders b, (cutoffResidual b (s.family i) (M i) (L i) (μ i) (c i) o)^2) ≤
        ε * (S i)^2 := by
  have hV := cutoffSequence_valid (μ := μ) (c := c) hs hc₁ hP hA h.pos h.clip h.scale h.slope
  obtain ⟨C, hC, h3⟩ := split_projection c₁ hc₁
  filter_upwards [h3 _ hV h.projected, h.error (ε / C) (by positivity), hV.2.2.2.2, h.projected]
    with i h₁ h₂ hv hp
  have h₁' : pairAggregateError ((cutoffSequence s K M L μ c).tests i) +
      ((cutoffSequence s K M L μ c).tests i).average
        (fun o u => ((cutoffSequence s K M L μ c).residual i o u)^2) ≤
      C * (M i : ℝ) * ((cutoffSequence s K M L μ c).gain i + (M i : ℝ)^2 / K i) := h₁
  rw [cutoffSequence_residual] at h₁'
  have h₀ : 0 ≤ pairAggregateError ((cutoffSequence s K M L μ c).tests i) :=
    pairAggregateError_nonneg _ hv
  have h₃ := mul_le_mul_of_nonneg_left h₂ hC.le
  have e : C * (ε / C * (S i)^2) = ε * (S i)^2 := by field_simp
  have hm := familyTests_average_cutoff (b := Split.pure (s.params i) (K i)) (D := s.family i)
    (M := M i) (L := L i) fun o t => (t : ℝ) - μ i - score (c i) ((chainOfOrders o).row 0)
  refine ⟨hp.1, ?_, ?_⟩
  · rw [← expectation_univ]
    exact hm.symm.trans hp.2.1
  · rw [← expectation_univ]
    dsimp only at h₁'
    have : expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
        ((familyCutoff (Split.pure (s.params i) (K i)) (s.family i) (M i) (L i) o : ℝ) - μ i -
          score (c i) ((chainOfOrders o).row 0))^2) ≤ ε * (S i)^2 := by linarith
    exact this

/-- The variance of the score of a random prefix. -/
theorem prefix_bound {k n : ℕ} {f : Fin n → ℝ} {r Q V : ℝ} (hr : 0 < r) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hf : ∑ x, f x = 0) (hfr : (k : ℝ) / n ≤ 3 / r) (hle : ∑ x, (f x)^2 ≤ Q)
    (hQ : Q ≤ 4 * r * V) :
    (𝔼 π : Equiv.Perm (Fin n), (∑ j ∈ firstPositions n k, f (π j))^2) ≤ 12 * V := by
  have h₁ := prefix_square hk hkn hf
  have e : (𝔼 π : Equiv.Perm (Fin n), (∑ j ∈ firstPositions n k, f (π j))^2) =
      𝔼 π : Equiv.Perm (Fin n), (score f (orderedPrefix π k))^2 := by
    refine expect_congr rfl fun π _ => ?_
    unfold score
    rw [orderedPrefix_eq, smul_eq_map, sum_map]; rfl
  rw [e]
  refine h₁.trans ?_
  calc
    _ ≤ 3 / r * (4 * r * V) :=
      mul_le_mul hfr (hle.trans hQ) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

/-- The variance of the score of a random prefix of either part, for one index. -/
theorem prefix_pair {a : Parameters} {b : Split a} {D : Family a.n} {M L : ℕ} {μ F T : ℝ}
    {c : Fin a.n → ℝ} (hv : (familyTests b D M L).Valid)
    (hp : (familyTests b D M L).Projected μ c) (hm : b.m ≤ a.n) {r : ℝ} (hr : 0 < r)
    (k₂ : 2 ≤ b.K) (g₂ : 2 ≤ b.g) (km : b.K ≤ b.m) (gN : b.g ≤ b.N)
    (f₁ : (b.K : ℝ) / b.m ≤ 3 / r) (f₂ : (b.g : ℝ) / b.N ≤ 3 / r)
    (f₃ : 1 / (4 * r) ≤ (b.K : ℝ) * (b.m - b.K) / (b.m * (b.m - 1)))
    (f₄ : 1 / (4 * r) ≤ (b.g : ℝ) * (b.N - b.g) / (b.N * (b.N - 1)))
    (h₂ : expectation (univ : Finset (ChainOrders b)) (fun o => (familyCutoff b D M L o : ℝ)^2) ≤
      F * T^2) :
    (𝔼 π : Equiv.Perm (Fin b.m), (∑ j ∈ firstPositions b.m b.K, c (insideLabel hm (π j)))^2) ≤
        12 * F * T^2 ∧
      (𝔼 π : Equiv.Perm (Fin b.N), (∑ j ∈ firstPositions b.N b.g, c (outsideLabel hm (π j)))^2) ≤
        12 * F * T^2 := by
  have hsq := projected_square hv hp hm hr k₂ g₂ km gN f₃ f₄
  have hc := hp.1
  have hcI : ∑ x, insideCoeff hm c x = 0 := by rw [sum_insideCoeff hm]; exact hc.1
  have hcO : ∑ x, outsideCoeff hm c x = 0 := by
    rw [sum_outsideCoeff hm, ← compl_eq_univ_sdiff]; exact hc.2
  have hparts := sum_sq_parts hm c
  have hI₀ : 0 ≤ ∑ x, (insideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hO₀ : 0 ≤ ∑ x, (outsideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hQ : ∑ x, (c x)^2 ≤ 4 * r * (F * T^2) :=
    hsq.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [mul_assoc]
  have q₁ : ∑ x, (insideCoeff hm c x)^2 ≤ ∑ x, (c x)^2 := by rw [hparts]; exact le_add_of_nonneg_right hO₀
  have q₂ : ∑ x, (outsideCoeff hm c x)^2 ≤ ∑ x, (c x)^2 := by rw [hparts]; exact le_add_of_nonneg_left hI₀
  have p₁ := prefix_bound (V := F * T^2) hr k₂ km hcI f₁ q₁ hQ
  have p₂ := prefix_bound (V := F * T^2) hr g₂ gN hcO f₂ q₂ hQ
  exact ⟨p₁, p₂⟩

/-- The variances of the prefix scores are at most `V`. -/
def PrefixVariance {a : Parameters} (b : Split a) (c : Fin a.n → ℝ) (V : ℝ) : Prop :=
  ∀ hm : b.m ≤ a.n,
    (𝔼 π : Equiv.Perm (Fin b.m),
      (∑ i ∈ firstPositions b.m b.K, c (insideLabel hm (π i)))^2) ≤ V ∧
    (𝔼 π : Equiv.Perm (Fin b.N),
      (∑ i ∈ firstPositions b.N b.g, c (outsideLabel hm (π i)))^2) ≤ V

theorem fields_prefix (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : ClipFields s K S M L μ c) :
    ∃ V : ℝ, 0 < V ∧ ∀ᶠ i in atTop,
      PrefixVariance (Split.pure (s.params i) (K i)) (c i) (V * (S i)^2) := by
  obtain ⟨F, hF, h₂⟩ := fields_second hS h
  have hV := cutoffSequence_valid (μ := μ) (c := c) hs hc₁ hP hA h.pos h.clip h.scale h.slope
  refine ⟨12 * F, by positivity, ?_⟩
  filter_upwards [h₂, hV.2.2.2.2, h.projected,
    sampling_fractions hs hc₁ hP hA (Eventually.of_forall hS) hSH] with i h₂ hv hp hsf
  intro hm
  obtain ⟨hr, k₂, g₂, m₀, n₀, km, gN, f₁, f₂, f₃, f₄⟩ := hsf
  exact prefix_pair hv hp hm hr k₂ g₂ km gN f₁ f₂ f₃ f₄ h₂

theorem missing_eventually (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i) (h : ClipFields s K S M L μ c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      b.reject (s.family i) (L i) ≤ ε ∧
        (L i : ℝ) * Real.sqrt (b.reject (s.family i) (L i)) ≤ ε * S i := by
  obtain ⟨F, hF, h12⟩ := h.twelfth
  let A := 1 + F / ε + F / ε^2
  have hA₀ : 1 ≤ A := by dsimp only [A]; have : 0 ≤ F / ε + F / ε^2 := by positivity
                         linarith
  filter_upwards [h12, h.wide A, h.clip, hP, slab_scales hs hc₁ hP hA (S := fun i => (M i : ℝ))
    (Eventually.of_forall fun i => by exact_mod_cast h.pos i) h.slope (τ := 1) (B := 1) (G := 1)
    one_pos one_pos le_rfl] with i h12 hw hLM hPi hsc
  let b := Split.pure (s.params i) (K i)
  obtain ⟨_, _, hK, hg, hKm, hgN, _⟩ := hsc
  change 1 * (M i : ℝ)^2 ≤ b.K at hK
  change 1 * (M i : ℝ)^2 ≤ b.g at hg
  change 2 * (b.K : ℝ) ≤ b.m at hKm
  change 4 * (b.g : ℝ) ≤ b.N at hgN
  have h₁ : (1 : ℝ) ≤ M i := by exact_mod_cast h.pos i
  have h₂ : (M i : ℝ) ≤ (M i : ℝ)^2 := by nlinarith
  have hm := reject_moment (b := b) (M := M i) (L := L i) hPi.2.le hPi.1 (hs.1 i).2.2.2.2.1 hLM
    (by exact_mod_cast (show (M i : ℝ) ≤ b.K by linarith))
    (by exact_mod_cast (show (b.K : ℝ) + M i ≤ b.m by linarith))
    (by exact_mod_cast (show (M i : ℝ) ≤ b.g by linarith))
    (by exact_mod_cast (show (b.g : ℝ) + M i ≤ b.N by linarith))
  set δ := b.reject (s.family i) (L i)
  have hδ₀ : 0 ≤ δ := reject_nonneg _ _
  have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
  have hL₀ : 0 < (L i : ℝ) := (mul_pos (by linarith) hS₀).trans hw
  set x := S i / L i
  have hx₀ : 0 < x := by positivity
  have hxA : A * x ≤ 1 := by
    dsimp only [x]; rw [mul_div_assoc', div_le_one hL₀]; exact hw.le
  have hx₁ : x ≤ 1 := by nlinarith
  have hδ : δ ≤ F * x^12 := by
    have : (L i : ℝ)^12 * δ ≤ F * (S i)^12 := hm.trans h12
    dsimp only [x]
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have a₁ : F * x ≤ ε := by
    have : F / ε * x ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by
      dsimp only [A]; have : 0 ≤ F / ε^2 := by positivity
      linarith) hx₀.le) hxA
    rw [div_mul_eq_mul_div, div_le_one hε] at this
    exact this
  have a₂ : F * x ≤ ε^2 := by
    have : F / ε^2 * x ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by
      dsimp only [A]; have : 0 ≤ F / ε := by positivity
      linarith) hx₀.le) hxA
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at this
    exact this
  have p₁₂ : x^12 ≤ x := by simpa using pow_le_pow_of_le_one hx₀.le hx₁ (show 1 ≤ 12 by norm_num)
  have p₃ : x^12 ≤ x * x^2 := by
    have := pow_le_pow_of_le_one hx₀.le hx₁ (show 3 ≤ 12 by norm_num)
    linarith [show x^3 = x * x^2 by ring]
  refine ⟨hδ.trans ((mul_le_mul_of_nonneg_left p₁₂ hF.le).trans a₁), ?_⟩
  have hδ₂ : δ ≤ (ε * x)^2 := by
    calc
      δ ≤ F * (x * x^2) := hδ.trans (mul_le_mul_of_nonneg_left p₃ hF.le)
      _ = F * x * x^2 := by ring
      _ ≤ ε^2 * x^2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (L i : ℝ) * (ε * x) := by
      gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hδ₂⟩
    _ = ε * S i := by dsimp only [x]; field_simp

theorem slot_arith {r k g m N t u α β η ε : ℝ} (hr : 0 < r) (hk : 0 < k) (hg : 0 < g)
    (hm : 0 < m) (hN : 0 < N) (hη : 0 < η) (hη₁ : η ≤ 1/2) (hη₂ : η ≤ ε / 4) (hα : 0 < α)
    (hβ : 0 < β) (hab : α + β < η) (em : m = t + r * k) (eα : t = α * m)
    (eN : N + u = r * g) (eβ : u = β * N) (ht : 0 ≤ t) (hu : 0 ≤ u) (h1K : 1 ≤ η * k)
    (h1g : 1 ≤ η * g) :
    (t + r) / m ≤ ε ∧ (u + r) / N ≤ ε ∧ t / (r * k) + u / (r * g) ≤ ε := by
  have htm : t ≤ η * m := by
    rw [eα]; exact mul_le_mul_of_nonneg_right (by linarith) hm.le
  have htN : u ≤ η * N := by
    rw [eβ]; exact mul_le_mul_of_nonneg_right (by linarith) hN.le
  have a₁ : η * m ≤ 1/2 * m := mul_le_mul_of_nonneg_right hη₁ hm.le
  have hrk : 0 < r * k := mul_pos hr hk
  have hrg : 0 < r * g := mul_pos hr hg
  have b₁ : r ≤ η * (r * k) := by nlinarith
  have b₂ : r ≤ η * (r * g) := by nlinarith
  have c₁ : η * (r * k) ≤ η * m := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have a₂ : η * N ≤ 1/2 * N := mul_le_mul_of_nonneg_right hη₁ hN.le
  have c₂ : η * (r * g) ≤ η * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have d₁ : 4 * η * m ≤ ε * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
  have d₂ : 4 * η * N ≤ ε * N := mul_le_mul_of_nonneg_right (by linarith) hN.le
  have p₁ : 0 < η * m := mul_pos hη hm
  have p₂ : 0 < η * N := mul_pos hη hN
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hm]; linarith
  · rw [div_le_iff₀ hN]; linarith
  · have q₁ : t / (r * k) ≤ 2 * η := by
      rw [div_le_iff₀ hrk]
      have : η * m ≤ η * (2 * (r * k)) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith
    have q₂ : u / (r * g) ≤ η := by
      rw [div_le_iff₀ hrg]
      exact htN.trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
    linarith

/-- The slot densities tend to zero, and `α S` stays bounded. -/
theorem slots_eventually (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let b := Split.pure a (K i)
      0 ≤ b.α ∧ b.α * S i ≤ 1 ∧ ((a.t : ℝ) + a.r) / b.m ≤ ε ∧
        (((a.t + a.u.toNat : ℕ) : ℝ) + a.r) / b.N ≤ ε ∧
        (a.t : ℝ) / (a.r * b.K) + ((a.t + a.u.toNat : ℕ) : ℝ) / (a.r * b.g) ≤ ε := by
  let η := min (1/2) (ε / 4)
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1/2 := min_le_left _ _
  have hη₂ : η ≤ ε / 4 := min_le_right _ _
  filter_upwards [hs.2.1.eventually_ge_atTop 1, hP, hA.1.eventually_ge_atTop (⌈2 / η⌉₊ + 1),
    hA.1.eventually_ge_atTop (⌈2 / (η * c₁)⌉₊ + 1), hA.2.1,
    hA.2.2.1.eventually (gt_mem_nhds hη), pure_width_rates_pos hs hP,
    (log_odds_rate hs hP hA).eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)),
    hSH.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)), (central_scale hs hP hA).2]
    with i hr hPi hK hK' hg hab hrt hlog hSHi hsc
  let a := s.params i
  let b := Split.pure a (K i)
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hKη : 2 / η ≤ K i := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / η⌉₊ ≤ K i))
  have hKc : 2 / (η * c₁) ≤ K i :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / (η * c₁)⌉₊ ≤ K i))
  have hK₀ : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i by omega)
  change c₁ * (K i : ℝ) ≤ b.g at hg
  have hg₀ : (0 : ℝ) < b.g := (mul_pos hc₁ hK₀).trans_le hg
  have hα : 0 < b.α := hrt.1
  have hβ : 0 < b.β := hrt.2
  change b.α + b.β < η at hab
  have hm₀ : (0 : ℝ) < b.m := by
    have h : 0 < b.m := Nat.add_pos_left (hs.1 i).1.2.1 _
    exact_mod_cast h
  have hN₀ : (0 : ℝ) < b.N := by exact_mod_cast (show 0 < a.n - b.m from Nat.sub_pos_of_lt hPi.2)
  have em : (b.m : ℝ) = a.t + a.r * K i := by
    change ((a.t + a.r * K i : ℕ) : ℝ) = _; push_cast; ring
  have eα : (a.t : ℝ) = b.α * b.m := by
    have : b.α = 1 - a.r * ((K i : ℝ) / b.m) := rfl
    rw [this]; field_simp; linarith
  have eN : (b.N : ℝ) + ((a.t + a.u.toNat : ℕ) : ℝ) = a.r * b.g := by
    have h₁ : ((a.u.toNat : ℕ) : ℤ) = (a.r : ℤ) * a.d - a.n := Int.toNat_of_nonneg (hs.1 i).2.2.1
    have h₂ : b.K + b.g = a.d := Nat.add_sub_cancel' hPi.1
    have h₃ : (b.m : ℤ) = a.t + a.r * K i := by
      change ((a.t + a.r * K i : ℕ) : ℤ) = _; push_cast; ring
    have h₄ : (b.m : ℤ) + b.N = a.n := by exact_mod_cast Nat.add_sub_cancel' hPi.2.le
    have h₅ : (a.r : ℤ) * a.d = a.r * K i + a.r * b.g := by
      rw [← h₂]; push_cast; change (a.r : ℤ) * ((K i : ℤ) + b.g) = _; ring
    have : ((b.N + (a.t + a.u.toNat) : ℕ) : ℤ) = ((a.r * b.g : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have eβ : ((a.t + a.u.toNat : ℕ) : ℝ) = b.β * b.N := by
    have : b.β = a.r * ((b.g : ℝ) / b.N) - 1 := rfl
    rw [this]; field_simp; linarith
  have hfin := slot_arith hr₀ hK₀ hg₀ hm₀ hN₀ hη hη₁ hη₂ hα hβ hab em eα eN eβ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rw [div_le_iff₀ hη] at hKη; linarith)
    (by
      rw [div_le_iff₀ (by positivity)] at hKc
      have := mul_le_mul_of_nonneg_left hg hη.le
      linarith)
  refine ⟨hα.le, ?_, hfin⟩
  · have hl : 1/2 < b.ell / (b.α + b.β) := hlog
    rw [lt_div_iff₀ (add_pos hα hβ)] at hl
    have hPp : 0 < b.P := hsc.2.2.1
    have hH : b.ell ≤ b.H := le_add_of_nonneg_right (by positivity)
    have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
    change S i * b.H < 1/2 at hSHi
    have := mul_le_mul_of_nonneg_right (show b.α ≤ 2 * b.H by linarith) hS₀.le
    linarith

end WindowFull
