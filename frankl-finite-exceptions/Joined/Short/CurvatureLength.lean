module

public import Joined.Short.CurvatureStep

@[expose] public section

/-! §27.1(d): the iteration in `L`. There is `L` in the range with `L d_L = O(𝖡₂)`. -/

open Filter Finset Window WindowRanks WindowTree WindowCases
open scoped BigOperators Topology

namespace WindowShort

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

/-- The first length of the iteration. -/
noncomputable def firstLength (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (ε : ℝ) (i : ℕ) : ℕ :=
  max 1 ⌈S i * (S i / budgetTwo (Split.pure (s.params i) (K i)) (S i))^ε⌉₊

/-- Every length of the iteration lies in the range. -/
theorem lengths_in_range {S : ℕ → ℝ} {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hερ : ε ≤ ρ/40) (hS : Tendsto S atTop atTop)
    (h : CurvatureScales s K S ρ) :
    ∀ᶠ i in atTop, ∀ m : ℕ,
      ((m : ℝ) ≤ (S i / budgetTwo (Split.pure (s.params i) (K i)) (S i))^ε) → 1 ≤ m →
        ClipRange s K S ε (ρ/11) i (m * firstLength s K S ε i) ∧
        ((m * firstLength s K S ε i : ℕ) : ℝ) ≤
          S i * (S i / budgetTwo (Split.pure (s.params i) (K i)) (S i))^(3*ε) := by
  have hx : 0 < ρ/11 - 2 * ε := by linarith
  filter_upwards [h, (effective_width_top hρ hS h).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hx).comp hS).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop hε).comp (effective_width_top hρ hS h)).eventually_ge_atTop 2]
    with i ⟨h₁, _, _, _, h₂, _⟩ hA h₃ h₄ m hm hm₁
  let A := S i / budgetTwo (Split.pure (s.params i) (K i)) (S i)
  change 1 ≤ A at hA
  change (m : ℝ) ≤ A^ε at hm
  change 2 ≤ A^ε at h₄
  have hS₀ : 0 < S i := by linarith
  have hA₁ : 1 ≤ A^ε := Real.one_le_rpow hA (by positivity)
  have hAS : A ≤ S i := div_le_self hS₀.le h₂
  have hy : 1 ≤ S i * A^ε := by nlinarith
  have hf : firstLength s K S ε i = ⌈S i * A^ε⌉₊ :=
    max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne')
  have hf₁ : S i * A^ε ≤ firstLength s K S ε i := by rw [hf]; exact Nat.le_ceil _
  have hf₂ : (firstLength s K S ε i : ℝ) ≤ 2 * (S i * A^ε) := by
    rw [hf]; linarith [Nat.ceil_lt_add_one (show 0 ≤ S i * A^ε by linarith)]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · push_cast
    exact hf₁.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hm')
  · push_cast
    have hAS' : A^ε ≤ S i ^ ε := Real.rpow_le_rpow (by linarith) hAS (by positivity)
    calc (m : ℝ) * firstLength s K S ε i ≤
          S i ^ ε * (2 * (S i * S i ^ ε)) := by
            refine mul_le_mul (hm.trans hAS') (hf₂.trans ?_) (Nat.cast_nonneg _) (by positivity)
            gcongr
      _ = 2 * (S i ^ (1 + 2 * ε)) := by
          rw [show 1 + 2 * ε = 1 + ε + ε by ring, Real.rpow_add hS₀,
            Real.rpow_add hS₀, Real.rpow_one]; ring
      _ ≤ S i ^ (ρ/11 - 2 * ε) * S i ^ (1 + 2 * ε) :=
          mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = _ := by rw [← Real.rpow_add hS₀]; congr 1; ring
  · push_cast
    have hA₀ : 0 < A := by linarith
    change _ ≤ S i * A^(3*ε)
    calc (m : ℝ) * firstLength s K S ε i ≤ A^ε * (2 * (S i * A^ε)) :=
          mul_le_mul hm hf₂ (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (S i * (A^ε * A^ε)) := by ring
      _ ≤ A^ε * (S i * (A^ε * A^ε)) := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = _ := by
        rw [show 3*ε = ε + ε + ε by ring, Real.rpow_add hA₀, Real.rpow_add hA₀]; ring

set_option maxHeartbeats 1000000 in
/-- **27.1(d).** -/
theorem exists_length (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) (hcase : CurvatureCase δ₀ s K) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₄ : ρ ≤ 1/4) (hsc : CurvatureScales s K (ShortWidth s δ₀ K) ρ) {ε : ℝ} (hε : 0 < ε)
    (hερ : ε ≤ ρ/40) (hcub : CubicEstimate s K (ShortWidth s δ₀ K) ε (ρ/11)) :
    ∃ (L : ℕ → ℕ) (C : ℝ), 0 < C ∧ (∀ i, 1 ≤ L i) ∧
      (∀ᶠ i in atTop, ClipRange s K (ShortWidth s δ₀ K) ε (ρ/11) i (L i)) ∧
      (∀ᶠ i in atTop, (L i : ℝ) ≤ ShortWidth s δ₀ K i * (ShortWidth s δ₀ K i /
        budgetTwo (Split.pure (s.params i) (K i)) (ShortWidth s δ₀ K i))^(3*ε)) ∧
      ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
        (L i : ℝ) * b.reject (s.family i) (L i) ≤ C * budgetTwo b (ShortWidth s δ₀ K i) := by
  let S := ShortWidth s δ₀ K
  let b i := Split.pure (s.params i) (K i)
  have hS : Tendsto S atTop atTop := hcase.1
  obtain ⟨F, hF, hstep⟩ := curvature_step hc₁ hδ h22 hset hcase hρ hρ₄ hsc hε hcub
  obtain ⟨_, C₀, _, hC₀, hclip⟩ := curvature_clip hc₁ hδ h22 hset hcase hρ hρ₄ hsc hε
  let p := ⌈1/ε⌉₊
  have hp : 1 ≤ ε * p := by
    have : 1/ε ≤ p := Nat.le_ceil _
    rw [div_le_iff₀ hε] at this; linarith
  have hp₁ : 1 ≤ p := Nat.ceil_pos.mpr (by positivity)
  let E := 4 * (3 * F + 330)
  have hE : 0 < E := by positivity
  let J := p + 8
  let q := max (1000 * J + 1) ⌈4 * E * 8^p⌉₊
  have hJ : 8 ≤ J := by omega
  have hq : 1000 * J < q := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqE : 4 * E * 8^p ≤ q := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let Q : ℝ := 8 * q
  have hQ : 1 < Q := by dsimp only [Q]; linarith
  let θ := 4 * E * q / (q : ℝ)^(J-1)
  have hθ : 0 ≤ θ := by positivity
  have hθQ : θ * Q^p ≤ 1 := by
    have e : θ * Q^p = 4 * E * 8^p * (q : ℝ)^(p+1) / (q : ℝ)^(J-1) := by
      dsimp only [θ, Q]; rw [mul_pow, pow_succ]; ring
    rw [e, div_le_one (by positivity)]
    calc _ ≤ (q : ℝ) * (q : ℝ)^(p+1) := mul_le_mul_of_nonneg_right hqE (by positivity)
      _ = (q : ℝ)^(p+2) := by ring
      _ ≤ _ := pow_le_pow_right₀ hq₁ (by omega)
  have hθ' : θ ≤ 1/2 := by
    have h₁ : 2 ≤ Q^p := by
      calc (2 : ℝ) ≤ Q := by dsimp only [Q]; linarith
        _ = Q^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hQ.le hp₁
    have := mul_le_mul_of_nonneg_left h₁ hθ
    linarith
  let x i (l : ℕ) := (l : ℝ) * (b i).reject (s.family i) l
  let L₀ := firstLength s K S ε
  have hL₀ (i : ℕ) : 1 ≤ L₀ i := le_max_left _ _
  have hrange := lengths_in_range hρ hε hερ hS hsc
  have hA₁ := (effective_width_top hρ hS hsc).eventually_ge_atTop 1
  have hR₀ : ∀ᶠ i in atTop, ClipRange s K S ε (ρ/11) i (L₀ i) := by
    filter_upwards [hrange, hA₁] with i h hA
    have := (h 1 (by simpa using Real.one_le_rpow hA hε.le) le_rfl).1
    rwa [one_mul] at this
  have huni : ∀ᶠ i in atTop, ∀ l, (1 ≤ l ∧ (ClipRange s K S ε (ρ/11) i l ∨
      ∀ l', 1 ≤ l' → ¬ ClipRange s K S ε (ρ/11) i l')) →
      x i (2 * (4 * q * l)) ≤ E * budgetTwo (b i) (S i) + θ * x i l := by
    refine eventually_uniform (fun i => ?_) fun L hL => ?_
    · by_cases h : ∃ l', 1 ≤ l' ∧ ClipRange s K S ε (ρ/11) i l'
      · obtain ⟨l, h₁, h₂⟩ := h
        exact ⟨l, h₁, Or.inl h₂⟩
      · push Not at h
        exact ⟨1, le_rfl, Or.inr h⟩
    · have hLR : ∀ᶠ i in atTop, ClipRange s K S ε (ρ/11) i (L i) := by
        filter_upwards [hR₀] with i h
        exact (hL i).2.resolve_right fun h' => h' _ (hL₀ i) h
      filter_upwards [(hstep J q hJ hq L (fun i => (hL i).1) hLR).2.1] with i ⟨_, h⟩
      have e₁ : x i (2 * (4 * q * L i)) = 2 * (((4 * q * L i : ℕ) : ℝ) *
          (b i).reject (s.family i) (2 * (4 * q * L i))) := by
        dsimp only [x]; push_cast; ring
      have e₂ : E * treeDelta (b i) (s.family i) J q (L i) = θ * x i (L i) := by
        dsimp only [treeDelta, θ, x]; push_cast; ring
      rw [e₁, ← e₂]
      calc _ ≤ 2 * (2 * ((3 * F + 330) * (budgetTwo (b i) (S i) +
              treeDelta (b i) (s.family i) J q (L i)))) := mul_le_mul_of_nonneg_left h two_pos.le
        _ = _ := by dsimp only [E]; ring
  let n i := stepCount ε (S i / budgetTwo (b i) (S i)) Q
  let ℓ i k := (8 * q)^k * L₀ i
  have hℓ : ∀ᶠ i in atTop, ∀ k ≤ n i, ClipRange s K S ε (ρ/11) i (ℓ i k) ∧
      (ℓ i k : ℝ) ≤ S i * (S i / budgetTwo (b i) (S i))^(3*ε) := by
    filter_upwards [hrange, hA₁] with i h hA k hk
    refine h _ ?_ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    push_cast
    exact (pow_le_pow_right₀ hQ.le hk).trans (stepCount_bounds hε hA hQ).1
  refine ⟨fun i => ℓ i (n i), 2 * E + C₀ * Q^p, by positivity, fun i => ?_, ?_, ?_, ?_⟩
  · exact (hL₀ i).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · exact hℓ.mono fun i h => (h _ le_rfl).1
  · exact hℓ.mono fun i h => (h _ le_rfl).2
  · filter_upwards [hℓ, huni, hsc, (hclip 1 le_rfl L₀ hR₀).2.2.2.2.1,
      (effective_width_top hρ hS hsc).eventually_ge_atTop 1] with i hℓ huni ⟨h₁, _, _, _, hB, _⟩ h₀ hA
    intro v
    have hB₀ : 0 < budgetTwo v (S i) := lt_of_lt_of_le one_pos hB
    refine iterated_rejection (x := fun k => x i (ℓ i k)) (S := S i) hB₀ ?_ hE.le hC₀.le hQ hε hp
      hθ hθ' hθQ ?_ fun k hk => ?_
    · exact (one_le_div hB₀).mp hA
    · change x i (ℓ i 0) ≤ C₀ * S i
      simp only [ℓ, pow_zero, one_mul]
      exact h₀
    · have := huni (ℓ i k) ⟨(hL₀ i).trans (Nat.le_mul_of_pos_left _ (by positivity)),
        Or.inl (hℓ k (le_of_lt hk)).1⟩
      have e : ℓ i (k+1) = 2 * (4 * q * ℓ i k) := by dsimp only [ℓ]; ring
      change x i (ℓ i (k+1)) ≤ _
      rw [e]; exact this

end WindowShort
