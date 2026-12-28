module

public import FixedProof.ThirdRange
public import FixedProof.Step.Main
public import FixedProof.Locate.Asymptotic

@[expose] public section

namespace Last

/-- A uniform conclusion at range-(III) cuts satisfying a restriction
on h times the squared transition width. -/
def RangeThreeCaseStep (r : ℕ) (ξ δ₀ ε : ℝ) (D : ℕ) (inCase : ℝ → Prop) : Prop :=
  ∃ T γ : ℝ, 0 < γ ∧
  ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
    T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
    |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
    Cut r x.n x.t x.u x.d m K x.h η x.F →
    inCase (x.h * (transition r m x.d K x.F δ₀ : ℝ) ^ 2) →
    StepAt r x.n m x.d K x.h x.F δ₀ ε D

/-- The first case of Proposition 64, uniform above any fixed positive
threshold on h times the squared transition width. -/
def RangeThreeNonvanishingStep (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∀ (ε : ℝ) (D : ℕ), 0 < ε → ∀ β : ℝ, 0 < β →
      RangeThreeCaseStep r ξ δ₀ ε D (fun H => β ≤ H)

/-- The second case of Proposition 64, uniform below a positive
threshold chosen after the target accuracy. -/
def RangeThreeVanishingStep (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∀ (ε : ℝ) (D : ℕ), 0 < ε →
      ∃ β : ℝ, 0 < β ∧ RangeThreeCaseStep r ξ δ₀ ε D (fun H => H ≤ β)

/-- The two scale cases yield the exact Step assertion used by
Proposition 37. The small-scale case chooses the splitting threshold
before the other case is invoked. -/
theorem range_three_step_of_cases {r a : ℕ} {C₁ : ℝ} (hr : 3 ≤ r)
    (large : RangeThreeNonvanishingStep r (1 / (16 * (a + 4))))
    (small : RangeThreeVanishingStep r (1 / (16 * (a + 4)))) :
    RangeThreeStep r a C₁ := by
  let ξ : ℝ := 1 / (16 * (a + 4))
  have ξ0 : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨Tw, _, wide⟩ := Locate.pow64_of_log ξ0
  obtain ⟨δL, δL0, big⟩ := large
  obtain ⟨δS, δS0, tiny⟩ := small
  refine ⟨min δL δS, lt_min δL0 δS0, ?_⟩
  intro δ₀ δ00 δbd ε D ε0
  obtain ⟨β, β0, Ts, γs, γs0, Ps⟩ := tiny δ₀ δ00 (δbd.trans (min_le_right _ _)) ε D ε0
  obtain ⟨Tl, γl, γl0, Pl⟩ := big δ₀ δ00 (δbd.trans (min_le_left _ _)) ε D ε0 β β0
  let T : ℕ := ⌈max Tw (max Ts Tl)⌉₊
  refine ⟨min γs γl, lt_min γs0 γl0, T, ?_⟩
  intro x ht _ hlog m₀ K₁ η₀ _ m K η hη cut _ _
  have Tx : max Tw (max Ts Tl) ≤ (x.t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have ht1 := x.t_real
  have wide' : (x.t : ℝ) ^ 64 ≤ x.w := wide x.t x.w ((le_max_left _ _).trans Tx) x.w_pos hlog.le
  have tx : (x.t : ℝ) ≤ x.w := by
    have h := pow_le_pow_right₀ ht1 (show (1 : ℕ) ≤ 64 by norm_num)
    exact (by simpa only [pow_one] using h.trans wide')
  obtain ⟨K₀, w₁, w₂, hn⟩ := first_width hr x.toData tx
  have hw : |(x.m K₀ : ℝ) - x.w| ≤ r := abs_le.mpr ⟨by linarith only [w₂], by
    linarith only [w₁, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]⟩
  rcases le_total (x.h * (transition r m x.d K x.F δ₀ : ℝ) ^ 2) β with b | b
  · exact Ps x K₀ m K η ((le_max_left _ _).trans ((le_max_right _ _).trans Tx)) hlog.le
      hw hn (hη.trans (min_le_left _ _)) cut b
  · exact Pl x K₀ m K η ((le_max_right _ _).trans ((le_max_right _ _).trans Tx)) hlog.le
      hw hn (hη.trans (min_le_right _ _)) cut b

end Last

