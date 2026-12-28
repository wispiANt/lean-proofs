module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Joined.Long.MarkedRounding
public import Joined.Short.LowerBound

@[expose] public section

open Finset Filter Window WindowRanks WindowShort
open scoped Topology

namespace WindowLong

/-- φ(x) = exp(-c x²/2). -/
noncomputable def gauss (c x : ℝ) : ℝ := Real.exp (-(c * x^2) / 2)

/-- ψ(x), the integral of φ from 0 to x. -/
noncomputable def gaussPrim (c x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, gauss c s

/-- P · E ψ(T/P), with T the cutoff of the modified test of §30 for the
parameters δ and Q, on a uniform chain. -/
noncomputable def testMean {a : Parameters} (b : Split a) (D : Family a.n)
    (q : PrecisionScore a.n) (Q : ℕ) (δ : ℝ) : ℝ :=
  b.P * expectation (univ : Finset (ChainOrders b)) fun o =>
    gaussPrim b.cStar ((recoveryCutoff b q D Q δ o : ℤ) / b.P)

/-- The factor b_* = √(1 + c_* v₀) with v₀ = (1 - 1/r) S²/K. -/
noncomputable def meanFactor {a : Parameters} (b : Split a) (q : PrecisionScore a.n) : ℝ :=
  Real.sqrt (1 + b.cStar * ((1 - 1 / a.r) * q.scale^2 / b.K))

/-- z₀ = ⌊J r / Q⌋ + 1 with J = 12. -/
def rootOffset (Q r : ℕ) : ℕ := 12 * r / Q + 1

/-- The bound (33.2) without its nonnegative gain term for one shift: the
constant is chosen before δ, the tree parameter and the sequence limit. The
right side is E_* + O(δB) + o(B), with E_* as in (31.1) and B the budget of (20.1). -/
def MeanInequality (s : Sequence) (K : ℕ → ℕ) (q : (i : ℕ) → PrecisionScore (s.params i).n)
    (shift : ℕ → ℕ → ℝ) : Prop :=
  ∃ C δ₁ : ℝ, 0 < C ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      meanFactor b (q i) * (testMean b (s.family i) (q i) Q δ + shift Q i) ≤
        (C / (δ^2 * (Q : ℝ)^9) + C * δ + η) * (q i).budget b + 12 / Q

/-- (33.2) for the full tilt in the case αS² ≥ c. -/
def Stmt_mean_full (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ slopeCost s K q i) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → MeanInequality s K q fun Q i =>
      let b := Split.pure (s.params i) (K i)
      let z := rootOffset Q (s.params i).r
      rowMean b z (q i).coeff (fullInclusion b z
        fun x => 1 - fullTilt ε (signedCoeff b.m (q i).coeff x))

/-- (33.2) for the marked tilt of either part in the case αS² → 0. -/
def Stmt_mean_marked (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q → Tendsto (slopeCost s K q) atTop (𝓝 0) →
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1/1000 → ∀ inside : Bool, MeanInequality s K q fun Q i =>
      let b := Split.pure (s.params i) (K i)
      let z := rootOffset Q (s.params i).r
      rowMean b z (q i).coeff (markedInclusion b z ⌊ε₀ * (s.params i).r⌋₊ inside
        fun x => 1 + 1 / (q i).scale^2 * (if inside then (b.K : ℝ) else b.g) *
          adverse (signedCoeff b.m (q i).coeff x))

theorem rootOffset_le {η : ℝ} {Q r : ℕ} (hQ : 0 < Q) (hr : 0 < r)
    (h₁ : 12 / (Q : ℝ) ≤ η / 2) (h₂ : 1 ≤ η / 2 * r) : (rootOffset Q r : ℝ) ≤ η * r := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have h : ((12 * r / Q : ℕ) : ℝ) ≤ ((12 * r : ℕ) : ℝ) / Q := Nat.cast_div_le
  unfold rootOffset
  push_cast at h ⊢
  have h3 := mul_le_mul_of_nonneg_right h₁ hrr.le
  have e : 12 / (Q : ℝ) * r = 12 * r / Q := by ring
  rw [e] at h3
  linarith

theorem gaussPrim_eq_psi (c x : ℝ) : gaussPrim c x = psi c x := by
  unfold gaussPrim psi gauss
  simp only [neg_div, one_add_one_eq_two]

/-- Lemma 30.2 for the sequences considered here. -/
theorem test_mean_lower {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q)
    {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/20) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, -slopeCost s K q i -
        η * (q i).budget (Split.pure (s.params i) (K i)) ≤
      testMean (Split.pure (s.params i) (K i)) (s.family i) (q i) Q δ := by
  filter_upwards [lemma_30_2 h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
    hQ hδ hδ' η hη] with i hi
  unfold testMean slopeCost
  simp only [gaussPrim_eq_psi]
  exact hi

/-- The budget `1 + λ S²/K` is of order `1 + α S²`. -/
theorem budget_le_slope {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop,
      1 ≤ (q i).budget (Split.pure (s.params i) (K i)) ∧
      (q i).budget (Split.pure (s.params i) (K i)) ≤ C * (1 + slopeCost s K q i) := by
  obtain ⟨c, C', hc, -, hComp⟩ := location_rank_comparison h.1 h.2.2.1 h.2.2.2.2.1
  obtain ⟨C₁, -, hF⟩ := long_facts h
  refine ⟨max 1 (2 / c), le_max_left _ _, ?_⟩
  filter_upwards [hComp, hF 1 one_pos] with i hComp hF
  obtain ⟨hW, hW', -, hα, hα', -, -⟩ := hComp
  set a := s.params i
  set b := Split.pure a (K i)
  have hK : (0 : ℝ) < K i := by linarith [hF.K_pos]
  have hS := sq_nonneg (q i).scale
  have hαpos := hF.alpha_pos
  have hlam0 : 0 ≤ a.lam := by unfold Parameters.lam; positivity
  have hθ : 0 < a.ϑ := by
    by_contra hn
    push Not at hn
    have : a.W ≤ 0 := div_nonpos_of_nonneg_of_nonpos hlam0 hn
    linarith
  have hlam : a.lam = a.W * a.ϑ := by
    unfold Parameters.W; field_simp
  have hkey : a.lam / K i ≤ 2 / c * b.α := by
    rw [div_le_iff₀ hK, hlam]
    have h1 : a.W ≤ K i / c := by rw [le_div_iff₀ hc]; linarith
    have h2 : a.ϑ ≤ 2 * b.α := by linarith
    calc a.W * a.ϑ ≤ K i / c * (2 * b.α) := by gcongr
      _ = _ := by ring
  have hbud : (q i).budget b = 1 + a.lam / K i * (q i).scale^2 := by
    change 1 + a.lam * (q i).scale^2 / (K i : ℝ) = _
    ring
  have hsl : slopeCost s K q i = b.α * (q i).scale^2 := rfl
  rw [hbud, hsl]
  constructor
  · have : 0 ≤ a.lam / K i * (q i).scale^2 := by positivity
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hkey hS
    have h2 : 0 ≤ b.α * (q i).scale^2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_max_right 1 (2 / c)) h2
    have h4 := le_max_left 1 (2 / c)
    linarith

/-- The deduction of Proposition 33.3 from (33.2) and 30.2. -/
theorem shift_bound {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q)
    {shift : ℕ → ℕ → ℝ} (hM : MeanInequality s K q shift) (η : ℝ) (hη : 0 < η) :
    ∃ Q : ℕ, ∀ᶠ i in atTop, (rootOffset Q (s.params i).r : ℝ) ≤ η * (s.params i).r ∧
      shift Q i ≤ slopeCost s K q i + η * (1 + slopeCost s K q i) := by
  obtain ⟨C, δ₁, hC, hδ₁, hδ₁', hM⟩ := hM
  obtain ⟨C₀, hC₀, hbud⟩ := budget_le_slope h
  have hC₀' : 0 < C₀ := by linarith
  set ζ := η / (5 * C₀) with hζdef
  have hζ : 0 < ζ := by positivity
  have hηζ : 5 * ζ * C₀ = η := by rw [hζdef]; field_simp
  have hζη : 5 * ζ ≤ η := by
    rw [← hηζ]; exact le_mul_of_one_le_right (by positivity) hC₀
  set δ := min (δ₁ / 2) (ζ / C) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ' : δ < δ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hCδ : C * δ ≤ ζ := by
    have := mul_le_mul_of_nonneg_left (min_le_right (δ₁ / 2) (ζ / C)) hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  obtain ⟨Q₀, hM⟩ := hM δ hδ hδ'
  set R := max (12 / ζ) (C / (δ^2 * ζ))
  obtain ⟨N, hN⟩ := exists_nat_ge R
  set Q := 2 * (Q₀ + N + 12001) with hQdef
  have hQ₀ : Q₀ ≤ Q := by omega
  have hQ₁ : 12000 < Q := by omega
  have hQe : Even Q := even_two_mul _
  have hQN : (N : ℝ) ≤ Q := by exact_mod_cast (show N ≤ Q by omega)
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ12 : 12 / (Q : ℝ) ≤ ζ := by
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hζ).mp ((le_max_left _ _).trans (hN.trans hQN))
    linarith
  have hQC : C / (δ^2 * (Q : ℝ)^9) ≤ ζ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < δ^2 * ζ)).mp
      ((le_max_right _ _).trans (hN.trans hQN))
    have h2 : (Q : ℝ) ≤ (Q : ℝ)^9 := le_self_pow₀ hQr (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ δ^2 * ζ)
    linarith
  refine ⟨Q, ?_⟩
  obtain ⟨C', -, hF⟩ := long_facts h
  have hrT : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.1.2.1
  filter_upwards [hM Q hQ₀ hQ₁ hQe ζ hζ, hbud, test_mean_lower h (by omega : 0 < Q) hδ (by linarith) ζ hζ,
    hF 1 one_pos, hrT.eventually_ge_atTop (max 1 (2 / η))] with i hM hbud h30 hF hr
  have hrpos : 0 < (s.params i).r := by exact_mod_cast hF.r_pos
  have hr1 : (1 : ℝ) ≤ (s.params i).r := (le_max_left _ _).trans hr
  refine ⟨rootOffset_le (by omega) hrpos (by linarith) ?_, ?_⟩
  · have := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hr)
    linarith
  have hsl : 0 ≤ slopeCost s K q i := mul_nonneg hF.alpha_pos.le (sq_nonneg _)
  set b := Split.pure (s.params i) (K i)
  obtain ⟨hB1, hB⟩ := hbud
  have hfac : 1 ≤ meanFactor b (q i) := by
    unfold meanFactor
    rw [Real.one_le_sqrt]
    have h1 : 0 ≤ 1 - 1 / ((s.params i).r : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hr1
    have h2 : 0 ≤ b.cStar := by
      unfold Split.cStar
      exact div_nonneg (by positivity) h1
    have : 0 ≤ b.cStar * ((1 - 1 / ((s.params i).r : ℝ)) * (q i).scale^2 / b.K) := by positivity
    linarith
  have hup : meanFactor b (q i) * (testMean b (s.family i) (q i) Q δ + shift Q i) ≤
      4 * ζ * (q i).budget b := by
    refine hM.trans ?_
    have h1 : (C / (δ^2 * (Q : ℝ)^9) + C * δ + ζ) * (q i).budget b ≤
        (3 * ζ) * (q i).budget b := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : ζ ≤ ζ * (q i).budget b := le_mul_of_one_le_right hζ.le hB1
    linarith
  have hsum : testMean b (s.family i) (q i) Q δ + shift Q i ≤ 4 * ζ * (q i).budget b := by
    by_contra hn
    push Not at hn
    have h0 : 0 < testMean b (s.family i) (q i) Q δ + shift Q i :=
      lt_of_le_of_lt (by positivity) hn
    have := le_mul_of_one_le_left h0.le hfac
    linarith
  have h30' : -slopeCost s K q i - ζ * (q i).budget b ≤
      testMean b (s.family i) (q i) Q δ := h30
  have h6 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 5 * ζ)
  have h7 : 5 * ζ * (C₀ * (1 + slopeCost s K q i)) = η * (1 + slopeCost s K q i) := by
    rw [← hηζ]; ring
  linarith

theorem full_of_mean {δ₀ : ℝ} (hM : Stmt_mean_full δ₀) :
    Stmt_33_3_full δ₀ := by
  intro s K q h hc ε hε hε' η hη
  obtain ⟨Q, hQ⟩ := shift_bound h (hM s K q h hc ε hε hε') η hη
  exact ⟨fun i => rootOffset Q (s.params i).r, hQ⟩

theorem marked_of_mean {δ₀ : ℝ} (hM : Stmt_mean_marked δ₀) :
    Stmt_33_3_marked δ₀ := by
  intro s K q h hc ε₀ hε hε' inside η hη
  obtain ⟨Q, hQ⟩ := shift_bound h (hM s K q h hc ε₀ hε hε' inside) η hη
  exact ⟨fun i => rootOffset Q (s.params i).r, hQ⟩

/-- Theorem X2 from the mean bound (33.2) at the two tilts and Lemma 33.5. -/
theorem long_transition {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20)
    (hfull : Stmt_mean_full δ₀) (hmark : Stmt_mean_marked δ₀) (h5 : Stmt_33_5 δ₀) :
    Stmt_X2 δ₀ :=
  X2_of_mean_bounds hδ hδ' (full_of_mean hfull) (marked_of_mean hmark) h5

end WindowLong
