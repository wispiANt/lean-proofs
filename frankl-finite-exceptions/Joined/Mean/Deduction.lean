module

public import Joined.Mean.Setting

@[expose] public section

/-! The deduction of `Stmt_mean_full` and `Stmt_mean_marked` from one statement on the leaves,
`LeafStep`. The constants are chosen in the order C, δ, Q, sequence: `LeafStep` receives the
constants of (31.1), fixes its own constant and the bound for δ, then Q₀, and only then the
floor of the weights, the variance parameter d and the moment constant T₀, which may depend
on δ and Q because `tree_bound` accepts any such numbers before the sequence. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowMean

/-- Two certified goals whose convex combination has row average at least the mean of the
modified test plus the shift, up to `(A₂ δ + η) B`. -/
def LeafGoals {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
    {p : PrecisionScore a.n} {k : Constants} (t : Tree D X B p k) (T₀ target loss : ℝ) : Prop :=
  ∃ (goal₁ goal₂ : RowVertex → ℝ) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧
    t.Certified T₀ goal₁ ∧ t.Certified T₀ goal₂ ∧
    target ≤ (1 - u) * ((∑ i ∈ t.leaves, goal₁ i)/a.r) + u * ((∑ i ∈ t.leaves, goal₂ i)/a.r) + loss

/-- The statement on the leaves for one shift. -/
def LeafStep (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n)
    (shift : ℕ → ℕ → ℝ) : Prop :=
  ∀ H₁ C : ℝ, 0 ≤ H₁ → 1 ≤ C → ∃ A₂ δ₁ : ℝ, 0 < A₂ ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧
  ∀ δ, 0 < δ → δ < δ₁ → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q →
  ∃ β d T₀ : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ T₀ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C →
    ∃ D : Design b, D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
    ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩, t.Good →
      LeafGoals t T₀ (meanFactor b (p i) * (testMean b (s.family i) (p i) Q δ + shift Q i))
        ((A₂*δ + η)*(p i).budget b)

theorem mean_of_leaves {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    {shift : ℕ → ℕ → ℝ} (hl : LeafStep s K p shift) : MeanInequality s K p shift := by
  obtain ⟨A₁,H₁,C,hA₁,hH,hC,htree⟩ := tree_bound h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1
  obtain ⟨A₂,δ₁,hA₂,hδ₁,hδ₁',hl⟩ := hl H₁ C hH hC
  refine ⟨A₁+A₂,δ₁,by positivity,hδ₁,hδ₁',?_⟩
  intro δ hδ hδ'
  obtain ⟨Q₀,hl⟩ := hl δ hδ hδ'
  refine ⟨Q₀,?_⟩
  intro Q hQ hQ' he η hη
  obtain ⟨β,d,T₀,hβ,hβ',hT,hl⟩ := hl Q hQ hQ' he
  obtain ⟨C',-,hbud⟩ := budget_le_slope h
  filter_upwards [hl (η/2) (by positivity), hbud,
    htree Q β δ d T₀ (by omega) he hβ hβ' hδ (hδ'.trans_le hδ₁') hT (η/2) (by positivity)]
    with i hl hb ht b
  obtain ⟨X,hX,ht⟩ := ht
  obtain ⟨D,hD,hl⟩ := hl X hX
  obtain ⟨t,hg,ht⟩ := ht D hD
  obtain ⟨g₁,g₂,u,hu,hu',h₁,h₂,hle⟩ := hl t hg
  have e₁ := mul_le_mul_of_nonneg_left (ht g₁ h₁) (sub_nonneg.mpr hu')
  have e₂ := mul_le_mul_of_nonneg_left (ht g₂ h₂) hu
  refine hle.trans ((add_le_add_left (add_le_add e₁ e₂) _).trans ?_)
  have hB : 0 ≤ (p i).budget b := by linarith [hb.1]
  have hq : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have h₃ : 0 ≤ A₂/(δ^2*(Q:ℝ)^9)*(p i).budget b := by positivity
  have h₄ : 0 ≤ A₁*δ*(p i).budget b := by positivity
  rw [add_div]
  linarith only [h₃,h₄]

/-- Both statements of `Long/MeanBound.lean` from the two leaf statements. -/
theorem mean_statements {δ₀ : ℝ}
    (hfull : ∀ s K p, LongCounterexample δ₀ s K p →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ slopeCost s K p i) → ∀ ε : ℝ, 0 < ε → ε < 1 →
      LeafStep s K p fun Q i =>
        let b := Split.pure (s.params i) (K i)
        let z := rootOffset Q (s.params i).r
        rowMean b z (p i).coeff (fullInclusion b z
          fun x => 1 - fullTilt ε (signedCoeff b.m (p i).coeff x)))
    (hmark : ∀ s K p, LongCounterexample δ₀ s K p → Tendsto (slopeCost s K p) atTop (𝓝 0) →
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1/1000 → ∀ inside : Bool, LeafStep s K p fun Q i =>
        let b := Split.pure (s.params i) (K i)
        let z := rootOffset Q (s.params i).r
        rowMean b z (p i).coeff (markedInclusion b z ⌊ε₀ * (s.params i).r⌋₊ inside
          fun x => 1 + 1 / (p i).scale^2 * (if inside then (b.K : ℝ) else b.g) *
            adverse (signedCoeff b.m (p i).coeff x))) :
    Stmt_mean_full δ₀ ∧ Stmt_mean_marked δ₀ :=
  ⟨fun s K p h hc ε hε hε' => mean_of_leaves h (hfull s K p h hc ε hε hε'),
    fun s K p h hc ε₀ hε hε' inside => mean_of_leaves h (hmark s K p h hc ε₀ hε hε' inside)⟩

end WindowMean
