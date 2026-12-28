module

public import Joined.ClippedCutoff
public import Joined.Short.Marginal

@[expose] public section

/-! The modified test of §30, its cutoff, and the deterministic comparison
of the cutoff with the central score. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a}

/-- The modified test at offset `i`, with thresholds `hi = δ P` and `lo = ε P`. -/
def modifiedPass (b : Split a) (q : PrecisionScore a.n) (D : Family a.n) (hi lo : ℝ)
    (M L : ℕ) (i : ℤ) (X : Row a.n) : Prop :=
  i ≤ -(M : ℤ) ∨ (i ≤ L ∧ (hi ≤ q.residual b X ∨ (X ∈ D ∧ -lo ≤ q.residual b X)))

/-- The cutoff of the modified test along a chain. -/
noncomputable def modifiedCutoff (b : Split a) (q : PrecisionScore a.n) (D : Family a.n)
    (hi lo : ℝ) (M L : ℕ) (o : ChainOrders b) : ℤ :=
  clippedCutoff (-(M : ℤ)) L fun j => modifiedPass b q D hi lo M L j ((chainOfOrders o).row j)

variable {q : PrecisionScore a.n} {D : Family a.n} {hi lo : ℝ} {M L : ℕ}

theorem modifiedCutoff_bounds (o : ChainOrders b) :
    -(M : ℤ) ≤ modifiedCutoff b q D hi lo M L o ∧ modifiedCutoff b q D hi lo M L o ≤ L :=
  clippedCutoff_bounds _ _ (by omega) _

theorem residual_antitone (hm : b.m ≤ a.n) {C : ℝ} (hq : StepBounds b q C) (o : ChainOrders b)
    {i j : ℤ} (hij : i ≤ j) (hi : Feasible b i) (hj : Feasible b j) :
    q.residual b ((chainOfOrders o).row j) ≤ q.residual b ((chainOfOrders o).row i) := by
  obtain ⟨l, rfl⟩ := Int.le.dest hij
  exact (residual_between hm hq o l hi hj).1

/-- The modified test is nested along every chain. -/
theorem modifiedPass_nested (hm : b.m ≤ a.n) (hD : Shifted D) {C : ℝ} (hq : StepBounds b q C)
    (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j) (o : ChainOrders b) {i j : ℤ}
    (hi₀ : -(M : ℤ) < i) (hij : i ≤ j) (hj : j ≤ L)
    (h : modifiedPass b q D hi lo M L j ((chainOfOrders o).row j)) :
    modifiedPass b q D hi lo M L i ((chainOfOrders o).row i) := by
  have hfi := hfeas i hi₀.le (hij.trans hj)
  have hfj := hfeas j (by omega) hj
  have hr := residual_antitone hm hq o hij hfi hfj
  rcases h with h | ⟨_, h | ⟨hX, h⟩⟩
  · omega
  · exact Or.inr ⟨hij.trans hj, Or.inl (h.trans hr)⟩
  · exact Or.inr ⟨hij.trans hj, Or.inr ⟨chain_accept_down hm hD o hij hfi hfj hX, h.trans hr⟩⟩

theorem le_modifiedCutoff_iff (hm : b.m ≤ a.n) (hD : Shifted D) {C : ℝ}
    (hq : StepBounds b q C) (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j)
    (o : ChainOrders b) {j : ℤ} (hj₀ : -(M : ℤ) < j) (hj : j ≤ L) :
    j ≤ modifiedCutoff b q D hi lo M L o ↔
      modifiedPass b q D hi lo M L j ((chainOfOrders o).row j) :=
  clippedCutoff_survival _ _ _ _ hj₀ hj fun _ hk hjk hp =>
    modifiedPass_nested hm hD hq hfeas o hj₀ hjk (mem_Ioc.mp hk).2 hp

/-- Central score of a chain. -/
noncomputable def centralScore (q : PrecisionScore a.n) (o : ChainOrders b) : ℝ :=
  score q.coeff ((chainOfOrders o).row 0)

/-- The scores of the chain rows in the clip stay within `R` of the central score. -/
def ScoreClose (q : PrecisionScore a.n) (M L : ℕ) (R : ℝ) (o : ChainOrders b) : Prop :=
  ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L →
    |score q.coeff ((chainOfOrders o).row j) - centralScore q o| ≤ R

theorem residual_of_close (hm : b.m ≤ a.n) {R : ℝ} {o : ChainOrders b}
    (h : ScoreClose q M L R o) {j : ℤ} (hj : Feasible b j) (h₀ : -(M : ℤ) ≤ j) (h₁ : j ≤ L) :
    |q.residual b ((chainOfOrders o).row j) - (centralScore q o - j + q.intercept)| ≤ R := by
  have := h j h₀ h₁
  unfold PrecisionScore.residual
  rw [chain_offset hm o hj]
  convert this using 2
  ring

/-- Lower bound for the cutoff: every rank below `Z₀ + h₀ - δP - R` passes. -/
theorem modifiedCutoff_lower (hm : b.m ≤ a.n) (hD : Shifted D) {C : ℝ}
    (hq : StepBounds b q C) (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j)
    {R : ℝ} {o : ChainOrders b} (hc : ScoreClose q M L R o)
    (hL : centralScore q o + q.intercept - hi - R ≤ L) :
    centralScore q o + q.intercept - hi - R - 1 ≤ modifiedCutoff b q D hi lo M L o := by
  let z := centralScore q o + q.intercept - hi - R
  let j := ⌊z⌋
  have hj₁ : (j : ℝ) ≤ z := Int.floor_le z
  have hj₂ : z < j + 1 := Int.lt_floor_add_one z
  change z - 1 ≤ _
  by_cases h : -(M : ℤ) < j
  · have hjL : j ≤ L := by exact_mod_cast hj₁.trans hL
    have hr := abs_le.mp (residual_of_close hm hc (hfeas j h.le hjL) h.le hjL)
    have hp : j ≤ modifiedCutoff b q D hi lo M L o :=
      (le_modifiedCutoff_iff hm hD hq hfeas o h hjL).mpr
        (Or.inr ⟨hjL, Or.inl (by dsimp only [z] at hj₁; linarith [hr.1])⟩)
    have : (j : ℝ) ≤ modifiedCutoff b q D hi lo M L o := by exact_mod_cast hp
    linarith
  · have h' : (j : ℝ) ≤ -(M : ℝ) := by exact_mod_cast not_lt.mp h
    have hb : (-(M : ℝ)) ≤ modifiedCutoff b q D hi lo M L o := by
      exact_mod_cast (modifiedCutoff_bounds (q := q) (D := D) (hi := hi) (lo := lo) (L := L) o).1
    linarith

/-- Upper bound for the cutoff: no rank above `Z₀ + h₀ + εP + R` passes. -/
theorem modifiedCutoff_upper (hm : b.m ≤ a.n) (hD : Shifted D) {C : ℝ}
    (hq : StepBounds b q C) (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j)
    (hlo : -lo ≤ hi) {R : ℝ} {o : ChainOrders b} (hc : ScoreClose q M L R o)
    (hM : -(M : ℝ) ≤ centralScore q o + q.intercept + lo + R) :
    modifiedCutoff b q D hi lo M L o ≤ centralScore q o + q.intercept + lo + R := by
  let T := modifiedCutoff b q D hi lo M L o
  obtain ⟨h₀, h₁⟩ := modifiedCutoff_bounds (q := q) (D := D) (hi := hi) (lo := lo) (M := M)
    (L := L) o
  change (T : ℝ) ≤ _
  by_cases h : -(M : ℤ) < T
  · have hp := (le_modifiedCutoff_iff hm hD hq hfeas o h h₁).mp le_rfl
    have hr := abs_le.mp (residual_of_close hm hc (hfeas T h.le h₁) h.le h₁)
    rcases hp with hp | ⟨_, hp | ⟨_, hp⟩⟩
    · change T ≤ _ at hp
      omega
    · linarith [hr.2]
    · linarith [hr.2]
  · have h' : (T : ℝ) ≤ -(M : ℝ) := by exact_mod_cast not_lt.mp h
    linarith

/-- If the cutoff exceeds the predicted value, all intermediate ranks are
accepted rows with negative residual: discrepancies of (20.1). -/
theorem discrepancy_above (hm : b.m ≤ a.n) (hD : Shifted D) {C : ℝ} (hq : StepBounds b q C)
    (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j) {R : ℝ} {o : ChainOrders b}
    (hc : ScoreClose q M L R o) {i : ℤ} (hi₀ : -(M : ℤ) < i)
    (hT : i ≤ modifiedCutoff b q D hi lo M L o) (hh : 0 ≤ hi)
    (hneg : centralScore q o - i + q.intercept + R < 0) :
    (chainOfOrders o).row i ∈ D ∧ -lo ≤ q.residual b ((chainOfOrders o).row i) := by
  have h₁ := hT.trans (modifiedCutoff_bounds (q := q) (D := D) (hi := hi) (lo := lo) (M := M)
    (L := L) o).2
  have hr := abs_le.mp (residual_of_close hm hc (hfeas i hi₀.le h₁) hi₀.le h₁)
  rcases (le_modifiedCutoff_iff hm hD hq hfeas o hi₀ h₁).mp hT with hp | ⟨_, hp | hp⟩
  · omega
  · linarith [hr.2]
  · exact hp

/-- If the cutoff falls below the predicted value, all intermediate ranks
are rejected rows with positive residual less than `hi`. -/
theorem discrepancy_below (hm : b.m ≤ a.n) (hD : Shifted D) {C : ℝ} (hq : StepBounds b q C)
    (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j) {R : ℝ} {o : ChainOrders b}
    (hc : ScoreClose q M L R o) {i : ℤ} (hi₀ : -(M : ℤ) < i) (hi₁ : i ≤ L)
    (hT : modifiedCutoff b q D hi lo M L o < i) (hl : 0 ≤ lo)
    (hpos : 0 ≤ centralScore q o - i + q.intercept - R) :
    (chainOfOrders o).row i ∉ D ∧ q.residual b ((chainOfOrders o).row i) < hi := by
  have hr := abs_le.mp (residual_of_close hm hc (hfeas i hi₀.le hi₁) hi₀.le hi₁)
  have hn := mt (le_modifiedCutoff_iff (hi := hi) (lo := lo) hm hD hq hfeas o hi₀ hi₁).mpr
    (not_le.mpr hT)
  unfold modifiedPass at hn
  push Not at hn
  obtain ⟨h₁, h₂⟩ := hn.2 hi₁
  exact ⟨fun hX => absurd (h₂ hX) (by linarith [hr.1]), h₁⟩

end WindowShort
