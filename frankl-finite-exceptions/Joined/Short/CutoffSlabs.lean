module

public import Joined.ClippedCutoff
public import Joined.Short.Marginal
public import Joined.Short.RowMoments
public import Joined.Short.SlabNegligible

@[expose] public section

/-! The display (28.1): a cutoff with an additive approximation whose coefficients round
to `0`, `±1` in mean square is described near the cut by two end slabs. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

/-- The clipped cutoff of a family along a chain. -/
noncomputable def familyCutoff {a : Parameters} (b : Split a) (D : Family a.n) (M L : ℕ)
    (o : ChainOrders b) : ℤ :=
  clippedCutoff (-(M : ℤ)) L fun j => (chainOfOrders o).row j ∈ D

/-- The additive approximation of the cutoff `T` in Summary 27.2, with the monotone
coefficients of 24.1. -/
structure LinearCutoff (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L : ℕ → ℕ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) : Prop where
  clip : ∀ᶠ i in atTop, L i ≤ M i ∧ M i ≤ K i ∧ M i ≤ (Split.pure (s.params i) (K i)).g
  wide : ∀ B : ℝ, ∀ᶠ i in atTop, B * S i < L i
  centred : ∀ᶠ i in atTop, CenteredOnParts (Split.pure (s.params i) (K i)) (c i)
  mono : ∀ᶠ i in atTop, ∀ x y : Fin (s.params i).n, x ≤ y →
    (x.val < (Split.pure (s.params i) (K i)).m ↔ y.val < (Split.pure (s.params i) (K i)).m) →
    c i x ≤ c i y
  square : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∑ x, (c i x)^2 ≤ C * (s.params i).r * (S i)^2
  mean : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |μ i| ≤ ε * S i
  residual : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) - μ i -
        score (c i) ((chainOfOrders o).row 0))^2) ≤ ε * (S i)^2

/-- The rounded coefficient: `1` on large inside labels, `-1` on small outside ones. -/
noncomputable def roundedCoeff {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) : ℝ :=
  if x.val < m then (if 1 / (1 + 1) < c x then 1 else 0) else (if c x < -(1 / (1 + 1)) then -1 else 0)

/-- The two slabs. -/
noncomputable def insideSlab {n : ℕ} (m : ℕ) (c : Fin n → ℝ) : Row n :=
  univ.filter fun x => x.val < m ∧ 1 / 2 < c x

noncomputable def outsideSlab {n : ℕ} (m : ℕ) (c : Fin n → ℝ) : Row n :=
  univ.filter fun x => ¬ x.val < m ∧ c x < -(1 / 2)

theorem score_rounded {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (X : Row n) :
    score (roundedCoeff m c) X =
      ((X ∩ insideSlab m c).card : ℝ) - (X ∩ outsideSlab m c).card := by
  have h (x : Fin n) : roundedCoeff m c x = (if x ∈ insideSlab m c then (1 : ℝ) else 0) -
      if x ∈ outsideSlab m c then 1 else 0 := by
    unfold roundedCoeff insideSlab outsideSlab
    rw [one_add_one_eq_two]
    simp only [mem_filter, mem_univ, true_and]
    by_cases h₁ : x.val < m <;> by_cases h₂ : 1 / 2 < c x <;> by_cases h₃ : c x < -(1 / 2) <;>
      simp only [h₁, h₂, h₃, if_true, if_false, not_true, not_false_iff, true_and, false_and,
        and_true, and_false] <;> norm_num
  unfold score
  simp only [h, sum_sub_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]

/-- An upward closed part of an initial segment is a final segment of it. -/
theorem insideSlab_segment {n m : ℕ} {c : Fin n → ℝ}
    (h : ∀ x y : Fin n, x ≤ y → (x.val < m ↔ y.val < m) → c x ≤ c y) :
    ∃ p : ℕ, insideSlab m c = initialSegment n m \ initialSegment n p := by
  classical
  by_cases hne : (insideSlab m c).Nonempty
  · let x₀ := (insideSlab m c).min' hne
    have hx₀ := (mem_filter.mp ((insideSlab m c).min'_mem hne)).2
    refine ⟨x₀.val, ?_⟩
    ext y
    simp only [Finset.mem_sdiff, initialSegment, mem_filter, mem_univ, true_and]
    constructor
    · intro hy
      have h₁ := (insideSlab m c).min'_le y hy
      exact ⟨(mem_filter.mp hy).2.1, not_lt.mpr h₁⟩
    · rintro ⟨h₁, h₂⟩
      refine mem_filter.mpr ⟨mem_univ _, h₁, hx₀.2.trans_le (h _ y (not_lt.mp h₂) ?_)⟩
      exact ⟨fun _ => h₁, fun _ => hx₀.1⟩
  · refine ⟨m, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact (Finset.sdiff_self _).symm

theorem outsideSlab_segment {n m : ℕ} {c : Fin n → ℝ}
    (h : ∀ x y : Fin n, x ≤ y → (x.val < m ↔ y.val < m) → c x ≤ c y) :
    ∃ p : ℕ, outsideSlab m c = initialSegment n p \ initialSegment n m := by
  classical
  by_cases hne : (outsideSlab m c).Nonempty
  · let x₀ := (outsideSlab m c).max' hne
    have hx₀ := (mem_filter.mp ((outsideSlab m c).max'_mem hne)).2
    refine ⟨x₀.val + 1, ?_⟩
    ext y
    simp only [Finset.mem_sdiff, initialSegment, mem_filter, mem_univ, true_and]
    constructor
    · intro hy
      have h₁ : y.val ≤ x₀.val := (outsideSlab m c).le_max' y hy
      exact ⟨Nat.lt_succ_of_le h₁, (mem_filter.mp hy).2.1⟩
    · rintro ⟨h₁, h₂⟩
      refine mem_filter.mpr ⟨mem_univ _, h₂,
        (h y _ (Nat.le_of_lt_succ h₁) ?_).trans_lt hx₀.2⟩
      exact ⟨fun hh => absurd hh h₂, fun hh => absurd hh hx₀.1⟩
  · refine ⟨m, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact (Finset.sdiff_self _).symm

/-- The slabs have total length at most four times the square sum. -/
theorem slab_card_le {n m : ℕ} (c : Fin n → ℝ) :
    ((insideSlab m c).card : ℝ) + (outsideSlab m c).card ≤ 4 * ∑ x, (c x)^2 := by
  classical
  have hd : Disjoint (insideSlab m c) (outsideSlab m c) :=
    disjoint_left.mpr fun x h₁ h₂ => (mem_filter.mp h₂).2.1 (mem_filter.mp h₁).2.1
  rw [← Nat.cast_add, ← card_union_of_disjoint hd]
  calc
    _ = ∑ _x ∈ insideSlab m c ∪ outsideSlab m c, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ insideSlab m c ∪ outsideSlab m c, 4 * (c x)^2 := by
      refine sum_le_sum fun x hx => ?_
      rcases mem_union.mp hx with h | h
      · have := (mem_filter.mp h).2.2; nlinarith
      · have := (mem_filter.mp h).2.2; nlinarith
    _ ≤ ∑ x, 4 * (c x)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => by positivity
    _ = _ := (mul_sum _ _ _).symm

theorem familyCutoff_bounds {a : Parameters} {b : Split a} {D : Family a.n} {M L : ℕ}
    (o : ChainOrders b) :
    -(M : ℤ) ≤ familyCutoff b D M L o ∧ familyCutoff b D M L o ≤ L :=
  clippedCutoff_bounds _ _ (by omega) _

theorem le_familyCutoff_iff {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) {D : Family a.n}
    (hD : Shifted D) {M L : ℕ} (hfeas : ∀ j : ℤ, -(M : ℤ) ≤ j → j ≤ L → Feasible b j)
    (o : ChainOrders b) {j : ℤ} (hj₀ : -(M : ℤ) < j) (hj : j ≤ L) :
    j ≤ familyCutoff b D M L o ↔ (chainOfOrders o).row j ∈ D :=
  clippedCutoff_survival _ _ _ _ hj₀ hj fun _ _ hjk hp =>
    chain_accept_down hm hD o hjk (hfeas _ hj₀.le hj) (hfeas _ (by
      have := (mem_Ioc.mp ‹_›).1; omega) (mem_Ioc.mp ‹_›).2) hp

/-- Chebyshev for three errors and a small constant. -/
theorem three_error_density {Ω : Type*} (A : Finset Ω) {X Y Z W : Ω → ℝ} {m R e : ℝ}
    (hR : 0 < R) (hW : ∀ x, W x = X x + m + Y x + Z x) (hm : |m| ≤ R / 4)
    (hX : expectation A (fun x => (X x)^2) ≤ e) (hY : expectation A (fun x => (Y x)^2) ≤ e)
    (hZ : expectation A (fun x => (Z x)^2) ≤ e) :
    density A (fun x => R ≤ |W x|) ≤ 48 * e / R^2 := by
  classical
  have h (x : Ω) : (if R ≤ |W x| then (1 : ℝ) else 0) ≤
      16 / R^2 * ((X x)^2 + ((Y x)^2 + (Z x)^2)) := by
    split_ifs with hx
    · have h₁ : 3 / 4 * R ≤ |X x| + |Y x| + |Z x| := by
        have h₂ : |W x| ≤ |X x| + |m| + |Y x| + |Z x| := by
          rw [hW]
          refine (abs_add_le _ _).trans ?_
          refine add_le_add_left ((abs_add_le _ _).trans ?_) _
          exact add_le_add_left (abs_add_le _ _) _
        linarith
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      rw [← sq_abs (X x), ← sq_abs (Y x), ← sq_abs (Z x)]
      nlinarith [sq_nonneg (|X x| - |Y x|), sq_nonneg (|Y x| - |Z x|), sq_nonneg (|X x| - |Z x|)]
    · positivity
  have hd : density A (fun x => R ≤ |W x|) =
      expectation A (fun x => if R ≤ |W x| then (1 : ℝ) else 0) := by
    unfold density expectation; simp
  rw [hd]
  refine (expectation_mono' fun x _ => h x).trans ?_
  rw [expectation_mul', expectation_add', expectation_add']
  have := mul_le_mul_of_nonneg_left (show _ ≤ e + (e + e) from add_le_add hX (add_le_add hY hZ))
    (show 0 ≤ 16 / R^2 by positivity)
  refine this.trans (le_of_eq ?_)
  ring

end WindowShort
