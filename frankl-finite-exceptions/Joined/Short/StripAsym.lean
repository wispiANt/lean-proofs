module

public import Joined.Short.Atoms
public import Joined.Short.Strip

@[expose] public section

/-! The strip bound (29.1) at a location width. -/

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowShort

/-- A coefficient is bounded by the maximum of the score. -/
theorem abs_le_maxAbs {n : ℕ} (c : Fin n → ℝ) (x : Fin n) : |c x| ≤ maxAbs c := by
  have h : Real.toNNReal |c x| ≤ Finset.univ.sup (fun x => Real.toNNReal |c x|) :=
    le_sup (f := fun x => Real.toNNReal |c x|) (mem_univ x)
  have h' : ((Real.toNNReal |c x| : NNReal) : ℝ) ≤ maxAbs c := by
    unfold maxAbs
    exact_mod_cast h
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at h'

/-- The properties of the score of Theorem 20.1 that hold at every index
from some point on. -/
structure ScoreFacts {a : Parameters} (b : Split a) (q : PrecisionScore a.n) (C : ℝ) : Prop where
  step : StepBounds b q C
  inside : (∑ x ∈ initialSegment a.n b.m, q.coeff x) = 0
  outside : (∑ x ∈ univ \ initialSegment a.n b.m, q.coeff x) = 0
  intercept : |q.intercept| ≤ C
  scale_nonneg : 0 ≤ q.scale
  scale_sq : q.scale^2 = (∑ x, (q.coeff x)^2) / a.r

theorem precision_scoreFacts {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : PrecisionBound s K q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ScoreFacts (Split.pure (s.params i) (K i)) (q i) C := by
  obtain ⟨⟨C, hC, h⟩, _⟩ := h
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨_, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hi
  exact ⟨⟨fun x => (abs_le_maxAbs _ x).trans (h₃.trans (le_max_left _ _)), h₅⟩, h₁, h₂,
    h₄.trans (le_max_left _ _), h₆, h₇⟩

theorem budget_ge_one {a : Parameters} (b : Split a) (q : PrecisionScore a.n) (h : 0 ≤ a.lam) :
    1 ≤ q.budget b := by
  unfold PrecisionScore.budget
  have : 0 ≤ a.lam * q.scale^2 / b.K := by positivity
  linarith

/-- **Lemma 29.1**, (29.1). The constant depends only on the sequence. The
bound holds on the larger window `|i| ≤ P^(23/20) / 2`, and `a P → ∞` is not needed. -/
theorem lemma_29_1 {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∀ (x : ℝ) (j : ℤ), 0 < x → x ≤ 1 → |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) / 2 →
        density (b.rank j) (fun X => X ∉ s.family i ∧ x * b.P ≤ (q i).residual b X ∧
          (q i).residual b X ≤ 4 * b.P) ≤
        C * (q i).budget b * Real.exp (6 * (j : ℝ)^2 / b.P^2) / (x^2 * b.P) := by
  obtain ⟨C₀, hC₀, hFacts⟩ := precision_scoreFacts hq
  obtain ⟨C₁, hC₁, hErr⟩ := hq.2.2.1 4 (by norm_num)
  obtain ⟨c, hc, hAt⟩ := location_atoms_gaussian hs hCase hLoc
  have hPT := location_scale_tendsto hs hCase hLoc
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 3/20 by norm_num)).comp
    hPT).eventually_ge_atTop 2
  let C := 2 * (2 * (C₀ + C₀ + 1)) * C₁ * Real.exp 6 / c
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hFacts, hErr, hAt, hBig, location_feasible hs hCase hLoc]
    with i hF hErr hAt hBig hFeas
  let b := Split.pure (s.params i) (K i)
  change ∀ (x : ℝ) (j : ℤ), 0 < x → x ≤ 1 → |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) / 2 →
        density (b.rank j) (fun X => X ∉ s.family i ∧ x * b.P ≤ (q i).residual b X ∧
          (q i).residual b X ≤ 4 * b.P) ≤
        C * (q i).budget b * Real.exp (6 * (j : ℝ)^2 / b.P^2) / (x^2 * b.P)
  intro x j hx hx₁ hj
  obtain ⟨hm, hKd, hP, hP₂, _, _, hFeas⟩ := hFeas
  change b.m ≤ (s.params i).n at hm
  change b.K ≤ (s.params i).d at hKd
  change 1 ≤ b.P at hP
  change ∀ j : ℤ, |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) → Feasible b j at hFeas
  change 2 ≤ b.P ^ (3/20 : ℝ) at hBig
  change expectation (slice (s.params i).n (s.params i).d) (discrepancy b (q i) (s.family i) 4) ≤
    C₁ * ((q i).budget b / b.P) at hErr
  have hP₀ : 0 < b.P := zero_lt_one.trans_le hP
  have hsplit : b.P ^ (23/20 : ℝ) = b.P * b.P ^ (3/20 : ℝ) := by
    nth_rw 2 [← Real.rpow_one b.P]
    rw [← Real.rpow_add hP₀]
    norm_num
  have hwin : b.P ≤ b.P ^ (23/20 : ℝ) / 2 := by rw [hsplit]; nlinarith
  have hc₀ : 0 < C₀ + C₀ + 1 := by linarith
  let k := ⌊x * b.P / (2 * (C₀ + C₀ + 1))⌋₊
  have hk₀ : 0 ≤ x * b.P / (2 * (C₀ + C₀ + 1)) := by positivity
  have hk₁ : (k : ℝ) ≤ x * b.P / (2 * (C₀ + C₀ + 1)) := Nat.floor_le hk₀
  have hk₂ : x * b.P / (2 * (C₀ + C₀ + 1)) ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hstep : (k : ℝ) * (C₀ + C₀ + 1) ≤ x * b.P / 2 := by
    calc
      _ ≤ x * b.P / (2 * (C₀ + C₀ + 1)) * (C₀ + C₀ + 1) := mul_le_mul_of_nonneg_right hk₁ hc₀.le
      _ = _ := by field_simp
  have hkP : (k : ℝ) ≤ b.P := by
    have h1 : (k : ℝ) ≤ (k : ℝ) * (C₀ + C₀ + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hx₁ hP₀.le
    linarith
  have hl (l : ℕ) (hl : l ≤ k) : |((j + l : ℤ) : ℝ)| ≤ b.P ^ (23/20 : ℝ) := by
    push_cast
    have h1 : (l : ℝ) ≤ k := by exact_mod_cast hl
    calc
      _ ≤ |(j : ℝ)| + |(l : ℝ)| := abs_add_le _ _
      _ ≤ _ := by rw [Nat.abs_cast]; linarith
  let atom := c * Real.exp (-(6 * (j : ℝ)^2 / b.P^2 + 6)) / b.P
  have hatom : ∀ l ∈ range (k + 1), atom ≤ b.W (j + l) := by
    intro l hlr
    have hl' : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hlr)
    refine le_trans ?_ (hAt (j + l) (hl l hl'))
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le)
      hP₀.le
    change -(6 * (j : ℝ)^2 / b.P^2 + 6) ≤ -(3 * ((j + l : ℤ) : ℝ)^2 / b.P^2)
    have hlP : (l : ℝ) ≤ b.P := (by exact_mod_cast hl' : (l : ℝ) ≤ k).trans hkP
    have hsq : (l : ℝ)^2 ≤ b.P^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlP 2
    rw [neg_le_neg_iff, div_add' _ _ _ (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    nlinarith [sq_nonneg ((j : ℝ) - l)]
  have hSc : 0 < (slice (s.params i).n (s.params i).d).card := by
    have hd : (s.params i).d ≤ (s.params i).n := by
      obtain ⟨h1, h2, h3, h4⟩ := hFeas 0 (by simpa using (by positivity : 0 ≤ b.P ^ (23/20 : ℝ)))
      have hg : b.g = (s.params i).d - b.K := rfl
      have hN : b.N = (s.params i).n - b.m := rfl
      omega
    simpa [slice, card_powersetCard] using Nat.choose_pos hd
  have hj' : |(j : ℝ)| ≤ b.P ^ (23/20 : ℝ) := by linarith [show 0 ≤ b.P ^ (23/20 : ℝ) by positivity]
  have hmain := strip_bound (q := q i) (D := s.family i) hm hKd (hs.1 i).2.2.2.2.1 hF.step
    (hFeas j hj') (hFeas (j + k) (hl k le_rfl)) (lo := x * b.P) (hi' := 4 * b.P) (A := 4)
    (atom := atom) (by positivity) hP₀ le_rfl hstep hatom hSc
  let p := density (b.rank j) (fun X => X ∉ s.family i ∧ x * b.P ≤ (q i).residual b X ∧
          (q i).residual b X ≤ 4 * b.P)
  change ((k : ℝ) + 1) * p * atom * (x * b.P / 2 / b.P) ≤ _ at hmain
  change p ≤ _
  have hp : 0 ≤ p := by unfold p density; positivity
  have ha₀ : 0 < atom := by positivity
  have h1 : x * b.P / (2 * (C₀ + C₀ + 1)) * p * atom * (x * b.P / 2 / b.P) ≤
      C₁ * ((q i).budget b / b.P) := by
    refine le_trans ?_ (hmain.trans hErr)
    gcongr
  have he : Real.exp (-(6 * (j : ℝ)^2 / b.P^2 + 6)) *
      (Real.exp (6 * (j : ℝ)^2 / b.P^2) * Real.exp 6) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (2 * (C₀ + C₀ + 1)) *
    Real.exp (6 * (j : ℝ)^2 / b.P^2) * Real.exp 6 / c * b.P by positivity)
  have e1 : 2 * (2 * (C₀ + C₀ + 1)) * Real.exp (6 * (j : ℝ)^2 / b.P^2) * Real.exp 6 / c * b.P *
      (x * b.P / (2 * (C₀ + C₀ + 1)) * p * atom * (x * b.P / 2 / b.P)) =
      (p * (x^2 * b.P)) * (Real.exp (-(6 * (j : ℝ)^2 / b.P^2 + 6)) *
        (Real.exp (6 * (j : ℝ)^2 / b.P^2) * Real.exp 6)) := by
    dsimp only [atom]
    field_simp
  rw [e1, he, mul_one] at h2
  refine h2.trans (le_of_eq ?_)
  dsimp only [C]
  field_simp

end WindowShort
