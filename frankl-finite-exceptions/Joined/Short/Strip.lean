module

public import Joined.Short.Marginal
public import Joined.Window.DiffuseStrip

@[expose] public section

/-! Lemma 29.1 in finite form, by propagation along a chain. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a}

/-- Comparison of event densities at two ranks through the common chain. -/
theorem rank_density_le_of_chain (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) {i j : ℤ}
    (hi : Feasible b i) (hj : Feasible b j) (E F : Row a.n → Prop)
    [DecidablePred E] [DecidablePred F]
    (h : ∀ o : ChainOrders b, E ((chainOfOrders o).row i) → F ((chainOfOrders o).row j)) :
    density (b.rank i) E ≤ density (b.rank j) F := by
  classical
  have hd (z : ℤ) (hz : Feasible b z) (G : Row a.n → Prop) [DecidablePred G] :
      density (b.rank z) G = expectation (univ : Finset (ChainOrders b))
        (fun o => if G ((chainOfOrders o).row z) then (1 : ℝ) else 0) := by
    rw [chain_rank_law hm hK hz (fun X => if G X then (1 : ℝ) else 0)]
    simp [density, expectation]
  rw [hd i hi, hd j hj]
  unfold expectation
  refine div_le_div_of_nonneg_right (sum_le_sum fun o _ => ?_) (Nat.cast_nonneg _)
  by_cases hE : E ((chainOfOrders o).row i)
  · rw [if_pos hE, if_pos (h o hE)]
  · rw [if_neg hE]
    split_ifs <;> norm_num

/-- The truncated discrepancy of (20.1). -/
noncomputable def discrepancy (b : Split a) (q : PrecisionScore a.n) (D : Family a.n) (A : ℝ)
    (X : Row a.n) : ℝ :=
  if |q.normalized b X| ≤ A then
    |q.normalized b X| * |familyTest D X - (if 0 ≤ q.normalized b X then 1 else 0)| else 0

theorem discrepancy_nonneg (q : PrecisionScore a.n) (D : Family a.n) (A : ℝ) (X : Row a.n) :
    0 ≤ discrepancy b q D A X := by
  unfold discrepancy
  split_ifs <;> positivity

/-- A rejected row with positive residual pays its normalized residual. -/
theorem discrepancy_of_rejected {q : PrecisionScore a.n} {D : Family a.n} {A lo : ℝ}
    {X : Row a.n} (hlo : 0 ≤ lo) (hP : 0 < b.P) (hX : X ∉ D)
    (h₁ : lo ≤ q.residual b X) (h₂ : q.residual b X ≤ A * b.P) :
    lo / b.P ≤ discrepancy b q D A X := by
  have hv : 0 ≤ q.normalized b X := div_nonneg (hlo.trans h₁) hP.le
  have hA : q.normalized b X ≤ A := (div_le_iff₀ hP).mpr h₂
  unfold discrepancy
  rw [abs_of_nonneg hv, if_pos hA, if_pos hv]
  simp only [familyTest, hX, if_false, zero_sub, abs_neg, abs_one, mul_one]
  exact div_le_div_of_nonneg_right h₁ hP.le

/-- An accepted row with negative residual pays its normalized residual. -/
theorem discrepancy_of_accepted {q : PrecisionScore a.n} {D : Family a.n} {A lo : ℝ}
    {X : Row a.n} (hlo : 0 < lo) (hP : 0 < b.P) (hX : X ∈ D)
    (h₁ : q.residual b X ≤ -lo) (h₂ : -(A * b.P) ≤ q.residual b X) :
    lo / b.P ≤ discrepancy b q D A X := by
  have hv : q.normalized b X < 0 := div_neg_of_neg_of_pos (by linarith) hP
  have hA : -q.normalized b X ≤ A := by
    unfold PrecisionScore.normalized
    rw [← neg_div]
    exact (div_le_iff₀ hP).mpr (by linarith)
  unfold discrepancy
  rw [abs_of_neg hv, if_pos hA, if_neg (not_le.mpr hv)]
  simp only [familyTest, hX, if_true, sub_zero, abs_one, mul_one]
  unfold PrecisionScore.normalized
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) hP.le

/-- **Lemma 29.1, finite form.** The probability of a rejected row at offset
`i` with residual in `[lo, hi]` is paid at `k + 1` successive ranks. -/
theorem strip_bound (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) {D : Family a.n} (hD : Shifted D)
    {q : PrecisionScore a.n} {C : ℝ} (hq : StepBounds b q C) {i : ℤ} {k : ℕ}
    (hi : Feasible b i) (hk : Feasible b (i + k)) {lo hi' A atom : ℝ}
    (hlo : 0 ≤ lo) (hP : 0 < b.P) (hA : hi' ≤ A * b.P)
    (hstep : (k : ℝ) * (C + C + 1) ≤ lo / 2)
    (hatom : ∀ l ∈ range (k + 1), atom ≤ b.W (i + l))
    (hS : 0 < (slice a.n a.d).card) :
    ((k : ℝ) + 1) * density (b.rank i)
        (fun X => X ∉ D ∧ lo ≤ q.residual b X ∧ q.residual b X ≤ hi') * atom *
        (lo / 2 / b.P) ≤
      expectation (slice a.n a.d) (discrepancy b q D A) := by
  classical
  let J : Finset ℤ := (range (k + 1)).image fun l : ℕ => i + (l : ℤ)
  have hinj : Function.Injective (fun l : ℕ => i + (l : ℤ)) := fun x y h => by
    simpa using h
  have hJc : (J.card : ℝ) = (k : ℝ) + 1 := by
    rw [card_image_of_injective _ hinj, card_range]
    push_cast
    rfl
  have hfeas (l : ℕ) (hl : l ≤ k) : Feasible b (i + l) :=
    Feasible.of_mem_Icc hi hk (by omega) (by omega)
  let E (_ : ℤ) (X : Row a.n) : Prop :=
    X ∉ D ∧ lo / 2 ≤ q.residual b X ∧ q.residual b X ≤ hi'
  have hC : 0 ≤ C + C + 1 := by
    by_contra! h
    have h' : C < 0 := by linarith
    by_cases hn : ∃ x : Fin a.n, True
    · obtain ⟨x, _⟩ := hn
      exact absurd ((abs_nonneg _).trans (hq.1 x)) (not_le.mpr h')
    · by_cases hk₀ : k = 0
      · subst k
        have h0 : a.n = 0 := by
          by_contra h0
          exact hn ⟨⟨0, Nat.pos_of_ne_zero h0⟩, trivial⟩
        have hK0 : b.K = 0 := by
          have := hi.1; have := hi.2.1
          by_contra hK0
          have hPK : a.d ≤ a.n := by
            obtain ⟨X, hX⟩ := card_pos.mp hS
            simpa [← mem_slice.mp hX] using card_le_univ X
          omega
        exact absurd hP (by simp [Split.P, hK0])
      · have h1 := hi.1; have h2 := hk.2.1
        have : 0 < b.m := by omega
        exact hn ⟨⟨0, by omega⟩, trivial⟩
  rw [← hJc]
  refine strip_mass_bound_of_propagation b J (discrepancy b q D A) E
    (by unfold density; positivity) (by positivity) hS ?_ ?_ ?_
    (fun X _ => discrepancy_nonneg q D A X)
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    exact hatom l hl
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    have hl' : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := rank_density_le_of_chain hm hK hi (hfeas l hl')
      (fun X => X ∉ D ∧ lo ≤ q.residual b X ∧ q.residual b X ≤ hi') (E (i + l)) (by
        rintro o ⟨hr, h₁, h₂⟩
        obtain ⟨h₃, h₄⟩ := residual_between hm hq o l hi (hfeas l hl')
        have hll : (l : ℝ) * (C + C + 1) ≤ k * (C + C + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hC
        exact ⟨fun h => hr (chain_accept_down hm hD o (by omega) hi (hfeas l hl') h),
          by linarith, h₃.trans h₂⟩)
    by_cases hc : (b.rank (i + l)).card = 0
    · rw [hc, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have hc' : (0 : ℝ) < (b.rank (i + l)).card := by exact_mod_cast Nat.pos_of_ne_zero hc
      exact (le_div_iff₀ hc').mp h
  · intro j _ X hX
    obtain ⟨_, hr, h₁, h₂⟩ := mem_filter.mp hX
    exact discrepancy_of_rejected (by linarith) hP hr h₁ (h₂.trans hA)

end WindowShort
