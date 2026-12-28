module

public import Joined.Short.ClipRankSum

@[expose] public section

/-! The cutoff of the family is a cutoff of private rank tests, with one private value. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

open Classical in
/-- The family clipped to the ranks `(-M, L]`, all below, nothing above. -/
noncomputable def familyTests {a : Parameters} (b : Split a) (D : Family a.n) (M L : ℕ) :
    PrivateRankTests b M (L : ℤ) where
  count := 1
  weight _ := 1
  test _ j X := decide (j ≤ -(M : ℤ) ∨ (j ≤ L ∧ X ∈ D))

variable {a : Parameters} {b : Split a} {D : Family a.n} {M L : ℕ}

theorem clippedCutoff_congr {lo hi : ℤ} {p q : ℤ → Prop} (h : ∀ j ∈ Ioc lo hi, (p j ↔ q j)) :
    clippedCutoff lo hi p = clippedCutoff lo hi q := by
  classical
  unfold clippedCutoff
  congr 1
  exact congrArg (insert lo) (filter_congr h)

theorem familyTests_cutoff (o : ChainOrders b) (u : Fin (familyTests b D M L).count) :
    (familyTests b D M L).cutoff o u = familyCutoff b D M L o := by
  refine clippedCutoff_congr fun j hj => ?_
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hj
  simp only [familyTests, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · omega
    · exact h.2
  · exact fun h => Or.inr ⟨h₂, h⟩

theorem familyTests_average (T : ChainOrders b → Fin (familyTests b D M L).count → ℝ) :
    (familyTests b D M L).average T = expectation univ fun o => T o (0 : Fin 1) := by
  unfold PrivateRankTests.average
  congr 1
  funext o
  change ∑ u : Fin 1, (1 : ℝ) * T o u = _
  rw [Fin.sum_univ_one, one_mul]

theorem familyTests_average_cutoff (G : ChainOrders b → ℤ → ℝ) :
    (familyTests b D M L).average (fun o u => G o ((familyTests b D M L).cutoff o u)) =
      expectation univ fun o => G o (familyCutoff b D M L o) := by
  rw [familyTests_average]
  congr 1
  funext o
  exact congrArg (G o) (familyTests_cutoff o _)

theorem familyTests_valid (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hD : Shifted D)
    (hL : L ≤ M) (h₁ : M ≤ b.K) (h₂ : b.K + M ≤ b.m) (h₃ : M ≤ b.g) (h₄ : b.g + M ≤ b.N) :
    (familyTests b D M L).Valid := by
  classical
  refine ⟨fun _ => zero_le_one, ?_, fun u => ⟨hm, hK, h₁, h₂, h₃, h₄, by omega, by omega,
    fun j => ?_, fun X => ?_, fun j hj X => ?_, fun c j hj hj' => ?_⟩⟩
  · change ∑ _u : Fin 1, (1 : ℝ) = 1
    simp
  · constructor
    · intro X _
      dsimp only
      split_ifs <;> norm_num
    · intro X _ x hx y hy hxy
      dsimp only
      by_cases h : (familyTests b D M L).test u j X = true
      · have h' : (familyTests b D M L).test u j (rightShift X x y) = true := by
          simp only [familyTests, decide_eq_true_eq] at h ⊢
          exact h.imp id fun h => ⟨h.1, hD X x y h.2 hx hy hxy⟩
        rw [if_pos h, if_pos h']
      · rw [if_neg h]; split_ifs <;> norm_num
  · simp [familyTests]
  · simp only [familyTests, decide_eq_true_eq]
    exact if_neg (by rintro (h | h) <;> omega)
  · have hf (k : ℤ) (h : -(M : ℤ) ≤ k) (h' : k ≤ M) : Feasible b k := by
      unfold Feasible; omega
    dsimp only
    by_cases h : (familyTests b D M L).test u (j + 1) (c.row (j + 1)) = true
    · have h' : (familyTests b D M L).test u j (c.row j) = true := by
        simp only [familyTests, decide_eq_true_eq] at h ⊢
        rcases h with h | h
        · omega
        · exact Or.inr ⟨by omega, chain_accept_down hm hD (c.inside, c.outside)
            (by omega : j ≤ j + 1) (hf j hj hj'.le) (hf (j + 1) (by omega) (by omega)) h.2⟩
      rw [if_pos h, if_pos h']
    · rw [if_neg h]; split_ifs <;> norm_num

end WindowShort
