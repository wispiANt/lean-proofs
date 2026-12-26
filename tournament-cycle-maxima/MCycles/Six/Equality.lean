module
public import MCycles.Six.Gap
public import MCycles.Six.Tie
@[expose] public section
namespace SixGap
theorem doublyRegular_six_cycles {V : Type*} [Fintype V] (D : Tournament V)
    (hD : D.DoublyRegular) (n : ℤ) (hn : n = Fintype.card V) :
    384 * (D.cycleCount 6 : ℤ) = (n + 1) * n * (n - 1) * (n - 3) * (n ^ 2 - 6 * n + 3) := by
  have e := dr_six D hD
  subst hn
  simp only [ord] at e
  exact_mod_cast e
theorem six_cycles_eq_iff {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h8 : 8 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) = (n + 1) * n * (n - 1) * (n - 3) * (n ^ 2 - 6 * n + 3) ↔
      T.DoublyRegular := by
  refine ⟨fun e => ?_, fun hD => doublyRegular_six_cycles T hD n hn⟩
  classical
  have cases : Fintype.card V = 9 ∨ (Fintype.card V = 8 ∨ Fintype.card V = 10) ∨
      11 ≤ Fintype.card V := by omega
  rcases cases with h | h | h
  · -- 129600 is not a multiple of 384
    exfalso; rw [hn, h] at e; norm_num at e; omega
  · exfalso
    have l := even_small T h
    subst hn; simp only [ord] at l
    exact absurd e (ne_of_lt (by exact_mod_cast l))
  · have g := large_gap T h
    have s0 := IsSkew.sg_nonneg (A := sgn T)
    have d0 := IsSkew.dev_nonneg (A := sgn T)
    have e' : 384 * (T.cycleCount 6 : ℚ) =
        (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3) := by
      subst hn; simp only [ord]; exact_mod_cast e
    rw [doublyRegular_iff_dev]
    constructor <;> linarith

/-- At order 7 a tournament that is not doubly regular attains the bound as well. -/
theorem six_cycles_tie_seven : ∃ T : Tournament (Fin 7), ¬ T.DoublyRegular ∧
    384 * (T.cycleCount 6 : ℤ) = (7 + 1) * 7 * (7 - 1) * (7 - 3) * (7 ^ 2 - 6 * 7 + 3) :=
  ⟨tie7, tie7_not_dr, by rw [tie7_count]; norm_num⟩

end SixGap
