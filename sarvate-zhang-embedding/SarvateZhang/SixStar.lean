module

public import SarvateZhang.ShapeBudget
public import SarvateZhang.Transfer
public import SarvateZhang.LocalFills.Fill6_1_11
public import SarvateZhang.LocalFills.Fill6_1_17
public import SarvateZhang.LocalFills.Fill6_1_23
public import SarvateZhang.Kernels.Cone6_1

@[expose] public section

namespace SarvateZhang

theorem localStarSixFive {n : ℕ} (hn : 11 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 6),
      IsLocalFill 5 (fun x y : Fin 6 => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 11) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 11 ∨ n₁ = 17 ∨ n₁ = 23 by omega) with rfl | rfl | rfl
  · exact fill_6_1_11
  · exact fill_6_1_17
  · exact fill_6_1_23

theorem countingBound_six_mod_five {m n lam : ℕ} (h : OpenClass m n lam)
    (hn : 11 ≤ n) (hl : lam % 6 = 5) (hs : countingBound m n lam = 6) :
    IsMinimum m n lam (countingBound m n lam) := by
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have hn5 := h.2.2.1
  have hm := h.2.1
  have horder := hp.2.1
  have hm3 : m % 6 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hn5] at horder
    rcases hm with hm | hm <;> simp_all
  have hpair := countingGroupPairs_zero_mod_five hn5 (s := 6) (by decide) hl (by omega)
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp hpair
  have hP := cone_6_1 m lam hpar hbudget hmod ⟨hm3, by omega⟩
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localStarSixFive hn hn5)
    (emptyLayer_zero (by decide) (by decide) hn5 hn) (by omega) (by omega)

#print axioms countingBound_six_mod_five

end SarvateZhang
