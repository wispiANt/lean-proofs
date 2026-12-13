module

public import SarvateZhang.Transfer
public import SarvateZhang.ShapeBudget
public import SarvateZhang.FillsTwo
public import SarvateZhang.Kernels.Cone14_1
public import SarvateZhang.LocalFills.Fill14_0_17
public import SarvateZhang.LocalFills.Fill14_0_23
public import SarvateZhang.LocalFills.Fill14_0_29
public import SarvateZhang.LocalFills.Fill14_0_35
public import SarvateZhang.LocalFills.Fill14_0_41
public import SarvateZhang.LocalFills.Fill14_0_47

@[expose] public section

namespace SarvateZhang

private theorem localStarFive14 {n : ℕ} (hn : 17 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 14),
      IsLocalFill 5 (fun x y : Fin 14 => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 17) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 17 ∨ n₁ = 23 ∨ n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 ∨ n₁ = 47 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_14_0_17
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_14_0_23
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_14_0_29
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_14_0_35
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_14_0_41
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_14_0_47

theorem countingBound_14_mod_five {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 14 ≤ n - 1) (hl : lam % 6 = 5)
    (hs : countingBound m n lam = 14) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_two_mod_five hn5 (s := 14) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hm := h.2.1
  have hP := cone_14_1 m lam hpar hbudget hmod
  have hbase : 17 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localStarFive14 hbase hn5)
    (emptyLayer_two (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_14_mod_five

end SarvateZhang
