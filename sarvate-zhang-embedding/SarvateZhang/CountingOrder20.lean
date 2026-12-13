module

public import SarvateZhang.Transfer
public import SarvateZhang.ShapeBudget
public import SarvateZhang.FillsTwo
public import SarvateZhang.Kernels.Cone20_1
public import SarvateZhang.LocalFills.Fill20_0_23
public import SarvateZhang.LocalFills.Fill20_0_29
public import SarvateZhang.LocalFills.Fill20_0_35
public import SarvateZhang.LocalFills.Fill20_0_41
public import SarvateZhang.LocalFills.Fill20_0_47
public import SarvateZhang.LocalFills.Fill20_0_53
public import SarvateZhang.LocalFills.Fill20_0_59
public import SarvateZhang.LocalFills.Fill20_0_65

@[expose] public section

namespace SarvateZhang

private theorem localStarFive20 {n : ℕ} (hn : 23 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 20),
      IsLocalFill 5 (fun x y : Fin 20 => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 23) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 23 ∨ n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 ∨ n₁ = 47 ∨ n₁ = 53 ∨ n₁ = 59 ∨ n₁ = 65 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_23
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_29
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_35
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_41
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_47
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_53
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_59
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_20_0_65

theorem countingBound_20_mod_five {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 20 ≤ n - 1) (hl : lam % 6 = 5)
    (hs : countingBound m n lam = 20) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_two_mod_five hn5 (s := 20) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hm := h.2.1
  have hP := cone_20_1 m lam hpar hbudget hmod
  have hbase : 23 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localStarFive20 hbase hn5)
    (emptyLayer_two (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_20_mod_five

end SarvateZhang
