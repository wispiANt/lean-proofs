module

public import SarvateZhang.Transfer
public import SarvateZhang.ShapeBudget
public import SarvateZhang.FillsTwo
public import SarvateZhang.Kernels.Cone8_1
public import SarvateZhang.LocalFills.Fill8_0_11
public import SarvateZhang.LocalFills.Fill8_0_17
public import SarvateZhang.LocalFills.Fill8_0_23
public import SarvateZhang.LocalFills.Fill8_0_29

@[expose] public section

namespace SarvateZhang

private theorem localStarFive8 {n : ℕ} (hn : 11 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 8),
      IsLocalFill 5 (fun x y : Fin 8 => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 11) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 11 ∨ n₁ = 17 ∨ n₁ = 23 ∨ n₁ = 29 by omega) with rfl | rfl | rfl | rfl
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_8_0_11
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_8_0_17
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_8_0_23
  · exact localStarFive_of_anchoredDouble (by decide) (by decide) (by decide) (by decide) fill_8_0_29

theorem countingBound_8_mod_five {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 8 ≤ n - 1) (hl : lam % 6 = 5)
    (hs : countingBound m n lam = 8) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_two_mod_five hn5 (s := 8) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hm := h.2.1
  have hP := cone_8_1 m lam hpar hbudget hmod ⟨by omega, by omega⟩
  have hbase : 11 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localStarFive8 hbase hn5)
    (emptyLayer_two (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_8_mod_five

end SarvateZhang
