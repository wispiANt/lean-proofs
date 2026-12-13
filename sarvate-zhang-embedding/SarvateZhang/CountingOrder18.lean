module

public import SarvateZhang.Transfer
public import SarvateZhang.ShapeBudget
public import SarvateZhang.Kernels.Cone18_1
public import SarvateZhang.Kernels.Cone18_2
public import SarvateZhang.LocalFills.Fill18_1_23
public import SarvateZhang.LocalFills.Fill18_1_29
public import SarvateZhang.LocalFills.Fill18_1_35
public import SarvateZhang.LocalFills.Fill18_1_41
public import SarvateZhang.LocalFills.Fill18_1_47
public import SarvateZhang.LocalFills.Fill18_1_53
public import SarvateZhang.LocalFills.Fill18_1_59
public import SarvateZhang.LocalFills.Fill18_2_23
public import SarvateZhang.LocalFills.Fill18_2_29
public import SarvateZhang.LocalFills.Fill18_2_35
public import SarvateZhang.LocalFills.Fill18_2_41
public import SarvateZhang.LocalFills.Fill18_2_47
public import SarvateZhang.LocalFills.Fill18_2_53
public import SarvateZhang.LocalFills.Fill18_2_59

@[expose] public section

namespace SarvateZhang

private theorem localFill18_1 {n : ℕ} (hn : 23 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 18),
      IsLocalFill 5 (fun x y : Fin 18 => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 23) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 23 ∨ n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 ∨ n₁ = 47 ∨ n₁ = 53 ∨ n₁ = 59 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fill_18_1_23
  · exact fill_18_1_29
  · exact fill_18_1_35
  · exact fill_18_1_41
  · exact fill_18_1_47
  · exact fill_18_1_53
  · exact fill_18_1_59

theorem countingBound_18_mod_five {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 18 ≤ n - 1) (hl : lam % 6 = 5) (hl5 : 5 ≤ lam)
    (hs : countingBound m n lam = 18) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_zero_mod_five hn5 (s := 18) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hP := cone_18_1 m lam hpar hbudget hmod
  have hbase : 23 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localFill18_1 hbase hn5)
    (emptyLayer_zero (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_18_mod_five

private theorem localFill18_2 {n : ℕ} (hn : 23 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 18),
      IsLocalFill 7 (fun x y : Fin 18 => Shape.doubleStar.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 23) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 23 ∨ n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 ∨ n₁ = 47 ∨ n₁ = 53 ∨ n₁ = 59 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fill_18_2_23
  · exact fill_18_2_29
  · exact fill_18_2_35
  · exact fill_18_2_41
  · exact fill_18_2_47
  · exact fill_18_2_53
  · exact fill_18_2_59

theorem countingBound_18_mod_one {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 18 ≤ n - 1) (hl : lam % 6 = 1) (hl5 : 5 ≤ lam)
    (hs : countingBound m n lam = 18) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_zero_mod_one hn5 (s := 18) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hP := cone_18_2 m lam hpar hbudget hmod
  have hbase : 23 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .doubleStar at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localFill18_2 hbase hn5)
    (emptyLayer_zero (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_18_mod_one

end SarvateZhang
