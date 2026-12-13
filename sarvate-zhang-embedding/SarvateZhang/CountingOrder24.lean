module

public import SarvateZhang.Transfer
public import SarvateZhang.ShapeBudget
public import SarvateZhang.Kernels.Cone24_1
public import SarvateZhang.Kernels.Cone24_2
public import SarvateZhang.LocalFills.Fill24_1_29
public import SarvateZhang.LocalFills.Fill24_1_35
public import SarvateZhang.LocalFills.Fill24_1_41
public import SarvateZhang.LocalFills.Fill24_1_47
public import SarvateZhang.LocalFills.Fill24_1_53
public import SarvateZhang.LocalFills.Fill24_1_59
public import SarvateZhang.LocalFills.Fill24_1_65
public import SarvateZhang.LocalFills.Fill24_1_71
public import SarvateZhang.LocalFills.Fill24_1_77
public import SarvateZhang.LocalFills.Fill24_2_29
public import SarvateZhang.LocalFills.Fill24_2_35
public import SarvateZhang.LocalFills.Fill24_2_41
public import SarvateZhang.LocalFills.Fill24_2_47
public import SarvateZhang.LocalFills.Fill24_2_53
public import SarvateZhang.LocalFills.Fill24_2_59
public import SarvateZhang.LocalFills.Fill24_2_65
public import SarvateZhang.LocalFills.Fill24_2_71
public import SarvateZhang.LocalFills.Fill24_2_77

@[expose] public section

namespace SarvateZhang

private theorem localFill24_1 {n : ℕ} (hn : 29 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 24),
      IsLocalFill 5 (fun x y : Fin 24 => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 29) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 ∨ n₁ = 47 ∨ n₁ = 53 ∨ n₁ = 59 ∨ n₁ = 65 ∨ n₁ = 71 ∨ n₁ = 77 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fill_24_1_29
  · exact fill_24_1_35
  · exact fill_24_1_41
  · exact fill_24_1_47
  · exact fill_24_1_53
  · exact fill_24_1_59
  · exact fill_24_1_65
  · exact fill_24_1_71
  · exact fill_24_1_77

theorem countingBound_24_mod_five {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 24 ≤ n - 1) (hl : lam % 6 = 5) (hl5 : 5 ≤ lam)
    (hs : countingBound m n lam = 24) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_zero_mod_five hn5 (s := 24) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hP := cone_24_1 m lam hpar hbudget hmod
  have hbase : 29 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localFill24_1 hbase hn5)
    (emptyLayer_zero (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_24_mod_five

private theorem localFill24_2 {n : ℕ} (hn : 29 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 24),
      IsLocalFill 7 (fun x y : Fin 24 => Shape.doubleStar.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 29) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 ∨ n₁ = 47 ∨ n₁ = 53 ∨ n₁ = 59 ∨ n₁ = 65 ∨ n₁ = 71 ∨ n₁ = 77 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fill_24_2_29
  · exact fill_24_2_35
  · exact fill_24_2_41
  · exact fill_24_2_47
  · exact fill_24_2_53
  · exact fill_24_2_59
  · exact fill_24_2_65
  · exact fill_24_2_71
  · exact fill_24_2_77

theorem countingBound_24_mod_one {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 24 ≤ n - 1) (hl : lam % 6 = 1) (hl5 : 5 ≤ lam)
    (hs : countingBound m n lam = 24) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_zero_mod_one hn5 (s := 24) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hP := cone_24_2 m lam hpar hbudget hmod
  have hbase : 29 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .doubleStar at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localFill24_2 hbase hn5)
    (emptyLayer_zero (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_24_mod_one

end SarvateZhang
