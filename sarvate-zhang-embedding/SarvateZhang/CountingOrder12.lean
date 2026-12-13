module

public import SarvateZhang.Transfer
public import SarvateZhang.ShapeBudget
public import SarvateZhang.Kernels.Cone12_1
public import SarvateZhang.Kernels.Cone12_2
public import SarvateZhang.LocalFills.Fill12_1_17
public import SarvateZhang.LocalFills.Fill12_1_23
public import SarvateZhang.LocalFills.Fill12_1_29
public import SarvateZhang.LocalFills.Fill12_1_35
public import SarvateZhang.LocalFills.Fill12_1_41
public import SarvateZhang.LocalFills.Fill12_2_17
public import SarvateZhang.LocalFills.Fill12_2_23
public import SarvateZhang.LocalFills.Fill12_2_29
public import SarvateZhang.LocalFills.Fill12_2_35
public import SarvateZhang.LocalFills.Fill12_2_41

@[expose] public section

namespace SarvateZhang

private theorem localFill12_1 {n : ℕ} (hn : 17 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 12),
      IsLocalFill 5 (fun x y : Fin 12 => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 17) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 17 ∨ n₁ = 23 ∨ n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact fill_12_1_17
  · exact fill_12_1_23
  · exact fill_12_1_29
  · exact fill_12_1_35
  · exact fill_12_1_41

theorem countingBound_12_mod_five {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 12 ≤ n - 1) (hl : lam % 6 = 5) (hl5 : 5 ≤ lam)
    (hs : countingBound m n lam = 12) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_zero_mod_five hn5 (s := 12) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hP := cone_12_1 m lam hpar hbudget hmod
  have hbase : 17 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localFill12_1 hbase hn5)
    (emptyLayer_zero (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_12_mod_five

private theorem localFill12_2 {n : ℕ} (hn : 17 ≤ n) (hn5 : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 12),
      IsLocalFill 7 (fun x y : Fin 12 => Shape.doubleStar.mult x.val y.val) B := by
  refine transfer_of_bases (n₀ := 17) (by decide) ?_ n hn hn5
  intro n₁ hlo hmod hhi
  rcases (show n₁ = 17 ∨ n₁ = 23 ∨ n₁ = 29 ∨ n₁ = 35 ∨ n₁ = 41 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact fill_12_2_17
  · exact fill_12_2_23
  · exact fill_12_2_29
  · exact fill_12_2_35
  · exact fill_12_2_41

theorem countingBound_12_mod_one {m n lam : ℕ} (h : OpenClass m n lam)
    (hsize : 12 ≤ n - 1) (hl : lam % 6 = 1) (hl5 : 5 ≤ lam)
    (hs : countingBound m n lam = 12) : IsMinimum m n lam (countingBound m n lam) := by
  have hn5 := h.2.2.1
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have he := countingGroupPairs_zero_mod_one hn5 (s := 12) (by decide) hl hsize
  obtain ⟨hpar, hbudget, hmod⟩ := shapeBudget_of_countingPred h hp he
  have hP := cone_12_2 m lam hpar hbudget hmod
  have hbase : 17 ≤ n := by omega
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .doubleStar at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localFill12_2 hbase hn5)
    (emptyLayer_zero (by decide) (by decide) hn5 hbase) (by omega) (by omega)

#print axioms countingBound_12_mod_one

end SarvateZhang
