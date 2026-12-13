module

public import SarvateZhang.StarResidue
public import SarvateZhang.KernelCertificate
public import SarvateZhang.MatchingLayers
public import SarvateZhang.Kernels.Cone10_1
public import SarvateZhang.ThreeGroups
import all SarvateZhang.ThreeGroups

@[expose] public section

namespace SarvateZhang

private theorem doubleStarSixPartition :
    NewPairPartition 1 6 3 (· = .doubleStar) :=
  newPairPartition_of_kernel .doubleStar
    [[0, 1, 2, 4, 3, 5], [2, 3, 1, 4, 0, 5], [4, 5, 1, 3, 0, 2]] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def sixTriangles : List (List (Fin 6)) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).map (fun i => [5, Fin.ofNat 6 i.val, Fin.ofNat 6 (i + 1).val]) ++
  ([0, 1, 2, 3, 4] : List (Fin 5)).map (fun i => [Fin.ofNat 6 i.val, Fin.ofNat 6 (i + 2).val, Fin.ofNat 6 (i + 4).val])

private theorem sixTrianglesPartition :
    NewPairPartition 2 6 0 (· = .doubleStar) :=
  newPairPartition_of_kernel .doubleStar [] sixTriangles
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem localDoubleStarSix {n lam : ℕ} (hn : n % 6 = 5) (hn11 : 11 ≤ n)
    (hl : lam % 6 = 1) :
    ∃ B : Blocks (Fin n ⊕ Fin 6),
      IsLocalFill lam (fun x y : Fin 6 => Shape.doubleStar.mult x.val y.val) B := by
  obtain ⟨A, hA⟩ := doubleStar_exists hn
  obtain ⟨E, hE⟩ := emptyLayer_zero (s := 6) (by decide) (by decide) hn hn11
  have hshape : ∀ x y : Fin 6, Shape.doubleStar.mult x.val y.val = starEdges x y := by
    decide +kernel
  have hA' : IsLocalFill 1 (fun x y : Fin 6 => Shape.doubleStar.mult x.val y.val) A := by
    refine ⟨hA.1, fun x y hxy => ?_⟩
    rw [hA.2 _ _ hxy]
    cases x <;> cases y <;> simp [starMultiplicity, localMultiplicity, hshape]
  exact ⟨A + (lam / 6) • E, hA'.add (hE.nsmul (lam / 6)) (by omega) (fun x y => by simp)⟩

theorem countingBound_six_mod_one {m n lam : ℕ} (h : OpenClass m n lam)
    (hn : 11 ≤ n) (hl : lam % 6 = 1) (hs : countingBound m n lam = 6) :
    IsMinimum m n lam (countingBound m n lam) := by
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have hn5 := h.2.2.1
  have hm := h.2.1
  have horder := hp.2.1
  have hm3 : m % 6 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hn5] at horder
    rcases hm with hm | hm <;> simp_all
  have hpair : countingGroupPairs n lam 6 = 5 := by
    rw [countingGroupPairs_residue hn5 (by omega), show lam % 3 = 1 by omega]
  have hbudget := hp.2.2.1
  rw [hpair, show Nat.choose 6 2 = 15 by decide] at hbudget
  let j := m / 3
  let t := (lam - j) / 2
  have hindex : j * 1 + t * 2 = lam := by dsimp [j, t]; omega
  have hgroups : j * 3 + t * 0 = m := by dsimp [j]; omega
  have hP := ((doubleStarSixPartition.nsmul j).add (sixTrianglesPartition.nsmul t)).cast
    hindex hgroups
  apply isMinimum_of_works h
  rw [hs]
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .doubleStar at hsh
  subst sh
  exact localDoubleStarSix hn5 hn hl

theorem countingBound_ten {m n lam : ℕ} (h : OpenClass m n lam)
    (hn : 11 ≤ n) (hs : countingBound m n lam = 10) :
    IsMinimum m n lam (countingBound m n lam) := by
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  obtain ⟨hpar, hbudget, hmod⟩ :=
    countingPred_star_budget_mod_four h (s := 10) (by decide) (by omega) hp
  apply isMinimum_of_works h
  rw [hs]
  exact works_of_starPartition_mod_four h (by decide) (by decide) (by omega)
    (cone_10_1 m lam hpar hbudget hmod)

private theorem eightMatchingWithTriangles :
    NewPairPartition 1 8 1 (· = .matching) :=
  newPairPartition_of_kernel .matching [[0, 1, 2, 3, 4, 5, 6, 7]]
    [[0, 2, 4], [1, 3, 5], [0, 3, 6], [1, 2, 7],
      [0, 5, 7], [1, 4, 6], [2, 5, 6], [3, 4, 7]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem countingBound_eight_mod_one {m n lam : ℕ} (h : OpenClass m n lam)
    (hn : 11 ≤ n) (hl : lam % 6 = 1) (hs : countingBound m n lam = 8) :
    IsMinimum m n lam (countingBound m n lam) := by
  have hp := (countingBound_spec h).1
  rw [hs] at hp
  have hn5 := h.2.2.1
  have hm := h.2.1
  have horder := hp.2.1
  have hm1 : m % 6 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hn5] at horder
    rcases hm with hm | hm <;> simp_all
  have hpair : countingGroupPairs n lam 8 = 4 := by
    rw [countingGroupPairs_residue hn5 (by omega), show lam % 3 = 1 by omega]
  have hbudget := hp.2.2.1
  rw [hpair, show Nat.choose 8 2 = 28 by decide] at hbudget
  have hlo : 2 * lam < m := by
    by_contra! hsmall
    have hb := countingBound_le h (works_four h hsmall)
    omega
  let j := (7 * lam - m) / 6
  have hj : j ≤ lam := by dsimp [j]; omega
  have hIndex : (lam - j) * 1 + j * 1 = lam := by omega
  have hGroups : (lam - j) * (8 - 1) + j * 1 = m := by dsimp [j]; omega
  have hP := (((matchingPartition_roundRobin (s := 8) (by decide) (by decide)).nsmul (lam - j)).add
    (eightMatchingWithTriangles.nsmul j)).cast hIndex hGroups
  apply isMinimum_of_works h
  rw [hs]
  exact works_of_matchingPartition (by decide) (by decide) hn5 hn hl hP

#print axioms countingBound_six_mod_one
#print axioms countingBound_ten
#print axioms countingBound_eight_mod_one

end SarvateZhang
