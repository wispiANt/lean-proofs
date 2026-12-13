module

public import SarvateZhang.CycleRoutedCore
public import SarvateZhang.CyclePacking
public import SarvateZhang.CopyDistribution
import all SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- An index-two cyclic base with its two trade anchors and old triangle. -/
theorem localCycleTwo_base {n s j : ℕ} [NeZero n]
    (hs : s % 6 = 0) (hs30 : 30 ≤ s) (hn : n = s+5+6*j) (hj : 3*j ≤ s)
    (a z b c : Fin s) (haz : a ≠ z) (hab : a ≠ b) (hac : a ≠ c)
    (hzb : z ≠ b) (hzc : z ≠ c) (hbc : b ≠ c) :
    ∃ D : Blocks (Fin n ⊕ Fin s), IsLocalFill 2 (cycleEdgeQuota a z b c) D ∧
      ({.inl ⟨0, by omega⟩, .inr a, .inr z} : Finset (Fin n ⊕ Fin s)) ∈ D ∧
      ({.inl ⟨1, by omega⟩, .inr z, .inr b} : Finset (Fin n ⊕ Fin s)) ∈ D ∧
      ({.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩} : Finset (Fin n ⊕ Fin s)) ∈ D := by
  let S := Finset.Icc 1 ((n-1)/2)
  let yCore : Finset (Fin s) := {a,z,b,c}
  have hY : yCore.card = 4 := by simp [yCore, Finset.card_insert_of_notMem, haz, hab, hac, hzb, hzc, hbc]
  have hspan : 4*j+7 ≤ (n-1)/2 := by omega
  obtain ⟨G,T,hG,hGc,hGdisj,hT,hTc⟩ := exists_cyclePacking hspan
  obtain ⟨C,hC,hCo,hCm,hCn,hCa,hCb,hCt⟩ := exists_cycleRoutedCore (by omega : 35 ≤ n)
    (by omega : n % 6 = 5) a z b c haz hab hac hzb hzc hbc
  have hK : cycleClasses ⊆ S := by
    intro d hd
    simp only [cycleClasses, Finset.mem_insert, Finset.mem_singleton] at hd
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let U := G ∪ cycleClasses
  have hU : U ⊆ S := Finset.union_subset hG hK
  have hUc : U.card = 3*j+4 := by rw [show U = G ∪ cycleClasses from rfl, Finset.card_union_of_disjoint hGdisj, hGc]; rfl
  let g (d : ℕ) : ℕ := if d ∈ U then 0 else 2
  let need (y : Fin s) : ℕ := if y ∈ yCore then 0 else 1
  have hg : (∑ d ∈ S, g d) = s-4 := by
    have h : (∑ d ∈ S, g d) = ∑ d ∈ S, if d ∉ U then (2 : ℕ) else 0 := by
      exact Finset.sum_congr rfl fun d _ => by by_cases hd : d ∈ U <;> simp [g,hd]
    rw [h, ← Finset.sum_filter, Finset.filter_notMem_eq_sdiff, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset hU, hUc, show S.card = (n-1)/2 by simp [S, Nat.card_Icc]]
    omega
  have hneed : (∑ y : Fin s, need y) = s-4 := by
    have h : (∑ y : Fin s, need y) = ∑ y : Fin s, if y ∉ yCore then (1 : ℕ) else 0 := by
      exact Finset.sum_congr rfl fun y _ => by by_cases hy : y ∈ yCore <;> simp [need,hy]
    rw [h, ← Finset.sum_filter, Finset.filter_notMem_eq_sdiff, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hY, mul_one]
  obtain ⟨pick,hpick,hfiber⟩ := exists_copyDistribution ((n-1)/2) g need (hg.trans hneed.symm)
  let w : (Σ y, Fin (need y)) → Fin s := Sigma.fst
  let B := liftOld (2 • T) + copyFill w (fun i => (pick i : ZMod n)) + C
  have hp0 (i : Σ y, Fin (need y)) : (pick i : ZMod n) ≠ 0 := by
    have hp := Finset.mem_Icc.mp (hpick i)
    exact zmod_natCast_ne_zero hp.1 (by omega)
  have hB : IsTripleSystem B :=
    ((isTripleSystem_liftOld (hT.nsmul 2)).add (isTripleSystem_copyFill w _ hp0)).add hC
  have hOld (x y : ZMod n) (hxy : x ≠ y) : pairMultiplicity B (.inl x) (.inl y) = 2 := by
    have hclasses : (∑ d ∈ cycleClasses, diffCount (d : ZMod n) x y) =
        diffCount 1 x y + diffCount 2 x y + diffCount 3 x y + diffCount 6 x y := by
      rw [cycleClasses, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3,6} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,6} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      ac_rfl
    simp only [B, pairMultiplicity_add, liftOld_inl, pairMultiplicity_nsmul, hTc hxy,
      copyFill_old _ _ hxy, hCo hxy, ← hclasses]
    rw [sum_fiber pick S hpick (fun d => diffCount (d : ZMod n) x y)]
    have hfg : (∑ d ∈ S, (Finset.univ.filter fun i => pick i = d).card * diffCount (d : ZMod n) x y) =
        ∑ d ∈ S, g d * diffCount (d : ZMod n) x y := by
      exact Finset.sum_congr rfl fun d hd => by rw [hfiber d hd]
    rw [hfg]
    rw [add_right_comm, ← mul_add, ← Finset.sum_union hGdisj,
      sum_indicator_classes _ _ hU, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum : (∑ d ∈ S, (2 * ((if d ∈ U then 1 else 0) * diffCount (d : ZMod n) x y) +
        g d * diffCount (d : ZMod n) x y)) = ∑ d ∈ S, 2 * diffCount (d : ZMod n) x y := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ∈ U <;> simp [hd, g]
    rw [hsum, ← Finset.mul_sum, sum_diffCount_odd (by omega) hxy, mul_one]
  have hMix (x : ZMod n) (y : Fin s) : pairMultiplicity B (.inl x) (.inr y) = 2 := by
    simp only [B, pairMultiplicity_add, liftOld_inl_inr, zero_add,
      copyFill_mixed _ _ hp0, hCm]
    change 2 * (Finset.univ.filter fun i : Σ y, Fin (need y) => i.1 = y).card + _ = 2
    rw [card_sigma_fst_fiber]
    by_cases h : y = a ∨ y = z ∨ y = b ∨ y = c <;> simp [need, yCore, h]
  have hNew (x y : Fin s) (hxy : x ≠ y) :
      pairMultiplicity B (.inr x) (.inr y) = cycleEdgeQuota a z b c x y := by
    simp [B, pairMultiplicity_add, liftOld_inr_left, copyFill_new _ _ hxy, hCn hxy]
  let e : ZMod n ⊕ Fin s ≃ Fin n ⊕ Fin s :=
    Equiv.sumCongr (ZMod.finEquiv n).symm.toEquiv (Equiv.refl _)
  have hFin (k : ℕ) (hk : k < n) : (ZMod.finEquiv n).symm (k : ZMod n) = ⟨k,hk⟩ := by
    apply (ZMod.finEquiv n).injective
    rw [RingEquiv.apply_symm_apply]
    have hv : (ZMod.finEquiv n ⟨k,hk⟩).val = k := by cases n <;> first | omega | rfl
    exact (congrArg (fun v : ℕ => (v : ZMod n)) hv).symm.trans (ZMod.natCast_zmod_val _)
  have hF0 : (ZMod.finEquiv n).symm (0 : ZMod n) = ⟨0, by omega⟩ := by
    simpa only [Nat.cast_zero] using hFin 0 (by omega)
  have hF1 : (ZMod.finEquiv n).symm (1 : ZMod n) = ⟨1, by omega⟩ := by
    simpa only [Nat.cast_one] using hFin 1 (by omega)
  have hF2 : (ZMod.finEquiv n).symm (2 : ZMod n) = ⟨2, by omega⟩ := by
    simpa only [Nat.cast_ofNat] using hFin 2 (by omega)
  refine ⟨B.map (Finset.map e.toEmbedding), ⟨(isTripleSystem_map _ _).mpr hB, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    change pairMultiplicity (B.map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = _
    rw [pairMultiplicity_map]
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hOld x y (fun h => hne (congrArg Sum.inl h))
      | inr y => exact hMix x y
    | inr x =>
      cases y with
      | inl y => exact (pairMultiplicity_comm B ..).trans (hMix y x)
      | inr y => exact hNew x y (fun h => hne (congrArg Sum.inr h))
  · exact Multiset.mem_map.mpr ⟨_, Multiset.mem_add.mpr (Or.inr hCa), by simp [e, hF0]⟩
  · exact Multiset.mem_map.mpr ⟨_, Multiset.mem_add.mpr (Or.inr hCb), by simp [e, hF1]⟩
  · exact Multiset.mem_map.mpr ⟨_, Multiset.mem_add.mpr (Or.inr hCt),
      by simp [e, hF0, hF1, hF2]⟩

#print axioms localCycleTwo_base

end SarvateZhang
