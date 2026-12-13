module

public import SarvateZhang.NearStarPairing
public import SarvateZhang.ShortTriangleOrbit
public import Mathlib.Data.Finset.Powerset
import all SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private def holeFourTriples : Blocks (Fin 4) :=
  ((Finset.univ : Finset (Fin 4)).powersetCard 3).val

private theorem holeFourTriples_valid : IsTripleSystem holeFourTriples := by
  unfold holeFourTriples IsTripleSystem
  decide +kernel

private theorem holeFourTriples_counts :
    ∀ x y : Fin 4, x ≠ y → pairMultiplicity holeFourTriples x y = 2 := by
  unfold holeFourTriples pairMultiplicity
  decide +kernel

private theorem exists_shortOrbit_reorder {n d : ℕ} [NeZero n] (h : n = 3*d) (hd : 1 ≤ d) :
    ∃ R : Blocks (ZMod n), IsTripleSystem R ∧ ∀ x y : ZMod n,
      x ≠ y → pairMultiplicity R x y = diffCount (d : ZMod n) x y := by
  subst n
  exact exists_shortTriangleOrbit d hd

/-- Two cyclic near pairings with the complementary differences yield
the index-two star layer of halved deficit one. -/
theorem starPartition_indexTwo_one_of_pairings {s r : ℕ} (hs : s = 6*r+4) (hr : 4 ≤ r)
    (hbase : ∃ A B : NearStarPairing (3*r), NearStarPairingBalance r A B) :
    NewPairPartition 2 s (2*(s-4)) (· = .star) := by
  let m := 3*r
  let q := 2*m
  have hq : q = s-4 := by omega
  letI : NeZero q := ⟨by omega⟩
  let V := ZMod q ⊕ Fin 4
  let e : V ≃ Fin s := Fintype.equivOfCardEq (by
    change Fintype.card (ZMod q ⊕ Fin 4) = Fintype.card (Fin s)
    simp only [Fintype.card_sum, ZMod.card, Fintype.card_fin]
    omega)
  obtain ⟨A,B,hAB⟩ := hbase
  have hc : Fintype.card (ZMod q) = 2*Fintype.card (Fin (m-1))+2 := by
    rw [ZMod.card,Fintype.card_fin]
    omega
  obtain ⟨X,hX,hXold,hXmix,hXhole⟩ := exists_developedStarBase (by omega : s%2=0) (by omega)
    e A hc
  obtain ⟨Y,hY,hYold,hYmix,hYhole⟩ := exists_developedStarBase (by omega : s%2=0) (by omega)
    e B hc
  obtain ⟨R',hR',hR'c⟩ := exists_shortOrbit_reorder (n := q) (d := 2*r) (by ring) (by omega)
  let J : Fin 4 ↪ V := Function.Embedding.inr
  let S : Blocks V := liftOld R' + holeFourTriples.map (Finset.map J)
  have hS : IsTripleSystem S := (isTripleSystem_liftOld hR').add ((isTripleSystem_map _ _).mpr holeFourTriples_valid)
  have hnot (x : ZMod q) : (Sum.inl x : V) ∉ Set.range J := by
    rintro ⟨i,hi⟩
    cases hi
  let F : ZMod q ↪ V := Function.Embedding.inl
  have hnot' (x : Fin 4) : (Sum.inr x : V) ∉ Set.range F := by
    rintro ⟨i,hi⟩
    cases hi
  have hS_old {x y : ZMod q} (hxy : x ≠ y) :
      pairMultiplicity S (.inl x) (.inl y) = diffCount ((2*r : ℕ) : ZMod q) x y := by
    rw [show S = _ from rfl, pairMultiplicity_add, pairMultiplicity_map_of_not_mem_range J _ (hnot x), add_zero]
    change pairMultiplicity (R'.map (Finset.map F)) (F x) (F y) = _
    rw [pairMultiplicity_map, hR'c _ _ hxy]
  have hS_mix (x : ZMod q) (y : Fin 4) : pairMultiplicity S (.inl x) (.inr y) = 0 := by
    rw [show S = _ from rfl, pairMultiplicity_add, pairMultiplicity_map_of_not_mem_range J _ (hnot x), add_zero,
      pairMultiplicity_comm]
    exact pairMultiplicity_map_of_not_mem_range F R' (hnot' y) (.inl x)
  have hS_hole {x y : Fin 4} (hxy : x ≠ y) : pairMultiplicity S (.inr x) (.inr y) = 2 := by
    change pairMultiplicity (R'.map (Finset.map F) + holeFourTriples.map (Finset.map J)) (J x) (J y) = 2
    rw [pairMultiplicity_add, pairMultiplicity_map_of_not_mem_range F R' (show J x ∉ Set.range F from hnot' x) (J y), zero_add,
      pairMultiplicity_map,holeFourTriples_counts _ _ hxy]
  let AX : Multiset (Alloc s) := (Finset.univ : Finset (ZMod q)).val.map X
  let AY : Multiset (Alloc s) := (Finset.univ : Finset (ZMod q)).val.map Y
  refine ⟨AX + AY, S.map (Finset.map e.toEmbedding), by simp [AX,AY,ZMod.card,hq,two_mul], ?_, ?_,
    (isTripleSystem_map _ _).mpr hS, ?_⟩
  · intro C hC
    rcases Multiset.mem_add.mp hC with hx | hy
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      exact (hX i).1
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
      exact (hY i).1
  · intro C hC
    rcases Multiset.mem_add.mp hC with hx | hy
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      exact (hX i).2
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
      exact (hY i).2
  · intro x y hxy
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    simp only [AX,AY,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Function.comp_def]
    change ((∑ c, (X c).mult (e x) (e y)) + (∑ c, (Y c).mult (e x) (e y))) +
      pairMultiplicity (S.map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = 2
    rw [pairMultiplicity_map]
    rcases x with x | x <;> rcases y with y | y
    · have hd : x ≠ y := fun h => hne (congrArg Sum.inl h)
      rw [hXold hd,hYold hd,hS_old hd]
      change pairingSum A (fun d => diffCount d x y) + pairingSum B (fun d => diffCount d x y) +
        diffCount ((2*r : ℕ) : ZMod q) x y = 2
      rw [hAB]
      have he := sum_diffCount_even (n := q) (by omega) (by omega) hd
      have hm2 : q/2=m := by omega
      rw [hm2] at he
      have hz : (m : ZMod q)+(m : ZMod q) = 0 := by
        have h := ZMod.natCast_self q
        change ((2*m : ℕ) : ZMod q)=0 at h
        push_cast at h
        linear_combination h
      have hpair : ((m : ℕ) : ZMod q) = y-x ↔ ((m : ℕ) : ZMod q) = x-y := by
        constructor <;> intro h <;> linear_combination hz-h
      change 2*(∑ d ∈ Finset.Icc 1 (m-1), diffCount (d : ZMod q) x y) + diffCount (m : ZMod q) x y = _
      have hdc : diffCount (m : ZMod q) x y =
          (if (m : ZMod q) = y-x then 1 else 0) + (if (m : ZMod q) = x-y then 1 else 0) := rfl
      have hi : (if (m : ZMod q) = x-y then (1 : ℕ) else 0) =
          if (m : ZMod q) = y-x then 1 else 0 := if_congr hpair.symm rfl rfl
      have ht : diffCount (m : ZMod q) x y = 2*(if (m : ZMod q) = y-x then 1 else 0) :=
        hdc.trans ((congrArg (_ + ·) hi).trans (two_mul _).symm)
      calc
        _ = 2*((∑ d ∈ Finset.Icc 1 (m-1), diffCount (d : ZMod q) x y) +
            (if (m : ZMod q) = y-x then 1 else 0)) := by rw [ht,Nat.mul_add]
        _ = 2*1 := congrArg (2*·) he
        _ = 2 := rfl
    · rw [hXmix,hYmix,hS_mix]
    · simp only [Alloc.mult_comm _ (e (.inr x)),pairMultiplicity_comm S (Sum.inr x),hXmix,hYmix,hS_mix]
    · rw [hXhole,hYhole,hS_hole (fun h => hne (congrArg Sum.inr h))]

#print axioms starPartition_indexTwo_one_of_pairings

end SarvateZhang
