module

public import SarvateZhang.CycleTwo
public import SarvateZhang.UniformMatchingThree
public import SarvateZhang.FillsTwo
import all SarvateZhang.FillsTwo

@[expose] public section

namespace SarvateZhang

set_option maxHeartbeats 1200000 in
private theorem starCycle_quota {s : ℕ} [NeZero s] (hs : s % 2 = 0) (hs5 : 5 ≤ s)
    (x y : Fin s) :
    ((if starPartner hs (by omega) x = y then 1 else 0) + cycleEdgeQuota 1 4 2 0 x y) -
      tradeFreed 1 2 4 x y = Shape.star.mult x.val y.val := by
  rw [star_mult]
  have hv0 : (0 : Fin s).val = 0 := by simp
  have hv1 : (1 : Fin s).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < s)]
  have hv2 : (2 : Fin s).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < s)]
  have hv4 : (4 : Fin s).val = 4 := by simp [Nat.mod_eq_of_lt (by omega : 4 < s)]
  simp only [cycleEdgeQuota, edgeMult_coe, List.countP_cons, List.countP_nil, Prod.fst, Prod.snd,
    tradeFreed, StarEdge, Fin.ext_iff, starPartner, Alloc.flipFin, hv0, hv1, hv2, hv4]
  by_cases hx : x.val < 5
  · by_cases hy : y.val < 5
    · interval_cases hxi : x.val <;> interval_cases hyi : y.val <;> simp [hxi, hyi]
    · have hy0 : y.val ≠ 0 := by omega
      have hy1 : y.val ≠ 1 := by omega
      have hy2 : y.val ≠ 2 := by omega
      have hy3 : y.val ≠ 3 := by omega
      have hy4 : y.val ≠ 4 := by omega
      interval_cases hxi : x.val <;> simp [hxi, hy0, hy1, hy2, hy3, hy4, eq_comm] <;>
        split_ifs <;> omega
  · have hx0 : x.val ≠ 0 := by omega
    have hx1 : x.val ≠ 1 := by omega
    have hx2 : x.val ≠ 2 := by omega
    have hx3 : x.val ≠ 3 := by omega
    have hx4 : x.val ≠ 4 := by omega
    have hx' : ¬ x.val < 4 := by omega
    have hp : ((if x.val % 2 = 0 then x.val + 1 else x.val - 1) = y.val) ↔
        4 ≤ x.val ∧ 4 ≤ y.val ∧ x.val ≠ y.val ∧ x.val / 2 = y.val / 2 := by
      split_ifs <;> omega
    simp [hx0, hx1, hx2, hx3, hx4, Ne.symm hx0, Ne.symm hx1, Ne.symm hx2,
      Ne.symm hx3, Ne.symm hx4, hx', hp]

set_option maxHeartbeats 1000000 in
/-- A trade on the matching edge and two edges of the cycle yields a star. -/
theorem localStarFive_zero_base {n s j : ℕ} [NeZero n] [NeZero s]
    (hs : s % 6 = 0) (hs30 : 30 ≤ s) (hn : n = s+5+6*j) (hj : 3*j ≤ s) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 5 (fun x y : Fin s => Shape.star.mult x.val y.val) B := by
  classical
  let p := starPartner (s := s) (by omega) (by omega)
  have hval (k : ℕ) (hk : k < s) : (OfNat.ofNat k : Fin s).val = k := Nat.mod_eq_of_lt hk
  have hold (k : ℕ) (hk : k < n) : (OfNat.ofNat k : Fin n).val = k := Nat.mod_eq_of_lt hk
  have hz (i j : ℕ) (hi : i < s) (hj : j < s) (h : i ≠ j) :
      (OfNat.ofNat i : Fin s) ≠ OfNat.ofNat j := by
    intro he
    exact h (by simpa only [hval i hi,hval j hj] using congrArg Fin.val he)
  have ho (i j : ℕ) (hi : i < n) (hj : j < n) (h : i ≠ j) :
      (OfNat.ofNat i : Fin n) ≠ OfNat.ofNat j := by
    intro he
    exact h (by simpa only [hold i hi,hold j hj] using congrArg Fin.val he)
  have h12 : (1 : Fin s) ≠ 2 := hz 1 2 (by omega) (by omega) (by decide)
  have h14 : (1 : Fin s) ≠ 4 := hz 1 4 (by omega) (by omega) (by decide)
  have h24 : (2 : Fin s) ≠ 4 := hz 2 4 (by omega) (by omega) (by decide)
  have hp12 : p 1 = 2 := Fin.ext (by
    simp only [p, starPartner, hval 1 (by omega), hval 2 (by omega), ite_eq_left (by decide : (1 : ℕ) < 4)])
  obtain ⟨A,hA⟩ := localMatchingThree_relabel (by omega)
    (localMatchingThree_zero (n := n) hs hs30 (by omega) (by omega)) p
    (starPartner_involutive _ _) (starPartner_ne _ _)
  obtain ⟨u,hu⟩ := hA.matchingAnchor h12 hp12
  obtain ⟨D,hD,h0,h1,h2⟩ := localCycleTwo_base hs hs30 hn hj 1 4 2 0 h14 h12
    (hz 1 0 (by omega) (by omega) (by decide)) h24.symm
    (hz 4 0 (by omega) (by omega) (by decide)) (hz 2 0 (by omega) (by omega) (by decide))
  have hf (k : ℕ) (hk : k < n) : (⟨k,hk⟩ : Fin n) = OfNat.ofNat k :=
    Fin.ext (hold k hk).symm
  simp only [hf] at h0 h1 h2
  let e := Equiv.swap (2 : Fin n) u
  let v := e 1
  let w := e 0
  have he : e 2 = u := Equiv.swap_apply_left ..
  have huv : u ≠ v := fun h => ho 2 1 (by omega) (by omega) (by decide) (e.injective (he.trans h))
  have huw : u ≠ w := fun h => ho 2 0 (by omega) (by omega) (by decide) (e.injective (he.trans h))
  have hvw : v ≠ w := fun h => ho 1 0 (by omega) (by omega) (by decide) (e.injective h)
  let eb := (Equiv.sumCongr e (Equiv.refl (Fin s))).toEmbedding
  let B := D.map (Finset.map eb)
  have hB : IsLocalFill 2 (cycleEdgeQuota 1 4 2 0) B := hD.relabelBoth e (Equiv.refl _) (by simp)
  let X : Finset (Fin n ⊕ Fin s) := {.inl v, .inr 2, .inr 4}
  let Y : Finset (Fin n ⊕ Fin s) := {.inl w, .inr 4, .inr 1}
  let Z : Finset (Fin n ⊕ Fin s) := {.inl u, .inl v, .inl w}
  have hX : X ∈ B := Multiset.mem_map.mpr ⟨_,h1,by
    simp only [X, eb, v, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto⟩
  have hY : Y ∈ B := Multiset.mem_map.mpr ⟨_,h0,by
    simp only [Y, eb, w, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto⟩
  have hZ : Z ∈ B := Multiset.mem_map.mpr ⟨_,h2,by
    simp only [Z, eb, v, w, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    change ({.inl w, .inl v, .inl (e 2)} : Finset (Fin n ⊕ Fin s)) = _
    rw [he]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto⟩
  have hXY : X ≠ Y := by
    intro h
    have hmem : (Sum.inr (2 : Fin s) : Fin n ⊕ Fin s) ∈ X := by simp [X]
    rw [h] at hmem
    simpa [Y, h24, h12.symm] using hmem
  have hXZ : X ≠ Z := by
    intro h
    have hm : (Sum.inr (2 : Fin s) : Fin n ⊕ Fin s) ∈ X := by simp [X]
    simpa [h, Z] using hm
  have hYZ : Y ≠ Z := by
    intro h
    have hm : (Sum.inr (4 : Fin s) : Fin n ⊕ Fin s) ∈ Y := by simp [Y]
    simpa [h, Z] using hm
  have hThree : ({X,Y,Z} : Blocks (Fin n ⊕ Fin s)) ≤ B := by
    apply (Multiset.le_iff_subset (by simp [hXY,hXZ,hYZ])).mpr
    intro t ht
    change t ∈ Multiset.cons X (Multiset.cons Y {Z}) at ht
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · exact hX
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · exact hY
    · exact (Multiset.mem_singleton.mp ht).symm ▸ hZ
  have hle : tradeOld (.inl u) (.inl v) (.inl w) (.inr (1 : Fin s)) (.inr 2) (.inr 4) ≤ A+B :=
    add_le_add (Multiset.singleton_le.mpr hu) hThree
  have hd : ([.inl u, .inl v, .inl w, .inr 1, .inr 2, .inr 4] : List (Fin n ⊕ Fin s)).Nodup := by
    simp [huv,huw,hvw,h12,h14,h24]
  have hAB := hA.add hB (k := 5) (by decide) (fun _ _ => rfl)
  exact ⟨_, by
    simpa only [p, starCycle_quota (by omega : s % 2 = 0) (by omega : 5 ≤ s)] using
      hAB.removeNewTriangle u v w 1 2 4 hd hle⟩

theorem localStarFive_zero {n s : ℕ} [NeZero s] (hs : s % 6 = 0) (hs30 : 30 ≤ s)
    (hn : n % 6 = 5) (hsize : s + 5 ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 5 (fun x y : Fin s => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases_six (n₀ := s+5) (by omega) ?_ n hsize (by omega)
  intro j hj
  letI : NeZero (s+5+6*j) := ⟨by omega⟩
  exact localStarFive_zero_base hs hs30 rfl (by omega)

#print axioms localStarFive_zero

end SarvateZhang
