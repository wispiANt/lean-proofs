module

public import SarvateZhang.FillsFour
public import SarvateZhang.LocalTrade

@[expose] public section

namespace SarvateZhang

private def starPartner {s : ℕ} (hs : s % 2 = 0) (hs4 : 4 ≤ s) (x : Fin s) : Fin s :=
  ⟨if x.val < 4 then 3 - x.val else (Alloc.flipFin hs x).val, by
    split
    · omega
    · exact (Alloc.flipFin hs x).isLt⟩

private theorem starPartner_involutive {s : ℕ} (hs : s % 2 = 0) (hs4 : 4 ≤ s) :
    Function.Involutive (starPartner hs hs4) := by
  intro x
  apply Fin.ext
  simp only [starPartner, Alloc.flipFin]
  split_ifs <;> omega

private theorem starPartner_ne {s : ℕ} (hs : s % 2 = 0) (hs4 : 4 ≤ s) (x : Fin s) :
    starPartner hs hs4 x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [starPartner, Alloc.flipFin] at hv
  split_ifs at hv <;> omega

set_option maxHeartbeats 1200000 in
private theorem starPartner_quota {s : ℕ} [NeZero s] (hs : s % 2 = 0) (hs4 : 4 ≤ s)
    (x y : Fin s) :
    (if starPartner hs hs4 x = y then 1 else 0) +
        doubleEdgeQuota 2 0 x y + doubleEdgeQuota 0 1 x y - tradeFreed 1 2 0 x y =
      Shape.star.mult x.val y.val := by
  rw [star_mult]
  have hv0 : (0 : Fin s).val = 0 := by simp
  have hv1 : (1 : Fin s).val = 1 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < s)]
  have hv2 : (2 : Fin s).val = 2 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < s)]
  simp only [doubleEdgeQuota, tradeFreed, StarEdge, Fin.ext_iff, starPartner, Alloc.flipFin, hv0, hv1, hv2]
  by_cases hx : x.val < 4
  · by_cases hy : y.val < 4
    · interval_cases hxi : x.val <;> interval_cases hyi : y.val <;> simp [hxi, hyi]
    · have hy0 : y.val ≠ 0 := by omega
      have hy1 : y.val ≠ 1 := by omega
      have hy2 : y.val ≠ 2 := by omega
      have hy3 : y.val ≠ 3 := by omega
      have hh : 3 - x.val ≠ y.val := by omega
      have hx4 : ¬4 ≤ x.val := by omega
      simp [hx, hh, hy0, hy1, hy2, hy3, hx4]
  · have hn : ¬ (x.val = 0 ∧ (y.val = 1 ∨ y.val = 2 ∨ y.val = 3)) := by omega
    have hn' : ¬ (y.val = 0 ∧ (x.val = 1 ∨ x.val = 2 ∨ x.val = 3)) := by omega
    simp only [ite_eq_right hx, hn, hn', false_or]
    have hno0 : x.val ≠ 0 := by omega
    have hno1 : x.val ≠ 1 := by omega
    have hno2 : x.val ≠ 2 := by omega
    simp only [hno0, hno1, hno2, false_and, false_or, ite_false, add_zero, Nat.sub_zero]
    have hp : ((if x.val % 2 = 0 then x.val + 1 else x.val - 1) = y.val) ↔
        4 ≤ x.val ∧ 4 ≤ y.val ∧ x.val ≠ y.val ∧ x.val / 2 = y.val / 2 := by
      split_ifs <;> omega
    rw [if_congr hp rfl rfl]

/-- Two anchored double-edge fills at index two turn an index-one matching
into a star at index five. -/
theorem localStarFive_of_anchoredDouble {n s : ℕ} [NeZero n] [NeZero s]
    (hs : s % 6 = 2) (hs8 : 8 ≤ s) (hn : n % 6 = 5) (hnsize : s + 3 ≤ n)
    (hbase : ∃ D : Blocks (Fin n ⊕ Fin s), IsLocalFill 2 (doubleEdgeQuota 0 1) D ∧
      ({.inl 0, .inr 0, .inr 1} : Finset (Fin n ⊕ Fin s)) ∈ D ∧
      ({.inl 0, .inl 1, .inl 2} : Finset (Fin n ⊕ Fin s)) ∈ D) :
    ∃ B : Blocks (Fin n ⊕ Fin s),
      IsLocalFill 5 (fun x y : Fin s => Shape.star.mult x.val y.val) B := by
  classical
  let p := starPartner (s := s) (by omega) (by omega)
  have hv0 : (0 : Fin s).val = 0 := by simp
  have hv1 : (1 : Fin s).val = 1 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < s)]
  have hv2 : (2 : Fin s).val = 2 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < s)]
  have hn0 : (0 : Fin n).val = 0 := by simp
  have hn1 : (1 : Fin n).val = 1 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hn2 : (2 : Fin n).val = 2 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < n)]
  have h01 : (0 : Fin n) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have h02 : (0 : Fin n) ≠ 2 := fun h => by have := congrArg Fin.val h; omega
  have h21 : (2 : Fin n) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have h01s : (0 : Fin s) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have h02s : (0 : Fin s) ≠ 2 := fun h => by have := congrArg Fin.val h; omega
  have h21s : (2 : Fin s) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have hp12 : p 1 = 2 := Fin.ext (by
    simp only [p, starPartner, hv1, hv2, ite_eq_left (by decide : (1 : ℕ) < 4)])
  obtain ⟨A, hA⟩ := oneMatching hn hs hnsize p (starPartner_involutive (by omega) (by omega))
    (starPartner_ne (by omega) (by omega))
  obtain ⟨a, ha⟩ := hA.matchingAnchor h21s.symm hp12
  obtain ⟨D, hD, hanchor, hcore⟩ := hbase
  let e : Equiv.Perm (Fin n) := Equiv.swap 1 a
  let b := e 0
  let c := e 2
  have e1 : e 1 = a := Equiv.swap_apply_left ..
  have hab : a ≠ b := fun h => h01 (e.injective (e1.trans h).symm)
  have hac : a ≠ c := fun h => h21 (e.injective (e1.trans h).symm)
  have hbc : b ≠ c := fun h => h02 (e.injective h)
  let f : Equiv.Perm (Fin s) := (Equiv.swap 0 2).trans (Equiv.swap 1 0)
  have f0 : f 0 = 2 := by
    change Equiv.swap 1 0 (Equiv.swap 0 2 0) = 2
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h21s h02s.symm]
  have f1 : f 1 = 0 := by
    change Equiv.swap 1 0 (Equiv.swap 0 2 1) = 0
    rw [Equiv.swap_apply_of_ne_of_ne h01s.symm h21s.symm, Equiv.swap_apply_left]
  let eb := (Equiv.sumCongr e f).toEmbedding
  let g : Equiv.Perm (Fin n) := Equiv.swap 0 c
  let ec := (Equiv.sumCongr g (Equiv.refl (Fin s))).toEmbedding
  let B := D.map (Finset.map eb)
  let C := D.map (Finset.map ec)
  have hB : IsLocalFill 2 (doubleEdgeQuota 2 0) B :=
    hD.relabelBoth e f (fun x y => by simp [doubleEdgeQuota, ← f0, ← f1, f.injective.eq_iff])
  have hC : IsLocalFill 2 (doubleEdgeQuota 0 1) C :=
    hD.relabelBoth g (Equiv.refl _) (by simp)
  have hb : ({.inl b, .inr 2, .inr 0} : Finset (Fin n ⊕ Fin s)) ∈ B := by
    apply Multiset.mem_map.mpr
    refine ⟨_, hanchor, ?_⟩
    simp [eb, b, f0, f1]
  have hc : ({.inl c, .inr 0, .inr 1} : Finset (Fin n ⊕ Fin s)) ∈ C := by
    apply Multiset.mem_map.mpr
    refine ⟨_, hanchor, ?_⟩
    simp [ec, g, Equiv.swap_apply_of_ne_of_ne, Sum.inr_ne_inl]
  have hbcCore : ({.inl a, .inl b, .inl c} : Finset (Fin n ⊕ Fin s)) ∈ B := by
    apply Multiset.mem_map.mpr
    refine ⟨_, hcore, ?_⟩
    simp [eb, b, c, e1, Finset.insert_comm]
  let u : Finset (Fin n ⊕ Fin s) := {.inl b, .inr 2, .inr 0}
  let v : Finset (Fin n ⊕ Fin s) := {.inl a, .inl b, .inl c}
  have huv : u ≠ v := by
    intro he
    have hm : (Sum.inr (2 : Fin s) : Fin n ⊕ Fin s) ∈ u := by simp [u]
    rw [he] at hm
    simp [v] at hm
  have htwo : ({u, v} : Blocks (Fin n ⊕ Fin s)) ≤ B := by
    apply (Multiset.le_iff_subset (by simp [huv])).mpr
    intro t ht
    change t ∈ Multiset.cons u {v} at ht
    rcases Multiset.mem_cons.mp ht with rfl | hv
    · exact hb
    · exact (Multiset.mem_singleton.mp hv).symm ▸ hbcCore
  have hle : tradeOld (.inl a) (.inl b) (.inl c) (.inr 1) (.inr 2) (.inr 0) ≤ A + B + C := by
    let tA : Finset (Fin n ⊕ Fin s) := {.inl a, .inr 1, .inr 2}
    let tC : Finset (Fin n ⊕ Fin s) := {.inl c, .inr 0, .inr 1}
    have hh := add_le_add (add_le_add (Multiset.singleton_le.mpr ha) htwo)
      (Multiset.singleton_le.mpr hc)
    convert hh using 1
    rw [tradeOld]
    change Multiset.cons tA (Multiset.cons u (Multiset.cons tC (Multiset.cons v 0))) =
      Multiset.cons tA (Multiset.cons u (Multiset.cons v (Multiset.cons tC 0)))
    rw [Multiset.cons_swap tC v 0]
  have hdistinct : ([.inl a, .inl b, .inl c, .inr 1, .inr 2, .inr 0] :
      List (Fin n ⊕ Fin s)).Nodup := by
    simp [hab, hac, hbc, h21s.symm, h01s.symm, h02s.symm]
  have hAB := hA.add hB (k := 3) (by decide) (fun _ _ => rfl)
  have hABC := hAB.add hC (k := 5) (by decide) (fun _ _ => rfl)
  exact ⟨_, by
    simpa only [p, starPartner_quota] using hABC.removeNewTriangle a b c 1 2 0 hdistinct hle⟩

#print axioms localStarFive_of_anchoredDouble

end SarvateZhang
