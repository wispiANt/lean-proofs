module

public import SarvateZhang.ConsLocal
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace SarvateZhang

section
variable {V : Type*} [DecidableEq V]

def certificateBlocks (triangles : List (List V)) : Blocks V :=
  (triangles.map List.toFinset : List (Finset V))

/-- Every occurrence of an endpoint in this row corresponds to one block
containing the row vertex and that endpoint. -/
def certificateRow (triangles : List (List V)) (x : V) : List V :=
  triangles.flatMap (fun t => if x ∈ t then t.erase x else [])

private theorem count_certificateRow (triangles : List (List V))
    (h : ∀ t ∈ triangles, t.Nodup) {x y : V} (hne : x ≠ y) :
    (certificateRow triangles x).count y = pairMultiplicity (certificateBlocks triangles) x y := by
  induction triangles with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts : ∀ b ∈ ts, b.Nodup := fun b hb => h b (by simp [hb])
    rw [certificateRow, List.flatMap_cons, List.count_append]
    change (if x ∈ t then t.erase x else []).count y + (certificateRow ts x).count y = _
    rw [ih hts]
    have he : certificateBlocks (t :: ts) = {t.toFinset} + certificateBlocks ts := rfl
    rw [he, pairMultiplicity_add]
    have hc : (if x ∈ t then t.erase x else []).count y =
        if x ∈ t ∧ y ∈ t then 1 else 0 := by
      by_cases hx : x ∈ t
      · simp only [hx, ite_true, true_and, List.count_erase_of_ne hne.symm]
        by_cases hy : y ∈ t
        · simp [hy, List.count_eq_one_of_mem ht hy]
        · simp [hy, List.count_eq_zero_of_not_mem hy]
      · simp [hx]
    rw [hc]
    simp only [pairMultiplicity, Multiset.filter_singleton, List.mem_toFinset]
    split <;> simp

end

def decodeLocalCertificate {n s : ℕ} (data : List (List (Fin (n + s)))) :
    List (List (Fin n ⊕ Fin s)) :=
  data.map (List.map finSumFinEquiv.symm)

/-- Verify an entire local fill from precomputed incidence rows. The first
equality checks a row in one pass over the blocks. The second check only
counts entries in the verified row. -/
theorem localFill_of_numberedCertificates {n s k : ℕ} (quota : Fin s → Fin s → ℕ)
    (data : List (List (Fin (n + s))))
    (ht : (decodeLocalCertificate (n := n) data).all
      (fun t => decide (t.Nodup ∧ t.length = 3)) = true)
    (neighborRow : Fin (n + s) → List (Fin (n + s)))
    (hrows : ∀ x : Fin (n + s),
      certificateRow (decodeLocalCertificate (n := n) data) (finSumFinEquiv.symm x) =
        (neighborRow x).map finSumFinEquiv.symm)
    (hcounts : ∀ x y : Fin (n + s), x ≠ y →
      (neighborRow x).count y = localMultiplicity k quota (finSumFinEquiv.symm x)
        (finSumFinEquiv.symm y)) :
    IsLocalFill k quota (certificateBlocks (decodeLocalCertificate data)) := by
  have hvalid (t) (hm : t ∈ decodeLocalCertificate (n := n) data) :
      t.Nodup ∧ t.length = 3 := of_decide_eq_true (List.all_eq_true.mp ht _ hm)
  refine ⟨isTripleSystem_iff_mem.mpr ?_, fun x y hxy => ?_⟩
  · intro b hb
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hb)
    exact (List.toFinset_card_of_nodup (hvalid t ht').1).trans (hvalid t ht').2
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.symm.surjective y
    rw [← count_certificateRow _ (fun t hm => (hvalid t hm).1) hxy, hrows]
    letI : BEq (Fin n ⊕ Fin s) := instBEqOfDecidableEq
    have hmap : ((neighborRow x).map (finSumFinEquiv (m := n) (n := s)).symm).count
        (finSumFinEquiv.symm y) = (neighborRow x).count y := by
      induction neighborRow x with
      | nil => rfl
      | cons z zs ih =>
        simp [List.count_cons, Equiv.apply_eq_iff_eq, ih]
    exact hmap.trans (hcounts x y (fun h => hxy (congrArg finSumFinEquiv.symm h)))

private theorem certificateRow_map {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (data : List (List U)) (x : U) :
    certificateRow (data.map (List.map f)) (f x) = (certificateRow data x).map f := by
  induction data with
  | nil => rfl
  | cons t ts ih =>
    have hm : f x ∈ t.map f ↔ x ∈ t := by simp [f.injective.eq_iff]
    simp only [certificateRow, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    by_cases hx : x ∈ t
    · rw [ite_eq_left (hm.mpr hx), ite_eq_left hx]
      congr 1
      exact (List.map_erase f.injective t).symm
    · simp [hx, hm]

/-- Check the raw vertex labels before transporting the certificates to
the old and new point types. -/
theorem localFill_of_rawCertificates {n s k : ℕ} (quota : Fin s → Fin s → ℕ)
    (data : List (List (Fin (n + s))))
    (ht : data.all (fun t => decide (t.Nodup ∧ t.length = 3)) = true)
    (neighborRow : Fin (n + s) → List (Fin (n + s)))
    (hrows : ∀ x : Fin (n + s), certificateRow data x = neighborRow x)
    (hcounts : ∀ x y : Fin (n + s), x ≠ y →
      (neighborRow x).count y = localMultiplicity k quota (finSumFinEquiv.symm x)
        (finSumFinEquiv.symm y)) :
    IsLocalFill k quota (certificateBlocks (decodeLocalCertificate data)) := by
  let e : Fin (n + s) ↪ Fin n ⊕ Fin s := finSumFinEquiv.symm.toEmbedding
  refine localFill_of_numberedCertificates quota data ?_ neighborRow ?_ hcounts
  · apply List.all_eq_true.mpr
    intro u hu
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hu
    have h : t.Nodup ∧ t.length = 3 := of_decide_eq_true (List.all_eq_true.mp ht _ hmem)
    exact decide_eq_true ⟨h.1.map e.injective, (List.length_map (as := t) e).trans h.2⟩
  · intro x
    change certificateRow (data.map (List.map e)) (e x) = (neighborRow x).map e
    rw [certificateRow_map, hrows]

#print axioms localFill_of_numberedCertificates

end SarvateZhang
