module

public import SarvateZhang.LocalCertificate
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- Place the count for each slot in its own base-(2^bits) digit. -/
def packVector {r : ℕ} (bits : ℕ) (f : Fin r → ℕ) : ℕ :=
  (List.ofFn fun i => f i <<< (bits * i.val)).sum

def packIndices {r : ℕ} (bits : ℕ) (L : List (Fin r)) : ℕ :=
  (L.map fun i => 1 <<< (bits * i.val)).sum

private theorem packVector_eq_ofDigits {r : ℕ} (bits : ℕ) (f : Fin r → ℕ) :
    packVector bits f = Nat.ofDigits (2^bits) (List.ofFn f) := by
  rw [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn]
  simp [packVector, Nat.shiftLeft_eq, pow_mul, List.sum_ofFn]

private theorem packIndices_eq_counts {r : ℕ} (bits : ℕ) (L : List (Fin r)) :
    packIndices bits L = packVector bits (fun i => L.count i) := by
  simp only [packVector, Nat.shiftLeft_eq, List.sum_ofFn]
  induction L with
  | nil => simp [packIndices]
  | cons x L ih =>
    rw [show packIndices bits (x :: L) = (1 <<< (bits * x.val)) + packIndices bits L from by
      simp [packIndices], ih]
    have h (i : Fin r) : (x :: L).count i * 2 ^ (bits * i.val) =
        (if x = i then 2 ^ (bits * i.val) else 0) + L.count i * 2 ^ (bits * i.val) := by
      by_cases h : x = i
      · subst x
        simp [List.count_cons, Nat.add_mul, Nat.add_comm]
      · simp [List.count_cons, h, Ne.symm h]
    simp [h, Finset.sum_add_distrib, eq_comm, Nat.one_shiftLeft]

/-- An equality of packed counts determines each individual count once
all counts are below the base. -/
theorem counts_of_packIndices_eq {r bits : ℕ} (hbits : 0 < bits) (L : List (Fin r))
    (f : Fin r → ℕ) (hL : L.length < 2^bits) (hf : ∀ i, f i < 2^bits)
    (he : packIndices bits L = packVector bits f) : ∀ i, L.count i = f i := by
  rw [packIndices_eq_counts, packVector_eq_ofDigits, packVector_eq_ofDigits] at he
  have hh := Nat.ofDigits_inj_of_len_eq (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : bits ≠ 0))
    (by simp : (List.ofFn fun i : Fin r => L.count i).length = (List.ofFn f).length)
    (by
      intro k hk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      exact List.count_le_length.trans_lt hL)
    (by
      intro k hk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      exact hf i) he
  exact congrFun (List.ofFn_injective hh)

def trianglePairEvents {r : ℕ} (t : List (Fin r)) : List (Fin (r*r)) :=
  t.flatMap fun x => (t.erase x).map fun y => finProdFinEquiv (x, y)

private theorem count_trianglePairEvents {r : ℕ} (t : List (Fin r)) (ht : t.Nodup) (x y : Fin r) :
    (trianglePairEvents t).count (finProdFinEquiv (x, y)) =
      (if x ∈ t then t.erase x else []).count y := by
  rw [trianglePairEvents, List.count_flatMap]
  have hmap (a : Fin r) (L : List (Fin r)) :
      (L.map (fun b => finProdFinEquiv (a, b))).count (finProdFinEquiv (x, y)) =
        if a = x then L.count y else 0 := by
    by_cases ha : a = x
    · subst a
      induction L with
      | nil => simp
      | cons b L ih =>
        simp [List.count_cons, ih]
    · induction L with
      | nil => simp [ha]
      | cons b L ih =>
        simp [List.count_cons, ih, ha, Ne.symm ha]
  have hmap' (a : Fin r) :
      (List.map (fun b => finProdFinEquiv (a, b)) (t.erase a)).count (finProdFinEquiv (x, y)) =
        if a = x then (t.erase x).count y else 0 := by
    rw [hmap]
    split_ifs with h
    · rw [h]
    · rfl
  have hsum (L : List (Fin r)) (k : ℕ) :
      (L.map fun a => if a = x then k else 0).sum = L.count x * k := by
    induction L with
    | nil => simp
    | cons a L ih =>
      by_cases h : a = x
      · subst a
        simp [List.count_cons, ih, Nat.add_mul, Nat.add_comm]
      · simp [h, Ne.symm h, List.count_cons, ih]
  simp only [Function.comp_def, hmap', hsum, List.Nodup.count ht]
  split_ifs <;> simp

/-- Packed pair incidences of a certificate, computed in short pieces. -/
def packedTriangles {r : ℕ} (bits : ℕ) (chunks : List (List (List (Fin r)))) : ℕ :=
  (chunks.map fun data => packIndices bits (data.flatMap trianglePairEvents)).sum

private theorem packedTriangles_flatten {r : ℕ} (bits : ℕ) (chunks : List (List (List (Fin r)))) :
    packedTriangles bits chunks = packIndices bits (chunks.flatten.flatMap trianglePairEvents) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [packedTriangles, List.map_cons, List.sum_cons, List.flatten_cons,
      List.flatMap_append] at ih ⊢
    rw [ih]
    simp [packIndices, List.sum_append]

/-- Check a local witness by a packed equality on all pair incidences. -/
theorem localFill_of_packedCertificates {n s k bits : ℕ} (quota : Fin s → Fin s → ℕ)
    (chunks : List (List (List (Fin (n + s)))))
    (hbits : 0 < bits) (hk : k < 2^bits) (hq : ∀ x y, quota x y < 2^bits)
    (ht : chunks.flatten.all (fun t => decide (t.Nodup ∧ t.length = 3)) = true)
    (hlen : (chunks.flatten.flatMap trianglePairEvents).length < 2^bits)
    (he : packedTriangles bits chunks = packVector bits (fun i : Fin ((n+s)*(n+s)) =>
      let a : Fin (n+s) × Fin (n+s) := finProdFinEquiv.symm i
      if a.1 = a.2 then 0 else localMultiplicity k quota (finSumFinEquiv.symm a.1) (finSumFinEquiv.symm a.2))) :
    IsLocalFill k quota (certificateBlocks (decodeLocalCertificate chunks.flatten)) := by
  let f (i : Fin ((n+s)*(n+s))) :=
    let a := finProdFinEquiv.symm i
    if a.1 = a.2 then 0 else localMultiplicity k quota (finSumFinEquiv.symm a.1) (finSumFinEquiv.symm a.2)
  have hf (i) : f i < 2^bits := by
    unfold f
    dsimp only
    split
    · exact Nat.two_pow_pos _
    · rcases finSumFinEquiv.symm (finProdFinEquiv.symm i).1 with x | x <;>
        rcases finSumFinEquiv.symm (finProdFinEquiv.symm i).2 with y | y
      all_goals first | exact hk | exact hq _ _
  rw [packedTriangles_flatten] at he
  have hcount := counts_of_packIndices_eq hbits (chunks.flatten.flatMap trianglePairEvents) f hlen hf he
  refine localFill_of_rawCertificates quota chunks.flatten ht (certificateRow chunks.flatten) (fun _ => rfl) ?_
  intro x y hxy
  have hc := hcount (finProdFinEquiv (x, y))
  simp only [f, Equiv.symm_apply_apply, hxy, ite_false] at hc
  rw [← hc]
  simp only [certificateRow, List.count_flatMap, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t htMem
  have h : t.Nodup := (of_decide_eq_true (List.all_eq_true.mp ht _ htMem) : t.Nodup ∧ t.length = 3).1
  exact (count_trianglePairEvents t h x y).symm

#print axioms localFill_of_packedCertificates

end SarvateZhang
