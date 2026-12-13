module

public import SarvateZhang.FastKernelCertificate
public import SarvateZhang.PackedCertificate
import all SarvateZhang.PackedCertificate

@[expose] public section

namespace SarvateZhang

variable {s : ℕ}

def edgeSlots (e : Fin s × Fin s) : List (Fin (s*s)) :=
  [finProdFinEquiv e, finProdFinEquiv e.swap]

private theorem count_slots (x y : Fin s) (h : x ≠ y) (l : List (Fin s × Fin s)) :
    (l.flatMap edgeSlots).count (finProdFinEquiv (x,y)) =
      (l.flatMap (edgeNeighbor x)).count y := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append, ih]
    by_cases ha : a = x
    · subst a
      simp [edgeSlots, edgeNeighbor, List.count_cons, h]
    · by_cases hb : b = x
      · subst b
        simp [edgeSlots, edgeNeighbor, List.count_cons, ha, Ne.symm ha]
      · simp [edgeSlots, edgeNeighbor, ha, hb]

def allocSlots (a : Alloc s) : List (Fin (s*s)) :=
  (((a.shape.natEdges s).filterMap (Shape.toFinPair s)).map
    (Prod.map a.row a.row)).flatMap edgeSlots

variable [NeZero s] {bits : ℕ} {sh : Shape}

def rowSlots (sh : Shape) (rows : List (List (Fin s))) : List (Fin (s*s)) :=
  (allocationList sh rows).flatMap allocSlots

/-- A batch records its number of allocations, event count and base-2^bits sum.
The length bound used to exclude carries is checked on the total. -/
def RowAudit (sh : Shape) (bits : ℕ) (rows : List (List (Fin s))) (m n p : ℕ) : Prop :=
  rows.length = m ∧
  rows.all (fun r => decide (r.length = s ∧ packIndices 5 r =
    packVector 5 (fun _ : Fin s => 1))) = true ∧
  (rowSlots sh rows).length = n ∧ packIndices bits (rowSlots sh rows) = p

theorem RowAudit.append {u v : List (List (Fin s))} {a b c d e f : ℕ}
    (h : RowAudit sh bits u a b c) (g : RowAudit sh bits v d e f) :
    RowAudit sh bits (u ++ v) (a+d) (b+e) (c+f) := by
  have he : rowSlots sh (u ++ v) = rowSlots sh u ++ rowSlots sh v := by
    simp [rowSlots, allocationList, List.flatMap_append]
  obtain ⟨ha,h1,hb,hc⟩ := h
  obtain ⟨hd,h2,he',hf⟩ := g
  simp only [RowAudit, List.length_append, ha, hd, List.all_append, h1, h2,
    he, hb, he']
  simp [packIndices, List.sum_append] at hc hf ⊢
  rw [hc, hf]

theorem packedKernel {m k n p : ℕ} {rows : List (List (Fin s))}
    (triangles : List (List (Fin s))) (h : RowAudit sh bits rows m n p)
    (hs : s < 2^5) (hfit : sh.Fits s) (hb : 0 < bits) (hk : k < 2^bits)
    (ht : triangles.all (fun t => decide (t.Nodup ∧ t.length = 3)) = true)
    (hlen : n + (triangles.flatMap trianglePairEvents).length < 2^bits)
    (he : p + packIndices bits (triangles.flatMap trianglePairEvents) =
      packVector bits (fun i : Fin (s*s) =>
        if (finProdFinEquiv.symm i : Fin s × Fin s).1 = (finProdFinEquiv.symm i).2 then 0 else k)) :
    NewPairPartition k s m (· = sh) := by
  obtain ⟨hm, hr, hn, hp⟩ := h
  refine newPairPartition_of_kernel_rows sh rows triangles hm hfit ?_ ht
    (kernelNeighborRow sh rows triangles) (fun _ => rfl) ?_
  · apply List.all_eq_true.mpr
    intro r hmem
    obtain ⟨hl, ha⟩ := of_decide_eq_true (List.all_eq_true.mp hr r hmem)
    have hc := counts_of_packIndices_eq (by decide : 0 < 5) r (fun _ => 1)
      (hl.trans_lt hs) (fun _ => by decide) ha
    exact decide_eq_true ⟨hl, List.nodup_iff_count_le_one.mpr fun x => (hc x).le⟩
  · let f (i : Fin (s*s)) :=
      if (finProdFinEquiv.symm i : Fin s × Fin s).1 = (finProdFinEquiv.symm i).2 then 0 else k
    have hf : ∀ i, f i < 2^bits := by
      intro i
      unfold f
      split
      · exact Nat.two_pow_pos _
      · exact hk
    have hc := counts_of_packIndices_eq hb (rowSlots sh rows ++ triangles.flatMap trianglePairEvents) f
      (by rw [List.length_append, hn]; exact hlen) hf (by
        rw [← hp] at he
        simpa only [packIndices, List.map_append, List.sum_append] using he)
    intro x y hxy
    specialize hc (finProdFinEquiv (x,y))
    simp only [f, Equiv.symm_apply_apply, hxy, ite_false, List.count_append] at hc
    rw [← hc, kernelNeighborRow, List.count_append]
    congr 1
    · rw [rowSlots, List.count_flatMap, List.count_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      exact (count_slots x y hxy _).symm
    · rw [certificateRow, List.count_flatMap, List.count_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t hm
      have hnd : t.Nodup ∧ t.length = 3 := of_decide_eq_true (List.all_eq_true.mp ht t hm)
      exact (count_trianglePairEvents t hnd.1 x y).symm

end SarvateZhang
