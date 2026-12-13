module

public import SarvateZhang.Alloc

@[expose] public section

namespace SarvateZhang

/-- List representation of the finite new-point certificates. Each allocation
row gives the image of every position of the chosen shape. -/
def kernelAllocations {s : ℕ} [NeZero s] (shape : Shape) (rows : List (List (Fin s))) :
    Multiset (Alloc s) :=
  (rows.map fun row => ⟨shape, fun i => row.getD i.val 0⟩ : List (Alloc s))

def kernelTriangles {s : ℕ} (triangles : List (List (Fin s))) : Blocks (Fin s) :=
  (triangles.map List.toFinset : List (Finset (Fin s)))

theorem kernelAllocationValid {s : ℕ} [NeZero s] (sh : Shape) (row : List (Fin s))
    (hfit : sh.Fits s) (hsize : row.length = s) (hnodup : row.Nodup) :
    Alloc.Valid (s := s) ⟨sh, fun i => row.getD i.val 0⟩ := by
  refine ⟨?_, hfit⟩
  intro i j hij
  have hi : i.val < row.length := hsize.symm ▸ i.isLt
  have hj : j.val < row.length := hsize.symm ▸ j.isLt
  have he : row.get ⟨i.val, hi⟩ = row.get ⟨j.val, hj⟩ := by
    simpa [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hij
  exact Fin.ext (congrArg (fun k : Fin row.length => k.val) (hnodup.injective_get he))

/-- A row-by-row multiplicity audit proves a new-pair partition. The input
checks are split by vertex so the kernel can release each row's intermediates. -/
theorem newPairPartition_of_kernel {s m k : ℕ} [NeZero s] (sh : Shape)
    (rows triangles : List (List (Fin s)))
    (hm : rows.length = m) (hfit : sh.Fits s)
    (hrows : rows.all (fun row => decide (row.length = s ∧ row.Nodup)) = true)
    (htriangles : triangles.all (fun t => decide (t.toFinset.card = 3)) = true)
    (hpairs : ∀ x y : Fin s, x ≠ y →
      ((kernelAllocations sh rows).map (fun a => a.mult x y)).sum +
        pairMultiplicity (kernelTriangles triangles) x y = k) :
    NewPairPartition k s m (· = sh) := by
  refine ⟨kernelAllocations sh rows, kernelTriangles triangles, ?_, ?_, ?_, ?_, hpairs⟩
  · simpa [kernelAllocations] using hm
  · intro a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
    rfl
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
    obtain ⟨hs, hd⟩ := of_decide_eq_true (List.all_eq_true.mp hrows r hr)
    exact kernelAllocationValid sh r hfit hs hd
  · apply isTripleSystem_iff_mem.mpr
    intro t ht
    obtain ⟨xs, hs, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ht)
    exact of_decide_eq_true (List.all_eq_true.mp htriangles xs hs)

end SarvateZhang
