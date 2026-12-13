module

public import SarvateZhang.KernelCertificate
public import SarvateZhang.LocalCertificate
import all SarvateZhang.LocalCertificate

@[expose] public section

namespace SarvateZhang

def edgeNeighbor {s : ℕ} (x : Fin s) (e : Fin s × Fin s) : List (Fin s) :=
  if e.1 = x then [e.2] else if e.2 = x then [e.1] else []

private theorem count_edgeNeighbor {s : ℕ} {x y : Fin s} (hxy : x ≠ y)
    (edges : List (Fin s × Fin s)) :
    (edges.flatMap (edgeNeighbor x)).count y = edgeMult (↑edges) x y := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    obtain ⟨a, b⟩ := e
    simp only [edgeMult, edgeNeighbor]
    by_cases ha : a = x
    · subst a
      by_cases hb : b = y
      · subst b
        simp [Nat.add_comm]
      · simp [hb, hxy]
    · by_cases hb : b = x
      · subst b
        by_cases hae : a = y
        · subst a
          simp [hxy, Ne.symm hxy, Nat.add_comm]
        · simp [ha, hae]
      · simp [ha, hb]

/-- All edge incidences of a given allocation row at one vertex. -/
def allocationNeighborRow {s : ℕ} (a : Alloc s) (x : Fin s) : List (Fin s) :=
  (((a.shape.natEdges s).filterMap (Shape.toFinPair s)).map
    (Prod.map a.row a.row)).flatMap (edgeNeighbor x)

theorem count_allocationNeighborRow {s : ℕ} (a : Alloc s) {x y : Fin s} (hne : x ≠ y) :
    (allocationNeighborRow a x).count y = a.mult x y := by
  rw [allocationNeighborRow, count_edgeNeighbor hne]
  rfl

def allocationList {s : ℕ} [NeZero s] (sh : Shape) (rows : List (List (Fin s))) :
    List (Alloc s) :=
  rows.map fun r => ⟨sh, fun i => r.getD i.val 0⟩

/-- Compute the complete row once, before counting its destinations. -/
def kernelNeighborRow {s : ℕ} [NeZero s] (sh : Shape)
    (rows triangles : List (List (Fin s))) (x : Fin s) : List (Fin s) :=
  ((allocationList sh rows).flatMap fun a => allocationNeighborRow a x) ++
    certificateRow triangles x

theorem newPairPartition_of_kernel_rows {s m k : ℕ} [NeZero s] (sh : Shape)
    (rows triangles : List (List (Fin s)))
    (hm : rows.length = m) (hfit : sh.Fits s)
    (hrows : rows.all (fun row => decide (row.length = s ∧ row.Nodup)) = true)
    (htriangles : triangles.all (fun t => decide (t.Nodup ∧ t.length = 3)) = true)
    (neighbors : Fin s → List (Fin s))
    (hcheck : ∀ x, kernelNeighborRow sh rows triangles x = neighbors x)
    (hcount : ∀ x y, x ≠ y → (neighbors x).count y = k) :
    NewPairPartition k s m (· = sh) := by
  have ht t (hm : t ∈ triangles) : t.Nodup ∧ t.length = 3 :=
    of_decide_eq_true (List.all_eq_true.mp htriangles _ hm)
  refine newPairPartition_of_kernel sh rows triangles hm hfit hrows ?_ ?_
  · apply List.all_eq_true.mpr
    intro t hm
    exact decide_eq_true ((List.toFinset_card_of_nodup (ht t hm).1).trans (ht t hm).2)
  · intro x y hxy
    have hc := hcount x y hxy
    rw [← hcheck x, kernelNeighborRow, List.count_append,
      count_certificateRow _ (fun t hm => (ht t hm).1) hxy,
      List.count_flatMap (l := allocationList sh rows) (f := fun a => allocationNeighborRow a x) (x := y)] at hc
    have ha (a : Alloc s) := count_allocationNeighborRow a hxy
    simp only [Function.comp_def, ha] at hc
    exact hc

#print axioms newPairPartition_of_kernel_rows

end SarvateZhang
