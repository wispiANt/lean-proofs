module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

/-- All losses of y in Y go into the new separator, as do the vertices
of X other than x that fail to survive in U. -/
private theorem remaining (t : Tournament T) (b : Bad k T X Y) (hx : x ∈ X)
    (hy : y ∈ Y) (c : Bad k (flip T x y) U V) (yu : y ∈ U) (xv : x ∈ V) :
    let A := X.filter (fun i => decide (i ∈ U))
    let B := Y.filter (fun i => decide (i ∈ V))
    X.length + entries T Y y ≤ A.length + k ∧ B.length + entries T Y y + 1 ≤ Y.length := by
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  let R := X.filter (fun i => decide (i ∉ U ++ V))
  let Q := Y.filter (fun i => decide (T i y))
  have ma (i) : i ∈ A ↔ i ∈ X ∧ i ∈ U := by simp [A]
  have mb (i) : i ∈ B ↔ i ∈ Y ∧ i ∈ V := by simp [B]
  have mr (i) : i ∈ R ↔ i ∈ X ∧ i ∉ U ++ V := by simp [R]
  have mq (i) : i ∈ Q ↔ i ∈ Y ∧ T i y := by simp [Q]
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x hx y hy,trivial⟩).1
  have sub : X ⊆ x :: (A ++ R) := by
    intro i hi
    rw [List.mem_cons,List.mem_append]
    by_cases ix : i = x
    · exact .inl ix
    by_cases iu : i ∈ U
    · exact .inr (.inl ((ma i).mpr ⟨hi,iu⟩))
    have iv : i ∉ V := by
      intro iv
      rcases c.cross y yu i iv with eq|e
      · exact ix eq.2
      · exact t.2 i y (b.cross i hi y hy) e.1
    exact .inr (.inr ((mr i).mpr ⟨hi,by simp [iu,iv]⟩))
  have lost (i) (hi : i ∈ Q) : i ∉ U ++ V := by
    obtain ⟨iy,e⟩ := (mq i).mp hi
    have ix : i ≠ x := fun eq => b.disjoint t x hx (eq ▸ iy)
    have ne : i ≠ y := fun eq => t.1.1 y (eq ▸ e)
    intro live
    rcases List.mem_append.mp live with iu|iv
    · rcases c.cross i iu x xv with eq|arc
      · exact ne eq.1
      · exact t.2 x i (b.cross x hx i iy) arc.1
    · rcases c.cross y yu i iv with eq|arc
      · exact ix eq.2
      · exact t.2 i y e arc.1
  have nr : R.Nodup := b.nx.filter _
  have nq : Q.Nodup := b.ny.filter _
  have both : (R ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨nr,nq,?_⟩
    intro i hi j hj eq
    subst j
    exact b.disjoint t i ((mr i).mp hi).1 ((mq i).mp hj).1
  have all : ((R ++ Q) ++ (U ++ V)).Nodup := by
    refine List.nodup_append.mpr ⟨both,c.nd ft,?_⟩
    intro i hi j hj eq
    subst j
    rcases List.mem_append.mp hi with r|q
    · exact ((mr i).mp r).2 hj
    · exact lost i q hj
  have count := all.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  have cover := b.nx.length_le_of_subset sub
  simp only [List.length_cons,List.length_append,List.length_finRange] at count cover
  change X.length + Q.length ≤ A.length + k ∧ B.length + Q.length + 1 ≤ Y.length
  constructor
  · have := c.size
    omega
  have nb : B.Nodup := b.ny.filter _
  have nd : (y :: (B ++ Q)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨nb,nq,?_⟩⟩
    · simp [mb,mq,c.disjoint ft y yu,t.1.1 y]
    · intro i hi j hj eq
      subst j
      exact lost i hj (List.mem_append.mpr (.inr ((mb i).mp hi).2))
  have incl : y :: (B ++ Q) ⊆ Y := by
    intro i hi
    simp only [List.mem_cons,List.mem_append,mb,mq] at hi
    rcases hi with rfl|b'|q
    · exact hy
    · exact b'.1
    · exact q.1
  simpa only [List.length_cons,List.length_append] using nd.length_le_of_subset incl

/-- Lower bounds on both surviving intersections and an upper bound on
the new sink's overlap with the old one. -/
theorem survive (t : Tournament T) (b : Bad k T X Y) (hx : x ∈ X) (hy : y ∈ Y)
    (c : Bad k (flip T x y) U V) (yu : y ∈ U) (xv : x ∈ V) :
    let A := X.filter (fun i => decide (i ∈ U))
    let B := Y.filter (fun i => decide (i ∈ V))
    X.length + entries T Y y ≤ A.length + k ∧
    B.length + entries T Y y + 1 ≤ Y.length ∧
    Y.length + entries (rev T) X x ≤ B.length + k := by
  have dual : Bad k (flip (rev T) y x) V U := by
    have eq : flip (rev T) y x = rev (flip T x y) := by
      funext i j
      simp [flip,rev,and_comm]
    rw [eq]
    exact c.dual
  have first := remaining t b hx hy c yu xv
  exact ⟨first.1,first.2,(remaining (rev_tournament t) b.dual hy hx dual xv yu).1⟩

end Spanning
