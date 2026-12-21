module

public import BM.FrameWitness

@[expose] public section

/-! The lifted columns of a model have uniform rank, and every tuple at
that rank determines all scalar functions in their span. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind

variable {I F : Type} [Lean.Grind.Field F] {fs : List (Row I F)} {xs ys : List I}

theorem Free.nodup (h : Free fs xs) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨t,_,_,z,n⟩ := h
    exact List.nodup_cons.mpr ⟨fun m => n (z i m),ih t⟩

theorem maximal (fs : List (Row I F)) :
    ∃ xs, Free fs xs ∧ ∀ ys, Free fs ys → ys.length ≤ xs.length := by
  suffices ∀ n : Nat, ∀ xs, Free fs xs → fs.length ≤ xs.length + n →
      ∃ zs, Free fs zs ∧ ∀ ys, Free fs ys → ys.length ≤ zs.length from
    this fs.length [] trivial (by simp)
  intro n
  induction n with
  | zero =>
    intro xs hx le
    exact ⟨xs,hx,fun ys hy => Nat.le_trans hy.bound le⟩
  | succ n ih =>
    intro xs hx le
    by_cases t : ∀ ys, Free fs ys → ys.length ≤ xs.length
    · exact ⟨xs,hx,t⟩
    obtain ⟨ys,h⟩ := Classical.not_forall.mp t
    obtain ⟨k,b⟩ := Classical.not_imp.mp h
    exact ih ys k (by omega)

structure Rank (fs : List (Row I F)) (r : Nat) : Prop where
  upper : r ≤ fs.length
  free : ∀ xs : List I, xs.Nodup → xs.length = r → Free fs xs
  top : ∀ xs, Free fs xs → xs.length ≤ r

theorem Rank.unique {r : Nat} (h : Rank fs r)
    (nd : xs.Nodup) (l : xs.length = r) {f : Row I F} (hf : Span fs f)
    (z : ∀ j ∈ xs, f j = 0) (i : I) : f i = 0 := by
  apply Classical.byContradiction; intro n
  have b := h.top (i::xs) ⟨h.free xs nd l,f,hf,z,n⟩
  simp [l] at b; omega

theorem order (xs : List Index) (nd : xs.Nodup) :
    ∃ ys, xs.Perm ys ∧ Increasing ys := by
  classical
  let r := fun i j : Index => decide (i ≤ j)
  have p := (List.mergeSort_perm xs r).symm
  refine ⟨_,p,?_⟩
  have le := List.pairwise_mergeSort (le:=r) (by simp [r]; exact fun _ _ _ => le_trans) (by simp [r]; exact fun _ _ => le_total) xs
  exact (le.and (List.nodup_iff_pairwise_ne.mp (p.nodup_iff.mp nd))).imp
    (by simp [r]; intro i j a b; exact (LawfulOrderLT.lt_iff i j).mpr ⟨a,fun c => b (le_antisymm a c)⟩)

variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}

def rows {d : Nat} (v : Index → Tape F) (ws : List (Lift.Word d)) :=
  (List.finRange (ws.length+1)).map fun j i => Lift.column ws (fun z => v i 0 z.val) j

theorem transfer (h : Model a U v) (ws : List (Lift.Word a.dim))
    {xs ys : List Index} (x : Increasing xs) (y : Increasing ys) (l : xs.length = ys.length)
    (f : Free (rows v ws) xs) : Free (rows v ws) ys := by
  let e := fun b => Trajectory.read ((At xs ys b).map v)
  have k : Uniform e := by
    intro i j
    cases i <;> cases j
    · exact fun _ => Iff.rfl
    · exact h.same y x l.symm
    · exact h.same x y l
    · exact fun _ => Iff.rfl
  apply f.transport e k l
  intro i j l u w g m
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  exact Graph.column v (At xs ys) (At i j) l (by intro b; cases b; exact w; exact u) ws s

theorem uniform_rank (h : Model a U v) (ws : List (Lift.Word a.dim)) :
    ∃ r, 0 < r ∧ r ≤ ws.length + 1 ∧ Rank (rows v ws) r := by
  obtain ⟨xs,f,t⟩ := maximal (rows v ws)
  have b := f.bound
  refine ⟨xs.length,?_,by simpa [rows] using b,b,?_,t⟩
  · have c : Free (rows v ws) [⟨[]⟩] := by
      have all : ∀ i : Fin (ws.length+1), i ∈ List.finRange _ := by
        intro i; simp [List.finRange]; by_cases t : i = 0
        · exact .inl t
        have t0 : i.val ≠ 0 := fun q => t (Fin.ext q)
        exact .inr ⟨⟨i.val-1,by omega⟩,by apply Fin.ext; simp; omega⟩
      refine ⟨trivial,_,.base (List.mem_map.mpr ⟨Fin.last _,all _,rfl⟩),by simp,?_⟩
      rw [Lift.constant]
      exact Preorder.ne_of_gt Lean.Grind.OrderedRing.zero_lt_one
    exact t _ c
  · intro ys nd l
    obtain ⟨as,u,s⟩ := order _ f.nodup
    obtain ⟨bs,w,k⟩ := order _ nd
    exact (transfer h ws s k (by rw [← u.length_eq,← w.length_eq,l]) (f.perm u)).perm w.symm

end BM.Pivot
