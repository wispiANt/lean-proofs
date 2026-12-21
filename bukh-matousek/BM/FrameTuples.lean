module

public import BM.FrameFamily

@[expose] public section

/-! Ordered tuples in a fixed cut and variation at each individual role. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {l r : List Index} {k : Nat}

theorem enter (inc : Increasing (l ++ r)) : ∃ i, InGap l r i := by
  have a := List.pairwise_append.mp inc
  rcases split_last l with e|⟨ps,x,e⟩
  · subst l
    cases r with
    | nil => exact ⟨⟨[]⟩,by simp [InGap]⟩
    | cons y ys =>
      obtain ⟨i,_,iy,_⟩ := (dense 0).2 y ()
      exact ⟨i,by simp, List.forall_mem_cons.mpr ⟨iy,fun z m =>
        Preorder.lt_trans iy ((List.pairwise_cons.mp a.2.1).1 z m)⟩⟩
  subst l
  have more (i) (xi : x < i) : ∀ j ∈ ps ++ [x], j < i := by
    intro j m
    rcases List.mem_append.mp m with h|h
    · exact Preorder.lt_trans ((List.pairwise_append.mp a.1).2.2 j h x (by simp)) xi
    rw [List.mem_singleton.mp h]; exact xi
  cases r with
  | nil =>
    obtain ⟨_,i,_,xi,_⟩ := (dense 0).2 x ()
    exact ⟨i,more i xi,by simp⟩
  | cons y ys =>
    obtain ⟨i,xi,iy,_⟩ := (dense 0).1 x y (a.2.2 x (by simp) y (.head _)) ()
    exact ⟨i,more i xi,List.forall_mem_cons.mpr ⟨iy,fun z m =>
      Preorder.lt_trans iy ((List.pairwise_cons.mp a.2.1).1 z m)⟩⟩

structure Tuple (l r : List Index) (k : Nat) where
  atIdx : Fin k → Index
  inside : ∀ i, InGap l r (atIdx i)
  strict : ∀ i j, i < j → atIdx i < atIdx j

theorem tuples (inc : Increasing (l ++ r)) (k : Nat) : Nonempty (Tuple l r k) := by
  induction k generalizing l with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨i,h⟩ := enter inc
    obtain ⟨x⟩ := ih (l:=l ++ [i]) (placed inc (by simp [Increasing]) (by simpa using h))
    let q : Fin (k+1) → Index := fun j => Fin.cases (motive:=fun _ => Index) i x.atIdx j
    refine ⟨q,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact h
      | succ j => exact ⟨fun z m => (x.inside j).1 z (by simp [m]),(x.inside j).2⟩
    intro j t lt
    cases t using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ t =>
      cases j using Fin.cases with
      | zero => exact (x.inside t).1 i (by simp)
      | succ j => exact x.strict j t (Nat.lt_of_succ_lt_succ lt)

def Tuple.list (x : Tuple l r k) := List.ofFn x.atIdx

theorem Tuple.ord (x : Tuple l r k) : Increasing x.list := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [list,List.getElem_ofFn]
  exact x.strict _ _ lt

theorem Tuple.all (x : Tuple l r k) : ∀ i ∈ x.list, InGap l r i := by
  intro i m
  obtain ⟨j,b,rfl⟩ := List.getElem_of_mem m
  simp only [list,List.getElem_ofFn]
  exact x.inside _

def Tuple.skip (x : Tuple l r (k+1)) (j : Fin (k+1)) : Tuple l r k :=
  let f := fun i : Fin k => (⟨if i.val < j.val then i.val else i.val+1,by split <;> omega⟩ : Fin (k+1))
  ⟨fun i => x.atIdx (f i),fun i => x.inside _,fun s t st =>
    x.strict _ _ (by rw [Fin.lt_def]; dsimp [f]; split <;> split <;> omega)⟩

theorem variation (inc : Increasing (l ++ r)) (j : Fin k) :
    ∃ x y : Tuple l r k, (∀ i, i ≠ j → x.atIdx i = y.atIdx i) ∧ x.atIdx j < y.atIdx j := by
  obtain ⟨x⟩ := tuples inc (k+1)
  refine ⟨x.skip j.succ,x.skip j.castSucc,?_,?_⟩
  · intro i ne
    apply congrArg x.atIdx
    apply Fin.ext
    dsimp; split <;> split <;> omega
  apply x.strict
  rw [Fin.lt_def]; dsimp [Fin.succ,Fin.castSucc]
  split <;> split <;> omega

end BM.Pivot
