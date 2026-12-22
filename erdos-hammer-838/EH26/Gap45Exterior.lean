module

public import EH26.Gap45Roots

/-! Fixing finitely many exterior raw entries preserves the type of
interior selections. The two enlarged selections have the same exterior
rows in the same places, even for unsorted support lists. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Gap45
open Std Lean.Grind Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical

theorem exterior {J : Window} {s : Support} (out : s.Outside J) :
    ∃ ls rs : List Index, (∀ xs, J.On xs → Increasing (ls ++ (xs ++ rs))) ∧
      ∀ i ∈ s.xs ++ s.zs, i ∈ ls ∨ i ∈ rs := by
  obtain ⟨pool,inc,all⟩ := sorted (s.xs ++ s.zs)
  let ls := pool.filter fun x => decide (x ≤ J.a)
  let rs := pool.filter fun x => decide (J.b ≤ x)
  have left : Increasing ls := List.Pairwise.sublist List.filter_sublist inc
  have right : Increasing rs := List.Pairwise.sublist List.filter_sublist inc
  have l : ∀ i ∈ ls, i ≤ J.a := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have r : ∀ i ∈ rs, J.b ≤ i := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  refine ⟨ls,rs,?_,?_⟩
  · intro xs h
    refine List.pairwise_append.mpr ⟨left,List.pairwise_append.mpr ⟨h.1,right,?_⟩,?_⟩
    · exact fun i m j n => Preorder.lt_of_lt_of_le (h.2 i m).2 (r j n)
    intro i m j n
    apply Preorder.lt_of_le_of_lt (l i m)
    rcases List.mem_append.mp n with t|t
    · exact (h.2 j t).1
    exact Preorder.lt_of_lt_of_le J.lt (r j t)
  · intro i m
    have k := (List.mem_append.mp m).elim (out.1 i) (fun t => .inl (out.2 i t))
    exact k.imp (fun h => List.mem_filter.mpr ⟨all m,_root_.decide_eq_true h⟩)
      (fun h => List.mem_filter.mpr ⟨all m,_root_.decide_eq_true h⟩)

namespace Data
variable {C F : Type} [Lean.Grind.Field F] [LT F] (d : Data C F)

def Indiscernible :=
  ∀ xs ys, Increasing xs → Increasing ys → xs.map d.color = ys.map d.color →
    ∀ p, d.Test ⟨[],[]⟩ d.y xs d.later p ↔ d.Test ⟨[],[]⟩ d.y ys d.later p

private theorem exterior_rows {ls rs ext : List Index}
    (located : ∀ i ∈ ext, i ∈ ls ∨ i ∈ rs) (xs : List Index)
    (v : Index → Nat → F) (i j l : Nat)
    (readable : ∀ zs k, d.ctx ⟨[],[]⟩ zs l k j = rows v zs k j) :
    ∃ t : Term, ∀ zs : List Index, xs.length = zs.length →
      t.eval (ops F) (d.ctx ⟨[],[]⟩ (ls ++ (zs ++ rs))) = rows v ext i j := by
  cases h : ext[i]? with
  | none => exact ⟨.int 0,fun _ _ => by simp [Term.eval,Subst.zero,rows,h]⟩
  | some x =>
    simp only [rows,h]
    rcases located x (List.mem_of_getElem? h) with u|u
    · obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp u
      refine ⟨.var l k j,fun zs _ => ?_⟩
      simp [Term.eval,readable,rows,List.getElem?_append_left hk,List.getElem?_eq_getElem hk,e]
    · obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp u
      refine ⟨.var l (ls.length + (xs.length+k)) j,fun zs size => ?_⟩
      simp [Term.eval,readable,size,rows,List.getElem?_append_right,List.getElem?_eq_getElem hk,e]

theorem augment (h : d.Indiscernible) : d.Full := by
  intro s J out xs ys hx hy eq p
  obtain ⟨ls,rs,inc,raw⟩ := exterior out
  have len : xs.length = ys.length := by simpa using congrArg List.length eq
  let e (zs : List Index) := d.ctx ⟨[],[]⟩ (ls ++ (zs ++ rs))
  have positions (l i j : Nat) :
      ∃ t : Term, ∀ zs, xs.length = zs.length →
        t.eval (ops F) (e zs) = d.ctx s zs l i j := by
    have exX : ∀ x ∈ s.xs, x ∈ ls ∨ x ∈ rs := fun x m => raw x (List.mem_append_left _ m)
    have exZ : ∀ x ∈ s.zs, x ∈ ls ∨ x ∈ rs := fun x m => raw x (List.mem_append_right _ m)
    have active (k : Nat) (v : Index → Nat → F)
        (u : ∀ zs i, d.ctx ⟨[],[]⟩ zs k i j = rows v zs i j) :
        ∃ t : Term, ∀ zs, xs.length = zs.length → t.eval (ops F) (e zs) = rows v zs i j := by
      refine ⟨if i < xs.length then .var k (ls.length+i) j else .int 0,fun zs size => ?_⟩
      rw [size]
      split
      · rename_i hi
        simp [e,Term.eval,u,rows,List.getElem?_append_right,List.getElem?_append_left hi]
      · rename_i hi
        simp [Term.eval,Subst.zero,rows,hi]
    match l with
    | 0 => exact active 0 d.X (fun _ _ => rfl)
    | 1 => exact active 1 d.Z (fun _ _ => rfl)
    | 2 => exact ⟨.var 2 i j,fun _ _ => rfl⟩
    | 3 => exact d.exterior_rows exX xs d.X i j 0 (fun _ _ => rfl)
    | 4 => exact d.exterior_rows exZ xs d.X i j 0 (fun _ _ => rfl)
    | 5 => exact d.exterior_rows exZ xs d.Z i j 1 (fun _ _ => rfl)
    | _+6 => exact ⟨.int 0,fun _ _ => Subst.zero⟩
  let f : Env Term := fun l i j => (positions l i j).choose
  have real (zs : List Index) (k : xs.length = zs.length) :
      Subst.Realizes (Subst.lift (Subst.lift f))
        (d.point ⟨[],[]⟩ (ls ++ (zs ++ rs)) d.y d.later) (d.point s zs d.y d.later) :=
    Subst.extend_ok (Subst.extend_ok
      (show Subst.Realizes f (e zs) (d.ctx s zs) from fun l i j =>
        (positions l i j).choose_spec zs k) (k:=1) (d:=1) (fun _ _ => d.y)) d.later
  exact (Subst.holds (real xs rfl) p).symm.trans
    ((h _ _ (inc xs hx) (inc ys hy) (by simp [eq]) _).trans (Subst.holds (real ys len) p))

end Data
end EH26.Frame.Gap45
