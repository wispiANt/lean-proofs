module

public import EH26.TrajectoryWP

@[expose] public section

/-! Soundness of a coherent trajectory by backward induction. For each
possible next letter choose another word with the same visible answers.
The continuation after that letter is a first-order formula in the
visible snapshot, including the proposed move. -/
noncomputable section
namespace EH26.Trajectory
open EH25.SweepOnline EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

variable {A B F : Type} [Lean.Grind.Field F] [LT F]

theorem Index.word {c : Index → A} (h : painted c) (w : List A) :
    ∃ xs : List Index, Increasing xs ∧ xs.map c = w := by
  induction w with
  | nil => exact ⟨[],by simp [Increasing]⟩
  | cons a w ih =>
    obtain ⟨xs,t,rfl⟩ := ih
    cases xs with
    | nil =>
      obtain ⟨i,_,_,_,k,_⟩ := h.2 ⟨[]⟩ a
      exact ⟨[i],by simp [Increasing,k]⟩
    | cons x xs =>
      obtain ⟨i,_,m,_,k,_⟩ := h.2 x a
      refine ⟨i::x::xs,List.pairwise_cons.mpr ⟨?_,t⟩,by simp [k]⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|p
      · exact m
      exact Lean.Grind.Preorder.lt_trans m ((List.pairwise_cons.mp t).1 _ p)

theorem Index.in_order {c : Index → A} (h : painted c) (w : List A) (b : Bool) :
    ∃ xs : List Index, Increasing (orient b xs) ∧ xs.map c = w := by
  obtain ⟨xs,k,m⟩ := word h (orient b w)
  exact ⟨orient b xs,by rw [orient_twice]; exact k,by rw [orient_map,m,orient_twice]⟩

structure Witness (s : Schedule A) (g : Rule A) (c : Index → A) (v : Index → Tape F) : Prop where
  dense : Index.painted c
  typed : ∀ i, Typed s (v i)
  coh : ∀ xs : List Index, Increasing xs → ∀ D, Coherent D s (xs.map (logged c v))
  win : ∀ xs : List Index, Increasing xs → (g (xs.map c)).holds (ops F) (read (xs.map v))

namespace Witness
variable {s : Schedule A} {l : Round A B} {g : Rule B}
    {c : Index → B} {v : Index → Tape F} (h : Witness (.play s l) g c v)
include h

theorem branch (ps : List Index) (fs : List Index)
    (b : B) :
    ∃ qs y gs, Increasing (orient l.back (qs ++ y :: gs)) ∧ qs.map c = ps.map c ∧ c y = b ∧
      gs.map c = fs.map c := by
  obtain ⟨ys,t,w⟩ := Index.in_order h.dense (ps.map c ++ b :: fs.map c) l.back
  obtain ⟨qs,rs,rfl,u,r⟩ := List.map_eq_append_iff.mp w
  obtain ⟨y,gs,rfl,m,n⟩ := List.map_eq_cons_iff.mp r
  exact ⟨_,_,_,t,u,m,n⟩

theorem run (fs : List Index) (ps : List Index)
    (k : Increasing (orient l.back (ps ++ fs))) :
    (l.run g (ps.map c) (fs.map (l.prior ∘ c))).holds (ops F)
      (read (ps.map v ++ fs.map (hide ∘ v))) := by
  suffices aux : ∀ (n : Nat) (fs ps : List Index), fs.length = n →
      Increasing (orient l.back (ps ++ fs)) →
      (l.run g (ps.map c) (fs.map (l.prior ∘ c))).holds (ops F)
        (read (ps.map v ++ fs.map (hide ∘ v))) from aux _ fs ps rfl k
  clear k fs ps
  intro n
  induction n with
  | zero =>
    intro fs ps len k
    obtain rfl := List.length_eq_zero_iff.mp len
    simp only [List.map_nil,List.append_nil] at k ⊢
    rw [l.run_nil _ _ _ (by simp),← orient_map,← orient_map]
    exact h.win _ k
  | succ n ih =>
    rintro (_|⟨x,fs⟩) ps L k
    · simp at L
    simp only [List.map_cons,Function.comp_apply] at *
    unfold hide
    rw [l.run_cons g _ _ _ _ _ _ (by simp)]
    let z : Vec F l.width := fun j => v x 0 j
    have visible : push (pad z) (tail (v x)) = v x := by
      funext i j
      cases i with
      | zero =>
        by_cases m : j < l.width
        · simp [push,pad,m,z]
        have a := (h.typed x).2 j (Nat.le_of_not_lt m)
        simp [push,pad,m,a]
      | succ => rfl
    refine ⟨z,fun b e => ?_⟩
    rw [visible]
    obtain ⟨qs,y,gs,m,u,r,t⟩ := h.branch ps fs b
    let p := l.run g (ps.map c ++ [b]) (fs.map (l.prior ∘ c))
    have f : gs.map (l.prior ∘ c) = fs.map (l.prior ∘ c) := by
      rw [← List.map_map,← List.map_map,t]
    have eq := projection h.coh ps x fs qs y gs k m u.symm
      (by rw [r,e]) f.symm p
    have len : gs.length = fs.length := by simpa using congrArg List.length t
    have a := ih gs (qs ++ [y]) (by simpa [len] using L) (by simpa using m)
    rw [List.map_append,List.map_append,u] at a
    simp only [List.map_singleton,r,f,List.append_assoc,List.singleton_append] at a
    simp only [snapshot,List.map_map,Function.comp_def,logged,p] at eq
    exact eq.mpr a

theorem previous : Witness s (l.wp g) (l.prior ∘ c) (tail ∘ v) := by
  constructor
  · constructor
    · intro x y m a
      obtain ⟨z,u,w,e⟩ := h.dense.1 x y m (l.extend a)
      exact ⟨z,u,w,by simp [e,l.legal]⟩
    intro x a
    obtain ⟨y,z,u,w,e,f⟩ := h.dense.2 x (l.extend a)
    exact ⟨y,z,u,w,by simp [e,l.legal],by simp [f,l.legal]⟩
  · exact fun i => (h.typed i).1
  · intro xs k D
    obtain ⟨w,_⟩ := h.coh xs k D
    rw [List.map_map] at w
    exact w
  · intro xs k
    rw [l.run_wp g _ _ (by simp),← orient_map,← orient_map,List.map_map]
    exact h.run (orient l.back xs) [] (by simp [orient_twice,k])

end Witness
end EH26.Trajectory
