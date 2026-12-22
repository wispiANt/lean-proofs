module

public import EH26.DenseScreen

/-! Changes in the discard rule on *other* trees do not change any
readings or predicates on a given retained tree. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Layout
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source Geo.Words.Game.Marker

variable {X P : Type} {k d K G Z : Nat} {s : Laws.Source X k d} {w : s.Sample}
    {hz : 0 < Z} {l : Tape X k d K ((k-1)*Z)} (L : Layout s P G hz l)
    (z : s.Cohort w) (i : s.Class w) (t : z.u.T i) {p q : Pruning (Grid X)}

theorem blocks_eq {H : Schedule k} {a b : Blocks H} (u : a.last = b.last)
    (v : a.block = b.block) (f : a.sign = b.sign) (g : a.group = b.group) : a = b := by
  cases a
  cases b
  simp only at u v f g
  subst_vars
  rfl

theorem transfer (h : p.erase = q.erase) (a : p.reject (z.tree i t) = false)
    (b : q.reject (z.tree i t) = false) :
    ((L.table z i p t).Clear (L.block z i p t) ∧ L.Passive z i p t) ↔
    ((L.table z i q t).Clear (L.block z i q t) ∧ L.Passive z i q t) := by
  have u : z.sample i p t = z.sample i q t := by
    simp only [Cohort.sample,reported,alive,a,b,h]
  have v : z.reps i p t = z.reps i q t := by
    classical
    exact congrArg (fun xs : List (Grid X) => (z.leaves i t).filter fun x => decide (x ∈ xs)) u
  have r : z.rep i p t = z.rep i q t := by funext x; rw [Cohort.rep,Cohort.rep,v]
  have n : z.last i p t = z.last i q t := by rw [Cohort.last,Cohort.last,v]
  have e : z.spot i p t = z.spot i q t := by funext x; rw [Cohort.spot,Cohort.spot,r]
  have j : Album.path z i p t = Album.path z i q t := by
    funext x
    simp only [Album.path,r]
  have y : Album.Y z i p t G = Album.Y z i q t G := by
    funext x
    simp only [Album.Y,e]
  have m : L.A.marker z i p t = L.A.marker z i q t := by
    funext a x
    simp only [Album.marker,n,e,r]
    rw [j]
  have o : L.block z i p t = L.block z i q t := by
    refine blocks_eq n ?_ ?_ rfl
    · funext a x
      exact congrArg (z.name i a t) (congrFun r x)
    · funext a x y
      change z.sign i p t a x y = z.sign i q t a x y
      simp only [Cohort.sign,e]
  have c : L.table z i p t = L.table z i q t := by
    change Terminal.cells (L.block z i p t) _ _ = Terminal.cells (L.block z i q t) _ _
    rw [o,y,m]
  simp only [Passive,predicate,n,c,j,o]
  rw [j]

end EH26.Dense.Layout
