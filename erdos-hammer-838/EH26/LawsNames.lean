module

public import EH26.LawsCohort

/-! Alphabet bound by counting actual atoms. Both sides of a slot use
the same code at the common boundary, including the last exit. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d n : Nat}

theorem initial_range {a : Nat} (h : a ≤ n) :
    (List.range n).takeWhile (· != a) = List.range a := by
  have u : List.range n = List.range a ++ List.range' a (n-a) := by
    rw [List.range_eq_range',List.range_eq_range']
    have t := List.range'_append_1 (s:=0) (m:=a) (n:=n-a)
    rw [Nat.zero_add,Nat.add_sub_of_le h] at t
    exact t.symm
  rw [u,List.takeWhile_append_of_pos]
  · cases n-a with
    | zero => simp
    | succ m => simp [List.range'_succ]
  · intro i hi
    simp only [List.mem_range] at hi
    simp [Nat.ne_of_lt hi]

namespace Source
theorem code_lt {Y : Type} [DecidableEq Y] (xs : List X) (f : X → Y) {x : X} (hx : x ∈ xs) :
    code xs f x < (xs.map f).length := List.idxOf_lt_length_of_mem (List.mem_map_of_mem hx)

variable {s : Source X k d} {w : s.Sample} (z : s.Cohort w)
  (clock : s.slots = List.range n)

include clock in
theorem advance (a : Nat) (ha : a < n) : s.pre w (a+1) = s.pre w a ++ s.mid w a := by
  have e : s.earlier (a+1) = s.earlier a ++ s.inst a := by
    simp only [earlier,clock,initial_range ha,initial_range (Nat.le_of_lt ha)]
    simp [List.range_succ]
  rw [pre,e,Script.pre_append]
  rfl

namespace Cohort
variable (i : s.Class w)

def leaves (t : z.u.T i) := (z.tree i t).atoms.map Prod.fst
def name (a : Nat) (t : z.u.T i) := transcript (z.leaves i t) (s.pre w a)

theorem included (t : z.u.T i) {x : Grid X} (hx : x ∈ z.rows i t) : x ∈ z.leaves i t := by
  obtain ⟨r,h⟩ := z.occurs i hx
  exact List.mem_map.mpr ⟨(x,r),h,rfl⟩

theorem small (a : Nat) (t : z.u.T i) (x : Grid X) (hx : x ∈ z.rows i t) :
    z.name i a t x < EH25.Opt.cap k := by
  let f := fun x : Grid X => (s.pre w a).map fun t => t.take x
  have e : ((z.leaves i t).map f).length ≤ EH25.Opt.cap k := by
    rw [List.length_map,leaves,List.length_map]
    exact s.few w _ _ _ (z.generated i t)
  exact Nat.lt_of_lt_of_le (code_lt _ f (z.included i t hx)) e

theorem inlet (a : Nat) (t : z.u.T i) :
    Names (s.pre w a) (z.rows i t) id (z.name i a t) :=
  fun _ hx _ hy => transcript_eq (z.included i t hx) (z.included i t hy) _

include clock in
theorem outlet (a : Nat) (ha : a < n) (t : z.u.T i) :
    Names (s.pre w a ++ s.mid w a) (z.rows i t) id (z.name i (a+1) t) := by
  rw [← advance clock a ha]
  exact z.inlet i _ _

include clock in
theorem refines (a : Nat) (ha : a < n) (t : z.u.T i) (x : Grid X) (hx : x ∈ z.rows i t)
    (y : Grid X) (hy : y ∈ z.rows i t) (e : z.name i (a+1) t x = z.name i (a+1) t y) :
    z.name i a t x = z.name i a t y := by
  have u := (z.outlet clock i a ha t y hy x hx).mp e
  exact (z.inlet i _ t y hy x hx).mpr ((agree_append ..).mp u).1

include clock in
theorem active_bound (cut : Nat) (t : z.u.T i) :
    (Laws.active (z.rows i t) (fun a => z.name i a t) cut n).length + 1 ≤ EH25.Opt.cap k :=
  sparse _ (z.row_pos i t) _ _ _ _ (z.small i n t) (fun a ha => z.refines clock i a ha t)

end Cohort
end Source
end EH26.Laws
