module

public import EH26.DenseLabels

/-! The edge-deficit test is a function of two path records alone.
Neither the ordering of the surviving letters nor the chosen tree is
an input to its first-separation time. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process
open Laws Laws.Source Geo.Words.Game.Marker
variable {X P : Type} {k d G Z : Nat} {s : Laws.Source X k d} {w : s.Sample}
    (z : s.Cohort w) (i : s.Class w) (p : Pruning (Grid X)) (t : z.u.T i)
    (hz : 0 < Z)

def separates (s : Laws.Source X k d) (w : s.Sample) (N : Nat) (x y : Grid X) (a : Nat) :=
  a < N ∧ Process.agrees (s.pre w a) y x = true ∧
    Process.agrees (s.pre w (a+1)) y x ≠ true

open Classical in
def edge (s : Laws.Source X k d) (w : s.Sample) (p : Pruning (Grid X)) (hz : 0 < Z) :
    Trace (Grid X) where
  label x := s.label x.1.1
  good x := !(p.erase x)
  stage x y :=
    if h : ∃ a, separates s w ((k-1)*Z) x y a then
      (schedule k Z hz).level h.choose
    else 0

theorem forked {H : Schedule k} {B : Blocks H} {x y : Nat} (h : x < y) (hy : y ≤ B.last) :
    ∃ a, B.Fork a x y := by
  have hx : x ≤ B.last := by omega
  by_cases e : ∃ a, B.Fork a x y
  · exact e
  apply False.elim
  have same (a : Nat) (ha : a ≤ H.slots) : B.block a x = B.block a y := by
    induction a with
    | zero => exact B.root _ hx _ hy
    | succ a ih =>
      exact Classical.byContradiction fun u => e ⟨a,ha,ih (by omega),u⟩
  exact Nat.ne_of_lt h (B.final _ hx _ hy (same _ (Nat.le_refl _)))

namespace Album
variable (A : Album s ((k-1)*Z) P)

theorem time_eq {u v : Nat} (lt : u < v) (hv : v ≤ z.last i p t) :
    (edge s w p hz).stage (z.rep i p t u) (z.rep i p t v) =
      (A.B z i p t G hz).code.edge u v := by
  have hu : u ≤ z.last i p t := by omega
  have q (a) := z.inlet i a t _ (z.rep_row i p t hv) _ (z.rep_row i p t hu)
  have e : ∃ a, separates s w ((k-1)*Z) (z.rep i p t u) (z.rep i p t v) a := by
    obtain ⟨a,l,r,f⟩ := forked (B:=A.B z i p t G hz) lt hv
    exact ⟨a,l,(q a).mp r,fun m => f ((q _).mpr m)⟩
  rw [edge]
  dsimp only
  rw [dif_pos e]
  obtain ⟨ha,r,f⟩ := e.choose_spec
  exact (first_level (B:=A.B z i p t G hz) lt hv ha ((q _).mpr r)
    (fun m => f ((q _).mp m))).symm

theorem draw (hg : 0 < G) (ok : A.Nonexceptional z i p t)
    (good : ∀ u ≤ z.last i p t, p.erase (z.rep i p t u) = false)
    (safe : (edge s w p hz).failure s.F (z.tree i t) = false) :
    s.F.Drawn (z.band i t) (A.B z i p t G hz).copy
      ((A.cells z i p t G hz).draw (schedule k Z hz)) := by
  let R := (A.cells z i p t G hz).draw (schedule k Z hz)
  have eq (u : Nat) : R.point u = z.spot i p t u := point _ _ _
  apply (edge s w p hz).drawing s.F safe (A.labels z i p t G hz hg ok).support (z.rep i p t)
  · exact fun _ h => z.rep_occurs i p t h
  · intro u hu
    change (!(p.erase (z.rep i p t u))) = true
    rw [good u hu]; rfl
  · exact fun u _ => (eq u).symm
  · intro u hu; rw [eq]; exact z.location i p t hu
  · intro u v lt hv; rw [eq,eq]; exact (z.horizontal i p t lt hv).2
  · exact fun _ _ lt hv => time_eq z i p t hz A lt hv

end Album
end EH26.Dense
