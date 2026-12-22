module

public import EH26.DenseFaces

/-! Terminal data fixed per point before seeing a band. Recover the
labels, incidence and nesting properties from the original observations. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source
open Geo.Words.Game.Marker

variable {X P : Type} {k d G Z : Nat} {s : Laws.Source X k d} {w : s.Sample}

def forbidden (F : Band.Frame k d) :=
  F.pts.flatMap fun x => F.pts.map (slope x)

def terminal (F : Band.Frame k d) (G : Nat) :=
  (Param.terminal F G (forbidden F)).choose

theorem point (F : Band.Frame k d) (G : Nat) (x : Point) : (terminal F G x).point = x :=
  (Param.terminal F G (forbidden F)).choose_spec.1 x

theorem groups (F : Band.Frame k d) (G : Nat) {x : Point} (hx : x ∈ F.pts) (j : Nat)
    (hj : j < G) : EH25.Geo.Separation.Fits (forbidden F) (Param.incident F G x j)
      ((terminal F G x).band j) :=
  (Param.terminal F G (forbidden F)).choose_spec.2 x hx j hj

namespace Album
variable (A : Album s ((k-1)*Z) P) (z : s.Cohort w) (i : s.Class w)
    (p : Pruning (Grid X)) (t : z.u.T i) (G : Nat) (hz : 0 < Z)

abbrev B := z.blocks i p t G hz A.hours

def Y (u : Nat) := terminal s.F G (z.spot i p t u)

def cells := Terminal.cells (A.B z i p t G hz) (Y z i p t G) (A.marker z i p t)

theorem turn {u v r : Nat} (uv : u < v) (vr : v < r) (hr : r ≤ z.last i p t) :
    Turns (Geo.Words.dir (z.sign i p t u v r))
      (slope (z.spot i p t u) (z.spot i p t v)) (slope (z.spot i p t v) (z.spot i p t r)) := by
  have hv : v ≤ z.last i p t := by omega
  have hu : u ≤ z.last i p t := by omega
  have e := s.F.valid.general _ (z.location i p t hu) _ (z.location i p t hv) _
    (z.location i p t hr) (z.horizontal i p t uv hv).1 (z.horizontal i p t vr hr).1
  simp only [Source.Cohort.sign,Geo.Words.dir,decide_eq_true_eq]
  split
  · exact ‹_›
  · change _ < _
    grind

def Nonexceptional := ∀ u ≤ z.last i p t, ∀ a < (k-1)*Z,
  A.seen a (path z i p t u) ≠ Option.none

theorem posterior (hg : 0 < G) (ok : A.Nonexceptional z i p t) :
    Terminal.Posterior (A.B z i p t G hz) (Y z i p t G) (A.marker z i p t)
      (fun a u => A.read a (path z i p t u))
      (fun u => Param.incident s.F G (z.spot i p t u)) (forbidden s.F) := by
  refine ⟨Param.group_lt hg _ _,?_,?_,?_,?_,?_,?_⟩
  · intro u hu j hj
    exact groups _ G (z.location i p t hu) j hj
  · intro u v uv hv
    rw [Y,Y,point,point]
    exact (z.horizontal i p t uv hv).1
  · intro u v uv hv
    have h := z.horizontal i p t uv hv
    have hu : u ≤ z.last i p t := Nat.le_trans (Nat.le_of_lt uv) hv
    rw [Y,Y,point,point]
    exact Param.pair _ (z.location i p t hu) (z.location i p t hv) h.1
      (congrArg (Param.group s.F.q G) h.2)
  · intro u v r uv vr hr
    rw [Y,Y,Y,point,point,point]
    exact turn z i p t uv vr hr
  · intro u hu a ha
    rw [Y,point]
    exact A.recorded z i p t ha hu (ok u hu a ha)
  · intro u hu a b lt hb q hq
    have ha := Nat.lt_trans lt hb
    exact (A.nested _ _ lt hb _ (z.history i p t hu) q hq).trans
      (A.recorded z i p t ha hu (ok u hu a ha))

theorem labels (hg : 0 < G) (ok : A.Nonexceptional z i p t) :
    (A.cells z i p t G hz).Labels (A.B z i p t G hz) :=
  (A.posterior z i p t G hz hg ok).labels

end Album
end EH26.Dense
