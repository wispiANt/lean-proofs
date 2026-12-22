module

public import EH26.AnalyticIntervals

/-! Average the path estimates under the prescribed real law. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)
open EH25.Opt (cap)
open Cells.Grid (loglog)
variable {k d t i : Nat} {F : Frame k d} {P : Posterior F}

def rate (P : Posterior F) (w : Point → R) :=
  sumR P.xs (fun x => R.rat (P.μ x) * L (w x))

def cell (A : Layout P t i) := width A.windows.l A.windows.h

def label (B : Windows P.xs (P.Separated t i)) := width B.l B.h

def cellRate (A : Layout P t i) := rate P (cell A)
def labelRate (B : Windows P.xs (P.Separated t i)) := rate P (label B)

theorem unit {xs : List Point} {r : Point → Point → Prop}
    (W : Windows xs r) {x} (h : x ∈ xs) : UnitWidth (width W.l W.h x) := by
  have := W.positive x h
  have := W.lower x h
  have := W.upper x h
  unfold width UnitWidth; grind

variable (A : Layout P t i) (B : Windows P.xs (P.Separated t i))

def wt (j : Nat) := A.right j - A.left j

theorem wtNN {j} (hj : j ∈ A.ids) : 0 ≤ wt A j := by
  have := A.nonempty j hj; unfold wt; grind

theorem wtSum : sumR A.ids (wt A) = 1 := by
  have h : sumR A.ids (wt A) = 1-0 := tilesSum A.law
  grind

theorem contrib (f : Point → R) :
    sumR P.xs (fun x =>
      sumR A.ids (fun j => wt A j * R.rat (bit (x ∈ A.path j))) * f x) =
    sumR A.ids (fun j => wt A j * sumR (A.path j) f) := by
  simp only [← sright]
  rw [swap]
  apply seq_sum
  intro j hj
  have nd : (A.path j).Nodup := (List.pairwise_map.mp (A.order j hj)).imp
    (fun h => Nat.ne_of_lt h.1 ∘ congrArg (fun x => (P.square t i x).1))
  rw [← restricted (F.valid.sub P.sub).order.nd nd (A.legal j hj) f,← smul]
  exact seq_sum _ _ _ (fun _ _ => by grind)

theorem marginal (f : Point → R) :
    sumR P.xs (fun x => R.rat (P.μ x) * f x) =
    sumR A.ids (fun j => wt A j * sumR (A.path j) (fun x => cell A x * f x)) := by
  rw [← contrib]
  apply seq_sum
  intro x hx
  rw [← A.balance x hx]
  unfold cell width Layout.windows wt
  dsimp only
  grind

theorem averageRate (w : Point → R) :
    rate P w = sumR A.ids (fun j => wt A j * entropy (A.path j) (cell A) w) :=
  marginal A (fun x => L (w x))

theorem onPath {j} (hj : j ∈ A.ids) : (A.path j).Pairwise (P.Separated t i) :=
  (List.pairwise_map.mp (A.order j hj)).imp_of_mem
    (fun {_ _} hx hy e => P.lift A.grid (A.legal _ hj hx) (A.legal _ hj hy) e)

theorem shortPath {j} (hj : j ∈ A.ids) : (A.path j).length ≤ cap k :=
  P.length_bound A.active (A.legal _ hj) ((onPath A hj).imp (fun h => h.1))

theorem pathTile {j} (hj : j ∈ A.ids) : Tiles A.windows.l A.windows.h (A.path j) 0 1 := by
  suffices ∀ l a, Tiles A.lo A.hi (l.map (P.square t i)) a 1 →
      Tiles A.windows.l A.windows.h l a 1 from this _ _ (A.tight j hj)
  intro l a e
  induction l generalizing a with
  | nil => exact e
  | cons x l ih =>
    rw [List.map_cons,Tiles] at e
    exact ⟨e.1,ih _ e.2⟩

theorem pathBound {j} (hj : j ∈ A.ids) {a : R} (ha : 1 ≤ a) :
    a * sumR (A.path j) (A.missedR B) ≤ R.rat (cap k:Rat) *
      (2*entropy (A.path j) (cell A) (cell A) + 8*(a*a)*
        (entropy (A.path j) (cell A) (label B) - entropy (A.path j) (cell A) (cell A))) :=
  intervalBound (pathTile A hj) (r:=B.l) (s:=B.h)
    (fun _ h => B.lower _ (A.legal _ hj h))
    (fun _ h => B.upper _ (A.legal _ hj h))
    ((onPath A hj).imp_of_mem (fun {_ _} hx hy e =>
      B.apart _ (A.legal _ hj hx) _ (A.legal _ hj hy) e))
    (fun _ h => unit A.windows (A.legal _ hj h))
    (fun _ h => unit B (A.legal _ hj h)) (shortPath A hj) ha

end EH26.Analytic
