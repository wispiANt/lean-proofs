module

public import EH26.SlackGrid

/-! Round the two interval systems and use the new masses to
construct an actual calibrated dense observation. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


structure Windows (xs : List Point) (r : Point → Point → Prop) where
  l : Point → R
  h : Point → R
  positive : ∀ x ∈ xs, l x < h x
  lower : ∀ x ∈ xs, 0 ≤ l x
  upper : ∀ x ∈ xs, h x ≤ 1
  apart : ∀ x ∈ xs, ∀ y ∈ xs, r x y → h x ≤ l y
  canonical : ∀ x ∈ xs, ∀ y ∈ xs, (∀ z ∈ xs, r z x ↔ r z y) → l x = l y

namespace Windows
variable {xs : List Point} {r s : Point → Point → Prop} (W : Windows xs r)

def width (n : Nat) (x : Point) := near (W.h x) n - near (W.l x) n

def Valid (n : Nat) :=
  ∀ x ∈ xs, near (W.l x) n < near (W.h x) n ∧ 0 ≤ near (W.l x) n ∧
    near (W.h x) n ≤ 1 ∧ ∀ y ∈ xs, r x y → near (W.h x) n ≤ near (W.l y) n

theorem valid : Eventually W.Valid := by
  apply Geo.RealPlane.finite xs
  intro x hx
  apply (strict (W.positive x hx)).and
  apply (show Eventually (fun n => 0 ≤ near (W.l x) n) by
    simpa only [near_zero] using weak (W.lower x hx)).and
  apply (show Eventually (fun n => near (W.h x) n ≤ 1) by
    simpa only [near_one] using weak (W.upper x hx)).and
  apply Geo.RealPlane.finite xs
  intro y hy
  by_cases e : r x y
  · exact (weak (W.apart x hx y hy e)).mono fun n b _ => b
  exact ⟨0,fun _ _ h => False.elim (e h)⟩

def intervals {n} (v : W.Valid n) {w : Point → Rat}
    (weight : ∀ x ∈ xs, w x = W.width n x)
    (rel : ∀ x ∈ xs, ∀ y ∈ xs, s x y ↔ r x y) : Intervals xs s w where
  start x := near (W.l x) n
  pos x hx := by rw [weight _ hx,width]; have := (v x hx).1; grind
  lower x hx := (v x hx).2.1
  upper x hx := by rw [weight _ hx,width]; have := (v x hx).2.2.1; grind
  apart := by
    intro x hx y hy p
    rw [weight _ hx,width]
    have := (v x hx).2.2.2 _ hy ((rel _ hx _ hy).mp p)
    grind
  canonical := by
    intro x hx y hy e
    rw [W.canonical x hx y hy (fun z hz => by rw [← rel z hz x hx,← rel z hz y hy,e])]

end Windows

namespace Layout
variable (A : Layout P t i) (B : Windows P.xs (P.Separated t i))

def windows : Windows P.xs (P.Cross t i) where
  l x := A.lo (P.square t i x)
  h x := A.hi (P.square t i x)
  positive := A.pos
  lower := A.lower
  upper := A.upper
  apart := A.apart
  canonical := A.canonical

structure Ready (n : Nat) : Prop where
  prob : ∀ j ∈ A.ids, 0 < A.prob n j
  pos : ∀ x ∈ P.xs, 0 < A.mass n x
  bins : Inside P (A.mass n) t i
  intervals : A.windows.Valid n
  labels : B.Valid n

theorem eventually_ready (e : Interior P t i) : Eventually (A.Ready B) := by
  have a : Eventually (fun n => ∀ j ∈ A.ids, 0 < A.prob n j) :=
    Geo.RealPlane.finite _ fun j hj => (strict (A.nonempty j hj)).mono fun _ u => by
      unfold prob; grind
  have b : Eventually (fun n => ∀ x ∈ P.xs, 0 < A.mass n x) :=
    Geo.RealPlane.finite _ fun x hx => (A.tends hx).lt_rat (P.pos x hx)
  have c := inside (f:=A.mass) A.grid e (fun _ hx => A.tends hx)
  exact (a.and (b.and (c.and (A.windows.valid.and B.valid)))).mono
    fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

variable {A B} {n : Nat} (v : A.Ready B n)

def posterior : Posterior F := ⟨P.xs,P.sub,A.mass n,v.pos,A.normal n⟩

theorem same {x} (hx : x ∈ P.xs) :
    (posterior v).square t i x = P.square t i x := Inside.same (Q:=posterior v) v.bins A.grid rfl hx

def plan : Dense (posterior v) t i where
  grid := A.grid
  active := A.active
  law := sumLaw A.ids (A.prob n) v.prob (A.weights n)
  cells := A.cells
  order j h := A.order j (in_sumLaw.mp h)
  u := A.u n
  intervals := A.windows.intervals v.intervals
    (fun x hx => by rw [same v hx]; rfl)
    (fun x hx y hy => by rw [Posterior.Cross,Posterior.Cross,same v hx,same v hy])
  balanced := by
    intro c
    rw [chance,mean_sumLaw,← A.balanced n]
    apply total_eq
    intro x hx
    dsimp only
    rw [same v hx]; rfl
  p := B.width n
  labels := B.intervals v.labels (fun _ _ => rfl)
    (fun x hx y hy => by rw [Posterior.Separated,Posterior.Separated,same v hx,same v hy])

end Layout
end EH26.Slack
