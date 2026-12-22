module

public import EH26.DenseAlbum

/-! A common triangle for every retained exit, read from the ordinary
observations. The fallback value is never used at a nonexceptional exit. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Album
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source
open Geo.Words.Game.Marker
variable {X P : Type} {k d N K : Nat} {s : Laws.Source X k d} {w : s.Sample}
    (A : Album s N P) (z : s.Cohort w) (i : s.Class w)
    (p : Pruning (Grid X)) (t : z.u.T i)

def seen (a : Nat) (x : X) := (A.read a x).obs.see (s.label x)

abbrev path (u : Nat) := (z.rep i p t u).1.1

theorem together {a : Nat} (ha : a < N)
    {u v : Nat} (hu : u ≤ z.last i p t) (hv : v ≤ z.last i p t)
    (e : z.name i a t (z.rep i p t u) = z.name i a t (z.rep i p t v)) :
    A.prior a (path z i p t u) = A.prior a (path z i p t v) := by
  obtain ⟨j,_,head,g⟩ := A.access a ha
  have m : a ∈ s.slots := by rw [A.hours]; exact List.mem_range.mpr ha
  exact g _ (z.history i p t hu) _ (z.history i p t hv)
    (z.common_head i p t m head hu hv e).1

theorem same {a : Nat} (ha : a < N)
    {u v : Nat} (hu : u ≤ z.last i p t) (hv : v ≤ z.last i p t)
    (e : z.name i (a+1) t (z.rep i p t u) = z.name i (a+1) t (z.rep i p t v)) :
    A.seen a (path z i p t u) = A.seen a (path z i p t v) := by
  rcases Nat.eq_or_lt_of_le ha with h|h
  · rw [show a+1=N from h] at e
    have r : u = v := by
      rcases Nat.lt_trichotomy u v with lt|eq|gt
      · exact False.elim (z.finish i p t A.hours lt hv e)
      · exact eq
      · exact False.elim (z.finish i p t A.hours gt hu e.symm)
    rw [r]
  exact A.exit _ h _ (z.history i p t hu) _ (z.history i p t hv)
    (A.together z i p t h hu hv e)

open Classical in
def marker (a n : Nat) : Face :=
  if h : ∃ u ≤ z.last i p t, z.name i (a+1) t (z.rep i p t u) = n then
    let x := path z i p t h.choose
    (A.seen a x).getD ⟨s.label x,s.label x,s.label x⟩
  else
    let x := z.spot i p t 0
    ⟨x,x,x⟩

theorem recorded {a u : Nat} (ha : a < N) (hu : u ≤ z.last i p t)
    (valid : A.seen a (path z i p t u) ≠ Option.none) :
    A.seen a (path z i p t u) =
      some (A.marker z i p t a (z.name i (a+1) t (z.rep i p t u))) := by
  classical
  have h : ∃ v ≤ z.last i p t, z.name i (a+1) t (z.rep i p t v) =
      z.name i (a+1) t (z.rep i p t u) := ⟨u,hu,rfl⟩
  rw [marker,dif_pos h]
  dsimp only
  rw [A.same z i p t ha h.choose_spec.1 hu h.choose_spec.2]
  cases e : A.seen a (path z i p t u) with
  | none => contradiction
  | some f => rfl

variable {G Z : Nat} (B : Album s ((k-1)*Z) P)
    {D : Type} {U : System D} (R : Register P X U)
    (l : Tape X k d K ((k-1)*Z)) (spell : s.Spelling l)
    (hz : 0 < Z)

include spell in
theorem revealed (first : R.prior = B.prior)
    (letters : ∀ x, ∀ a < (k-1)*Z, R.theta ((k-1)*Z) a x = l.letter x a) :
    R.Revealed (z.blocks i p t G hz B.hours) (path z i p t) := by
  intro a ha x hx y hy e
  refine ⟨?_,?_⟩
  · rw [first]
    exact B.together z i p t ha hx hy e
  · obtain ⟨_,_,head,_⟩ := B.access a ha
    change R.theta ((k-1)*Z) a _ = R.theta ((k-1)*Z) a _
    rw [letters _ _ ha,letters _ _ ha]
    exact (z.shared i p t l spell B.hours ha head hx hy e).2

end EH26.Dense.Album
