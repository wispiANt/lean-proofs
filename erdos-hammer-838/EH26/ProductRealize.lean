module

public import EH26.ProductSample

/-! Construct a finite rational Product. The local tests have already
been applied to the common markers at the actual decisions. For the
counting interface one may therefore use singleton regions indexed by
the terminal words, and name a node by its slope rank. -/

@[expose] public section
namespace EH26.Geo.Words.Strategy
open EH25.Opt Erdos838.Geometry RealPlane Erdos838.Extraction.Plane

variable {c n : Nat} {A : Nat → Code} {ts : List Word}
    {g : Strategy c A}

namespace Enumeration
variable (e : Enumeration g ts n)

theorem different {u v : Fin ts.length} (lt : u < v) : e.word u ≠ e.word v := by
  intro h
  have p := e.ordered u v lt
  rw [h] at p
  grind

theorem injective {u v : Fin ts.length} (h : e.word u = e.word v) : u = v := by
  rcases Nat.lt_trichotomy u.val v.val with lt|eq|lt
  · exact False.elim (e.different (u:=u) (v:=v) lt h)
  · exact Fin.ext eq
  · exact False.elim (e.different (u:=v) (v:=u) lt h.symm)

noncomputable def product : Product ts.length where
  copies := c
  size r := (A r).last+1
  point u := g.pt n (e.word u)
  letter u := key (e.word u)
  sign r a b d := dir ((A r).sign a b d)
  node u v := g.first (e.word u) (e.word v)
  owner := id
  child u _ := u.val
  marker _ _ j x := ∃ u : Fin ts.length, u.val = j ∧ x = g.pt n (e.word u)
  band u r := g.bands (e.word u) r n

theorem singleton (v u : Fin ts.length) (t : Nat) (x : Erdos838.Geometry.Point) :
    e.product.marker v t (e.product.child u t) x ↔ x = g.pt n (e.word u) := by
  constructor
  · rintro ⟨w,p,rfl⟩
    change w.val = u.val at p
    rw [Fin.ext p]
  · exact fun h => ⟨u,rfl,h⟩

theorem valid (h : g.Ready ts n) (sp : ∀ w ∈ ts, Spells c A w) : e.product.Valid := by
  have pair (u v : Fin ts.length) (lt : u < v) :=
    h.pair (e.mem u) (e.mem v) (e.different lt) (Rat.le_of_lt (e.ordered _ _ lt))
  constructor
  · intro u v lt
    exact (h.firsts _ (e.mem _) _ (e.mem _) (e.different lt)).bound
  · intro u v lt
    exact (pair _ _ lt).1
  · intro v r hr
    exact Nat.lt_succ_of_le (sp _ (e.mem v) r hr)
  · intro u v lt a b ha hb
    rw [(e.singleton v u _ _).mp ha,(e.singleton v v _ _).mp hb]
    exact e.ordered _ _ lt
  · intro u v _
    exact ⟨u,rfl,rfl⟩
  · intro u v _
    exact ⟨v,rfl,rfl⟩
  · intro u v _
    exact ⟨v,rfl,rfl⟩
  · intro u v _
    exact ⟨u,rfl,rfl⟩
  · intro u v lt a ha
    rw [(e.singleton v u _ _).mp ha]
    exact (pair _ _ lt).2.2.1
  · intro u v lt b hb
    rw [(e.singleton u v _ _).mp hb]
    exact (pair _ _ lt).2.2.2
  · intro v r s lt hs
    exact h.bands _ (e.mem v) _ _ lt hs
  · intro u v w a b eq x y z hx hy hz
    rw [(e.singleton v u _ _).mp hx,(e.singleton v v _ _).mp hy,(e.singleton v w _ _).mp hz]
    apply (turn_iff (e.ordered _ _ a) (e.ordered _ _ b) _).mpr
    change g.first (e.word u) (e.word v) = g.first (e.word v) (e.word w) at eq
    apply h.triples _ (e.mem u) _ (e.mem v) _ (e.mem w) (e.different a) (e.different b)
      eq (pair _ _ a).1
    rw [eq]
    exact (pair _ _ b).1

end Enumeration

end EH26.Geo.Words.Strategy
