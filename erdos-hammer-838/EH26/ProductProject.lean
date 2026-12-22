module

public import EH26.ProductGame

/-! Distinct replies in a copy meet at the first differing node. For
three letters the later of the two nodes determines the test used.
Extract all the hypotheses used in the product construction. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt RealPlane
variable {k c r x y z : Nat} {A : Nat → Code}

namespace Arena
variable (g : Arena k c A)

noncomputable def time (r : Nat) := splitAt (g.tree r)

theorem history {w v : Word} {t : Nat} (a : Spells c A w) (b : Spells c A v)
    (past : Past c g.time w v t) (r : Nat) (hr : r < c) :
    SamePast (g.tree r) t (key w r) (key v r) := by
  intro s hs
  rcases Nat.lt_trichotomy (key w r) (key v r) with lt|eq|gt
  · exact (first_answer (g.conflict hr lt (b r hr))).2 s
      (Nat.lt_of_lt_of_le hs (past r hr (by omega)))
  · rw [eq]
  · have e := past r hr (by omega)
    unfold time at e
    rw [symmetric] at e
    exact ((first_answer (g.conflict hr gt (a r hr))).2 s (Nat.lt_of_lt_of_le hs e)).symm

theorem projected {M : Moves} {p : Pt} {I : Interval}
    (hr : r < c) (h : LegalPlay (A r) (g.tree r) y M p I)
    (xy : x < y) (yz : y < z) (hz : z ≤ (A r).last) :
    let q := g.tree r
    let s := g.time r x y
    let t := g.time r y z
    Test (dir ((A r).sign x y z)) (M s (q s x)) (M (max s t) (q (max s t) y)) (M t (q t z)) := by
  intro q s t
  have hy : y ≤ (A r).last := by omega
  have l := g.split hr xy hy
  have a : 0 < q s x := l.2.1
  have b : q s x < q s y := l.2.2.1
  have u := g.split hr yz hz
  have d : 0 < q t y := u.2.1
  have e : q t y < q t z := u.2.2.1
  rcases Nat.lt_trichotomy s t with lt|eq|gt
  · rw [Nat.max_eq_right (Nat.le_of_lt lt)]
    have same := (first_answer (g.conflict hr yz hz)).2 s lt
    exact h.mixedLeft s t lt d x y z xy yz hz a b same rfl d e
  · rw [eq,Nat.max_self]
    rw [eq] at a b
    exact h.three t d x y z xy yz hz a b e
  · rw [Nat.max_eq_left (Nat.le_of_lt gt)]
    have same := (first_answer (g.conflict hr xy hy)).2 t gt
    exact h.mixedRight t s gt (Nat.lt_trans a b) x y z xy yz hz d e same rfl a b

end Arena

noncomputable def Win.strategy (g : Win k c A) : Strategy c A where
  time := g.arena.time
  move w r t x := (g.give w r t (g.arena.tree r t x)).contains
  point := g.point
  bands w r := (g.band w r).atN
  symm r := symmetric (g.arena.tree r)
  stages r hr s hs x y z t xy hy zt ht le := by
    have a := g.arena.split hr xy hy
    have b := g.arena.split hs zt ht
    rw [← a.2.2.2,← b.2.2.2]
    exact g.arena.order _ _ le b.1
  shared w v hw hv t h r hr x := by
    rw [g.publicMove w v hw hv _ (g.arena.history hw hv h) _ hr]
  own w hw r hr x hx ne := by
    apply (g.plays w hw r hr).own
    rcases Nat.lt_trichotomy (key w r) x with lt|eq|gt
    · exact (g.arena.split hr lt hx).2.1
    · exact False.elim (ne eq.symm)
    · rw [Arena.time,symmetric]
      have a := g.arena.split hr gt (hw _ hr)
      exact Nat.lt_trans a.2.1 a.2.2.1
  horizontal w hw r hr x y xy hy eq := by
    subst y
    have a := g.arena.split hr xy hy
    exact (g.plays w hw r hr).horizontal _ (Nat.lt_trans a.2.1 a.2.2.1)
      x _ xy hy a.2.1 a.2.2.1
  incoming w hw r hr x hx p hp := by
    have a := g.arena.split hr hx (hw _ hr)
    exact Interval.test ((g.plays w hw r hr).leftBand _ (Nat.lt_trans a.2.1 a.2.2.1)
      _ hx a.2.1 a.2.2.1 p hp)
  outgoing w hw r hr y xy hy p hp := by
    have a := g.arena.split hr xy hy
    exact Interval.test ((g.plays w hw r hr).rightBand _ a.2.1 y xy hy a.2.2.1 p hp)
  disjoint w hw r s lt hs := (g.separated w hw r s lt hs).strict.mono (fun _ h => by grind)
  triple w hw r hr x y z xy yz hz eq a b d ha hb hd := by
    subst y
    exact (g.arena.projected hr (g.plays _ hw r hr) xy yz hz a b d ha hb hd).2.2

theorem project {u : Family} (m : Marked u) : Markers u := by
  intro n hn
  obtain ⟨c,A,p,⟨g⟩⟩ := m n hn
  exact ⟨c,A,p,⟨g.strategy⟩⟩

theorem traces : TraceProducts Marked := of_markers (fun _ _ _ _ h => project h)

theorem product : EH25.Opt.Product Marked tests := trace_product traces

theorem localSigns : Speed.LocalSigns Marked :=
  fun k hk a ha h => Words.localSigns k hk a ha (project h)

end EH26.Geo.Words.Game
