module

public import MeshInitial
public import OrderedIndex
public import ZeroMesh

@[expose] public section

/-! Ordinary rows and the conditional zero grid from finite checks. -/
namespace TwoColours.Cells.Mesh
open Reduced

variable (t : Mesh) (a : Program t.count)

def guard :=
  let last := Fr.frac a.last a.Q
  let one := Fr.nat 1
  decide (5 ≤ t.l) && !(one.le a.cap) && t.delta.hi.le a.cap &&
    t.w.E.le last && !(one.le last) &&
    (one.div (EndTest.den t.l last)).le (Fr.frac a.ref a.Q) &&
    (one.div (EndTest.den t.l t.w.E)).le a.budget.M

def costs (t : Mesh) (b : Program t.count) :=
  decide (0 < b.Q) && accept (Fr.nat (b.H+1)) b.cap b.X b.Y b.many &&
  Cells.positive b.bands b.L b.H b.prec b.budget &&
  b.short 1 && b.short 2 && Zero.Tile.check b.Q b.ref b.initial b.tiles &&
  Zero.Tile.run b.Q b.ref b.initial b.last (fun _ => 0) 0 0 0 b.tiles

def tests (q : ℕ → Quote) :=
  t.check && t.guard a && t.bounded && t.priced q && t.costs (t.program a) &&
    (t.program a).initialTest 1 && a.ceilings t

private lemma lt_one {x : Fr} (h : (!(Fr.nat 1).le x) = true) : x.val < 1 := by
  by_contra! hx
  have he : (Fr.nat 1).le x = true := by simpa using hx
  simp [he] at h

variable {t a} {r : ℕ} {q : ℕ → Quote}

theorem checked (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.tests a q = true) :
    t.Checked a q 1 := by
  simp only [tests,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hm,hg⟩,hb⟩,hp⟩,hc⟩,hi⟩,hs⟩ := ok
  obtain ⟨k,_⟩ := realize hl hu hm t.initialFee
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq,Fr.vle] at hg
  obtain ⟨⟨⟨⟨⟨⟨hr,cap⟩,hd⟩,he⟩,ht⟩,hu'⟩,hm'⟩ := hg
  have last := lt_one ht
  rw [Fr.vdiv,Fr.vnat,Nat.cast_one,EndTest.den_eq _ (k.e.1.le.trans he) last] at hu'
  rw [Fr.vdiv,Fr.vnat,Nat.cast_one,EndTest.den_eq _ k.e.1.le k.hi] at hm'
  simp only [Fr.frac,Fr.vdiv,Fr.vnat] at hu' he
  refine ⟨hm,hr,hb,hp,?_,hi,lt_one cap,hd,he,hu',hs,hm'⟩
  simp only [costs,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨scale,many⟩,pos⟩,first⟩,second⟩,zero⟩,tail⟩ := hc
  exact ⟨show 3 ≤ t.l-1 by omega,scale,many,pos,first,second,zero,tail⟩

theorem of_rows (h : t.Checked a q 1) (prices : t.evidence q)
    (high : ∀ i < t.count, ∀ j, 2 < j → (t.cells i).band.shift j = Fr.nat 0)
    (same : ∀ i : Fin t.count, a.bands i.succ = (t.cells i).band)
    {s : AffineCell} (pre : t.initialCheck s = true)
    (rows : t.rowsOK a (s.frame t.w t.l t.H t.prec) = true)
    {z : ZeroPlan} (zero : z.check t a = true)
    (hl : t.l ≤ r) (hu : r ≤ t.H) : Weighted r := by
  apply weighted h prices high hl hu
  intro k
  have init := initial hl hu h.mesh pre k
  have b := orderedRows k hl hu h.mesh rows same init
  obtain ⟨start,grid⟩ := ZeroPlan.sound z h high hl hu k (firstBand k h.mesh rows init) zero
  exact ⟨t.index,_,b.inc,b.first,b.many,b.band,start,grid⟩

end TwoColours.Cells.Mesh
