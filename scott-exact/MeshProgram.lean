module

public import MeshHigh
public import MeshPrice
public import BlockStart
public import BlockEnd

@[expose] public section

/-! Assemble the shared mesh with the rank-block cost program. The
remaining real-variable row obligations are explicit in Rows. -/
open Set
namespace TwoColours.Cells.Mesh
open Reduced

variable {n r : ℕ} (t : Mesh) (a : Program n)

def program : Program n :=
  { a with L := t.l-1, H := t.H-1, prec := t.prec, cells := t.cells, count := t.count, x := t.x }

noncomputable def R := t.price t.initialFee

structure Checked (q : ℕ → Quote) (limit : ℕ) : Prop where
  mesh : t.check = true
  rank : 5 ≤ t.l
  shifts : t.bounded = true
  prices : t.priced q = true
  costs : (t.program a).Checked
  prefixTest : (t.program a).initialTest limit = true
  cap : a.cap.val < 1
  delta : t.delta.hi.val ≤ a.cap.val
  last : t.w.E.val ≤ (a.last:ℝ)/a.Q
  right : 1/Knots.endDen t.l ((a.last:ℝ)/a.Q) ≤ (a.ref:ℝ)/a.Q
  bands : a.ceilings t = true
  scale : 1/Knots.endDen t.l t.w.E.val ≤ a.budget.M.val

structure Rows (limit : ℕ) (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (index : ℝ → Fin (n+1)) (startAt : ℝ) : Prop where
  inc : MonotoneOn index (Ioo 0 t.w.E.val)
  first : ∀ v ∈ Ioo 0 (t.x 0).val, v < t.w.E.val → (index v).val < limit
  many : ∀ v ∈ Ioo (0:ℝ) 1, v < t.w.E.val →
    (a.many (index v)).row.Covers k.clock t.R k.strip.dh k.strip.m v
  band : ∀ v ∈ Ioo (0:ℝ) 1, v < t.w.E.val →
    (a.bands (index v)).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v
  start : Zero.Start k.clock t.R (cuts k.clock t.shifts) k.strip.m a.budget.B.val
    (a.ref/a.Q) (a.initial/a.Q) startAt
  grid : Zero.Grid k.clock t.R k.strip.dh k.strip.m (cuts k.clock t.shifts)
    a.budget.B.val (a.ref/a.Q) startAt (a.last/a.Q)
    ((a.tiles.map Zero.Tile.row).map (Zero.ZRow.val a.Q))

variable {t a} {q : ℕ → Quote} {limit : ℕ}

lemma displacement (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.check = true)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    : t.delta.Has k.strip.δ := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hf⟩,_⟩,_⟩ := ok
  have hb' : t.w.F.val < t.first.b.val := by
    by_contra! h
    rw [← Fr.vle] at h
    simp [h] at hb
  exact StripCell.initial_bound k hl hu ⟨ha,hb'⟩ hf

lemma below (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.check = true)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : eta k.clock v ≤ t.delta.hi.val := by
  have hd := displacement hl hu ok k
  have anti : AntitoneOn (eta k.clock) (Ico 0 1) := k.strip.data.anti
  refine (anti (by simp : (0:ℝ) ∈ Ico 0 1) ⟨hv.1.le,hv.2⟩ hv.1.le).trans ?_
  change (k.strip.h 0-0)/(1-0) ≤ _
  simpa [Strip.h,k.strip.lo] using hd.2

theorem weighted (h : t.Checked a q limit) (prices : t.evidence q)
    (high : ∀ i < t.count, ∀ j, 2 < j → (t.cells i).band.shift j = Fr.nat 0)
    (hl : t.l ≤ r) (hu : r ≤ t.H)
    (rows : ∀ k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val,
      ∃ index startAt, t.Rows a limit k index startAt) : Weighted r := by
  obtain ⟨k,m⟩ := realize hl hu h.mesh t.initialFee
  obtain ⟨index,startAt,b⟩ := rows k
  have hr := h.rank
  have lo : (t.program a).L ≤ r-1 := Nat.sub_le_sub_right hl 1
  have hi : r-1 ≤ (t.program a).H := Nat.sub_le_sub_right hu 1
  have sm : SmoothClock k.clock k.strip.dh k.strip.data.dy k.strip.m :=
    k.strip.data.smooth (by omega)
  refine Program.sound h.costs lo hi
    (show (t.program a).Models k.clock t.R k.strip.dh k.strip.data.dy k.strip.m
      t.shifts t.w.E.val index startAt from ?_) (by omega)
  refine ⟨sm,k.strip.data.strict,k.strip.data.anti,fun v _ => nn _ v,proposals h.shifts high,
    k.budget,admissible hl hu h.mesh h.prices prices k,h.cap,
    fun v hv => (below hl hu h.mesh k v hv).trans h.delta,
    k.end_stop (fun _ _ he => stop _ he),b.inc,b.many,b.band,
    Program.high hl hu (by omega) k b.band (fun _ he => stop _ he) h.scale h.bands,m.knots,?_,m.cover,
    Program.tiny_of_prefix h.costs.lower lo hi sm b.inc b.band b.first h.costs.positive
      h.prefixTest,
    b.start,b.grid,k.end_right (by omega) hl h.last h.right⟩
  intro p hp hp0 he
  obtain ⟨i,hi',hv,c,_⟩ := m.locate p hp hp0 he
  exact ⟨i,hi',⟨hv.1,hv.2.le⟩,c⟩

end TwoColours.Cells.Mesh
