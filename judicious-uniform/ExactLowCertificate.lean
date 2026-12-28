module

public import BlockCertificate
public import ExactLowProgram

@[expose] public section

/- The low guardLow requires three trials. Reuse the mesh and price
evidence without changing the original certificate type. -/

-- From MeshProgram.lean
open Set
namespace TwoColours.Cells.Mesh
open Reduced

variable {n r : ℕ} (t : Mesh) (a : Program n)
structure LowChecked (q : ℕ → Quote) (limit : ℕ) : Prop where
  mesh : t.check = true
  rank : 4 ≤ t.l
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

variable {t a} {q : ℕ → Quote} {limit : ℕ}
theorem weightedLow (h : t.LowChecked a q limit) (prices : t.evidence q)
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
  refine Program.soundLow h.costs lo hi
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

-- From ZeroEnd.lean
open Set
namespace TwoColours.Cells
open Reduced

namespace EndTest

variable (Q : ℕ) (w : Zero.Tile)
variable {Q w} {t : Mesh} {r i : ℕ}
lemma inner_okLow (hr : 4 ≤ t.l) (hl : t.l ≤ r) (hu : r ≤ t.H)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (v : t.Valid k.clock t.R k.strip.dh k.strip.m t.shifts)
    (pos : 0 < (left Q w).val) (ord : (left Q w).val ≤ (right Q w).val)
    (top : (right Q w).val < 1) (ok : inner Q w t i = true) :
    Zero.Covers k.clock k.strip.dh k.strip.m (w.row.val Q) := by
  simp only [inner,Bool.and_eq_true,decide_eq_true_eq,Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨⟨hi,ha⟩,hb⟩,hd⟩,hD⟩,hM⟩,hT⟩ := ok
  rw [left_val] at ha pos ord
  rw [right_val] at hb top ord
  refine TransferCell.sharp_zero (L := t.l-1) (H := t.H-1) (prec := t.prec)
    (c := t.cells i) (R := t.R) (u := t.shifts)
    (by omega) (by omega) (by omega) pos ord top ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Zero.ZRow.val,Zero.Tile.row,Int.cast_natCast]
    positivity
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hd
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hD
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hM
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hT
  · intro p hp
    exact v.cover i hi p ⟨ha.trans_lt hp.1,hp.2.trans_le hb⟩

end EndTest
end TwoColours.Cells

-- From ZeroSuffix.lean
open Set
namespace TwoColours.Cells
open Reduced
namespace ZeroPlan
variable {n : ℕ} (z : ZeroPlan) (t : Mesh) (a : Program n)
variable {z t a} {r : ℕ}
variable (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (hr : 4 ≤ t.l) (hl : t.l ≤ r) (hu : r ≤ t.H)
    (valid : t.Valid k.clock t.R k.strip.dh k.strip.m t.shifts)
    (prop : Proposals t.shifts) (ok : z.front t a = true)

include hr hl hu valid prop ok in
theorem suffix_okLow (i : ℕ) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (h : (t.x i).val ≤ p) :
    singleLate k.clock t.R (cuts k.clock t.shifts) 0 p ≤ (z.suffix i).val := by
  rcases lt_or_ge p t.w.E.val with he|he
  · obtain ⟨j,hj,hp',hc,_⟩ := valid.locate p hp
      ((valid.knots (Nat.zero_le i)).trans h) he
    have hij : i ≤ j := by
      by_contra! hji
      exact (not_lt.mpr ((valid.knots hji).trans h)) hp'.2
    refine (Band.late_ok hc.band (Nat.sub_le_sub_right hl 1) (Nat.sub_le_sub_right hu 1)
      (by omega : 0 < r-1) prop hp (Mesh.nn _ _) t.prec).trans
        (le_trans ?_ (suffix_anti ok hij hj.le))
    simp only [front,entry,Bool.and_eq_true,List.all_eq_true,List.mem_range,Fr.vle] at ok
    exact (ok.2 j hj).1.1
  · rw [stopped k he]
    exact Fr.nn _

include hr hl hu valid prop ok in
theorem start_okLow
    (initial : ∀ v ∈ Ioo (0:ℝ) (t.x 0).val, v < 1 →
      (a.bands 0).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v) :
    Zero.Start k.clock t.R (cuts k.clock t.shifts) k.strip.m a.budget.B.val
      (a.ref/a.Q) (a.initial/a.Q) (z.start/a.Q) := by
  have suf := suffix_okLow k hr hl hu valid prop ok
  simp only [front,entry,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,
    Fr.vle,Fr.vadd,Fr.frac,Fr.vdiv,Fr.vnat] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,hE⟩,hb⟩,hm⟩,hlate⟩,hs⟩,cells⟩ := ok
  have hL : 1 ≤ t.l-1 := by omega
  have hj : 0 < r-1 := by omega
  have lo := Nat.sub_le_sub_right hl 1
  have hi := Nat.sub_le_sub_right hu 1
  refine ⟨by positivity,hb,?_,?_⟩
  · intro v hv
    have he := hv.2.trans_le hE
    have hv1 := he.trans k.hi
    rcases lt_or_ge v (t.x 0).val with hf|hf
    · exact (Box.diagZero_ok (initial v ⟨hv.1,hf⟩ hv1).cell hL lo t.prec).trans hm
    obtain ⟨j,hj',h,hc,_⟩ := valid.locate v ⟨hv.1,hv1⟩ hf he
    refine (Box.diagZero_ok hc.band.cell hL lo t.prec).trans ?_
    exact (cells j hj').2.resolve_left (not_le.mpr (h.1.trans_lt hv.2))
  · intro p hp
    rcases lt_or_ge p (t.x 0).val with hf|hf
    · exact (add_le_add le_rfl (Band.late_ok (initial p ⟨hp.1,hf⟩ hp.2)
        lo hi hj prop hp (Mesh.nn _ _) t.prec)).trans hlate
    exact (add_le_add le_rfl (suf 0 p hp hf)).trans hs

end ZeroPlan
end TwoColours.Cells

-- From ZeroMesh.lean
open Set
namespace TwoColours.Cells.ZeroPlan
open Reduced EndTest

variable {n : ℕ} (z : ZeroPlan) (t : Mesh) (a : Program n)
variable {z t a} {r : ℕ} {q : ℕ → Quote} {limit : ℕ}

private lemma grid_okLow
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (hr : 4 ≤ t.l) (hl : t.l ≤ r) (hu : r ≤ t.H)
    (valid : t.Valid k.clock t.R k.strip.dh k.strip.m t.shifts)
    (prop : Proposals t.shifts) (front : z.front t a = true)
    (hQ : 0 < a.Q) {b : ℕ} {ws : List Zero.Tile} (ok : z.walk t a b ws = true) :
    Zero.Grid k.clock t.R k.strip.dh k.strip.m (cuts k.clock t.shifts)
      a.budget.B.val (a.ref/a.Q) (z.start/a.Q) (b/a.Q)
      ((ws.map Zero.Tile.row).map (Zero.ZRow.val a.Q)) := by
  have hQ' : (0:ℝ) < a.Q := by exact_mod_cast hQ
  induction ws generalizing b with
  | nil =>
    simp only [walk,decide_eq_true_eq] at ok
    subst b
    exact Zero.Grid.nil
  | cons w ws ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨h,ha⟩,hb⟩,hu'⟩,hd⟩,next⟩ := ok
    subst b
    have pos : 0 < (left a.Q w).val := by
      simp only [left,Fr.frac,Fr.vdiv,Fr.vnat]
      positivity
    have ord : (left a.Q w).val ≤ (right a.Q w).val := by
      simp only [left,right,Fr.frac,Fr.vdiv,Fr.vnat]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hQ'.le
    have top : (right a.Q w).val < 1 := by
      simp only [right,Fr.frac,Fr.vdiv,Fr.vnat]
      exact (div_lt_one hQ').mpr (Nat.cast_lt.mpr hb)
    have left' : (w.row.val a.Q).a = (w.a:ℝ)/a.Q := by
      simp [Zero.Tile.row,Zero.ZRow.val]
    have right' : (w.row.val a.Q).b = (↑(w.a+w.width:ℕ):ℝ)/a.Q := by
      simp [Zero.Tile.row,Zero.ZRow.val]
    have U : (w.row.val a.Q).U = (Fr.frac w.U a.Q).val := by
      simp [Zero.Tile.row,Zero.ZRow.val,Fr.frac]
    have H : Zero.Covers k.clock k.strip.dh k.strip.m (w.row.val a.Q) ∧
        ∀ p ∈ Ioo (0:ℝ) 1, (w.row.val a.Q).a ≤ p →
          (w.row.val a.Q).U + singleLate k.clock t.R (cuts k.clock t.shifts) 0 p ≤
            a.budget.B.val := by
      unfold data at hd
      dsimp only at hd
      split at hd
      next he =>
        simp only [Bool.and_eq_true,Fr.vle] at hd
        refine ⟨tail_ok (by omega) hl hu k ord top hd.1,?_⟩
        intro p _ hp
        rw [Fr.vle,left_val] at he
        rw [U,stopped k (he.trans hp),add_zero]
        exact hd.2
      next =>
        simp only [Bool.and_eq_true,Fr.vle,Fr.vadd] at hd
        refine ⟨inner_okLow hr hl hu k valid pos ord top hd.1,?_⟩
        intro p hp hp'
        have idx := hd.1
        simp only [EndTest.inner,Bool.and_eq_true,Fr.vle,left_val] at idx
        have late := suffix_okLow k hr hl hu valid prop front (z.index w.a) p hp
          (idx.1.1.1.1.1.2.trans hp')
        rw [U]
        exact (add_le_add le_rfl late).trans hd.2
    rw [← right',List.map_cons,List.map_cons]
    refine Zero.Grid.push H.1 ?_ H.2 ?_
    · rw [U,Fr.frac,Fr.vdiv,Fr.vnat,Fr.vnat]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hu') hQ'.le
    · rw [left']
      exact ih next

theorem soundLow (z : ZeroPlan) (h : t.LowChecked a q limit)
    (high : ∀ i < t.count, ∀ j, 2 < j → (t.cells i).band.shift j = Fr.nat 0)
    (hl : t.l ≤ r) (hu : r ≤ t.H)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (initial : ∀ v ∈ Ioo (0:ℝ) (t.x 0).val, v < 1 →
      (a.bands 0).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v)
    (ok : z.check t a = true) :
    Zero.Start k.clock t.R (cuts k.clock t.shifts) k.strip.m a.budget.B.val
      (a.ref/a.Q) (a.initial/a.Q) (z.start/a.Q) ∧
    Zero.Grid k.clock t.R k.strip.dh k.strip.m (cuts k.clock t.shifts)
      a.budget.B.val (a.ref/a.Q) (z.start/a.Q) (a.last/a.Q)
      ((a.tiles.map Zero.Tile.row).map (Zero.ZRow.val a.Q)) := by
  obtain ⟨_,valid⟩ := Mesh.realize hl hu h.mesh t.initialFee
  have prop := Mesh.proposals h.shifts high
  rw [check,Bool.and_eq_true] at ok
  exact ⟨start_okLow k h.rank hl hu valid prop ok.1 initial,
    grid_okLow k h.rank hl hu valid prop ok.1 h.costs.scale ok.2⟩

end TwoColours.Cells.ZeroPlan

-- From MeshCertificate.lean
namespace TwoColours.Cells.Mesh
open Reduced

variable (t : Mesh) (a : Program t.count)

def guardLow :=
  let last := Fr.frac a.last a.Q
  let one := Fr.nat 1
  decide (4 ≤ t.l) && !(one.le a.cap) && t.delta.hi.le a.cap &&
    t.w.E.le last && !(one.le last) &&
    (one.div (EndTest.den t.l last)).le (Fr.frac a.ref a.Q) &&
    (one.div (EndTest.den t.l t.w.E)).le a.budget.M

def testsLow (q : ℕ → Quote) :=
  t.check && t.guardLow a && t.bounded && t.priced q && t.costs (t.program a) &&
    (t.program a).initialTest 1 && a.ceilings t

private lemma lt_one {x : Fr} (h : (!(Fr.nat 1).le x) = true) : x.val < 1 := by
  by_contra! hx
  have he : (Fr.nat 1).le x = true := by simpa using hx
  simp [he] at h

variable {t a} {r : ℕ} {q : ℕ → Quote}

theorem checkedLow (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.testsLow a q = true) :
    t.LowChecked a q 1 := by
  simp only [testsLow,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hm,hg⟩,hb⟩,hp⟩,hc⟩,hi⟩,hs⟩ := ok
  obtain ⟨k,_⟩ := realize hl hu hm t.initialFee
  simp only [guardLow,Bool.and_eq_true,decide_eq_true_eq,Fr.vle] at hg
  obtain ⟨⟨⟨⟨⟨⟨hr,cap⟩,hd⟩,he⟩,ht⟩,hu'⟩,hm'⟩ := hg
  have last := lt_one ht
  rw [Fr.vdiv,Fr.vnat,Nat.cast_one,EndTest.den_eq _ (k.e.1.le.trans he) last] at hu'
  rw [Fr.vdiv,Fr.vnat,Nat.cast_one,EndTest.den_eq _ k.e.1.le k.hi] at hm'
  simp only [Fr.frac,Fr.vdiv,Fr.vnat] at hu' he
  refine ⟨hm,hr,hb,hp,?_,hi,lt_one cap,hd,he,hu',hs,hm'⟩
  simp only [costs,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨scale,many⟩,pos⟩,first⟩,second⟩,zero⟩,tail⟩ := hc
  exact ⟨show 3 ≤ t.l-1 by omega,scale,many,pos,first,second,zero,tail⟩

theorem of_rowsLow (h : t.LowChecked a q 1) (prices : t.evidence q)
    (high : ∀ i < t.count, ∀ j, 2 < j → (t.cells i).band.shift j = Fr.nat 0)
    (same : ∀ i : Fin t.count, a.bands i.succ = (t.cells i).band)
    {s : AffineCell} (pre : t.initialCheck s = true)
    (rows : t.rowsOK a (s.frame t.w t.l t.H t.prec) = true)
    {z : ZeroPlan} (zero : z.check t a = true)
    (hl : t.l ≤ r) (hu : r ≤ t.H) : Weighted r := by
  apply weightedLow h prices high hl hu
  intro k
  have init := initial hl hu h.mesh pre k
  have b := orderedRows k hl hu h.mesh rows same init
  obtain ⟨start,grid⟩ := ZeroPlan.soundLow z h high hl hu k (firstBand k h.mesh rows init) zero
  exact ⟨t.index,_,b.inc,b.first,b.many,b.band,start,grid⟩

end TwoColours.Cells.Mesh

-- From BlockCertificate.lean
namespace TwoColours.Cells
open Reduced
namespace Certificate
variable (b : Certificate)

def checkLow (q : ℕ → Quote) :=
  b.mesh.testsLow b.program q && b.mesh.initialCheck b.first &&
  b.mesh.rowsOK b.program (b.first.frame b.mesh.w b.mesh.l b.mesh.H b.mesh.prec) &&
  b.zero.check b.mesh b.program

theorem weightedLow {q : ℕ → Quote} (prices : b.mesh.evidence q) (ok : b.checkLow q = true)
    {r : ℕ} (hl : b.raw.l ≤ r) (hu : r ≤ b.raw.H) : Weighted r := by
  simp only [checkLow,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨testsLow,pre⟩,rows⟩,zero⟩ := ok
  refine Mesh.of_rowsLow (t := b.mesh) (a := b.program) (Mesh.checkedLow (t := b.mesh) (a := b.program) hl hu testsLow) prices ?_ ?_ pre rows zero hl hu
  · intro i _ j hj
    simp [mesh,not_le.mpr hj]
  · intro i
    rfl

end Certificate
end TwoColours.Cells
