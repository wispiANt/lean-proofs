module

public import OrderedRows

@[expose] public section

/-! Read the ordinary rows by one monotone index. The initial row is
open at both ends and the remaining rows include their left endpoint. -/
open Set
namespace TwoColours.Cells.Mesh
open Reduced

variable {t : Mesh} {a : Program t.count} {f : Frame} {r : ℕ} {v : ℝ}

lemma index_miss (ok : t.check = true) (hv : v < (t.x 0).val) : t.index v = 0 := by
  rw [index,dite_eq_right (miss ok hv)]

lemma index_hit (ok : t.check = true) {i : Fin t.count} (hv : t.hit v i) :
    t.index v = i.succ := by
  have h : ∃ j, t.hit v j := ⟨i,hv⟩
  have hs := h.choose_spec
  have m := t.ordered ok
  have eq : h.choose = i.val := by
    rcases lt_trichotomy h.choose i.val with a|a|a
    · exact (not_lt.mpr ((m a).trans hv.2.1) hs.2.2).elim
    · exact a
    · exact (not_lt.mpr ((m a).trans hs.2.1) hv.2.2).elim
  rw [index,dite_eq_left h]
  exact congrArg Fin.succ (Fin.ext eq)

lemma index_mono (ok : t.check = true) {C : Clock r} {R dh m : ℝ → ℝ} {u : Prices}
    (valid : t.Valid C R dh m u) (he : t.w.E.val < 1) :
    MonotoneOn t.index (Ioo 0 t.w.E.val) := by
  intro v hv w hw hvw
  rcases lt_or_ge v (t.x 0).val with small|left
  · rw [index_miss ok small]
    exact Fin.zero_le _
  obtain ⟨i,hi,vi,_⟩ := valid.locate v ⟨hv.1,hv.2.trans he⟩ left hv.2
  obtain ⟨j,hj,wj,_⟩ := valid.locate w ⟨hw.1,hw.2.trans he⟩ (left.trans hvw) hw.2
  rw [index_hit (i := ⟨i,hi⟩) ok ⟨hi,vi⟩,index_hit (i := ⟨j,hj⟩) ok ⟨hj,wj⟩]
  have hij : i ≤ j := by
    by_contra! h
    exact (not_le.mpr wj.2) (((valid.knots h).trans vi.1).trans hvw)
  exact Fin.le_def.mpr (Nat.succ_le_succ hij)

structure Covered (t : Mesh) (a : Program t.count)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val) : Prop where
  inc : MonotoneOn t.index (Ioo 0 t.w.E.val)
  first : ∀ v ∈ Ioo 0 (t.x 0).val, v < t.w.E.val → (t.index v).val < 1
  many : ∀ v ∈ Ioo (0:ℝ) 1, v < t.w.E.val →
    (a.many (t.index v)).row.Covers k.clock t.R k.strip.dh k.strip.m v
  band : ∀ v ∈ Ioo (0:ℝ) 1, v < t.w.E.val →
    (a.bands (t.index v)).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v


theorem orderedRows (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.check = true)
    (rows : t.rowsOK a f = true)
    (same : ∀ i : Fin t.count, a.bands i.succ = (t.cells i).band)
    (initial : ∀ v ∈ Ioo 0 (t.x 0).val, ∃ d : Span,
      Frame.Covers {f with density := d} k.clock k.strip.dh k.strip.m v) :
    t.Covered a k := by
  obtain ⟨_,valid⟩ := realize hl hu ok t.initialFee
  have both (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) (he : v < t.w.E.val) :
      (a.many (t.index v)).row.Covers k.clock t.R k.strip.dh k.strip.m v ∧
      (a.bands (t.index v)).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v := by
    have first := firstBand k ok rows initial
    simp only [rowsOK,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,Fr.vle] at rows
    rcases lt_or_ge v (t.x 0).val with small|left
    · rw [index_miss ok small]
      obtain ⟨d,h⟩ := initial v ⟨hv.1,small⟩
      have b := first v ⟨hv.1,small⟩ hv.2
      exact ⟨Frame.many h hv ((initialPrice ok small).trans rows.1.2)
        (b.cell.y.2.trans b.cell.top) rows.1.1.2,b⟩
    obtain ⟨i,hi,vi,h,_⟩ := valid.locate v hv left he
    let j : Fin t.count := ⟨i,hi⟩
    rw [index_hit (i := j) ok ⟨hi,vi⟩,same]
    have hd := displacement hl hu ok k
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
    have z := Piece.enclose k hl hu hd vi (ok.2 i hi).2
    exact ⟨Frame.many z hv (h.band.price.trans (rows.2 j).2)
      (h.band.cell.y.2.trans h.band.cell.top) (rows.2 j).1,h.band⟩
  refine ⟨index_mono ok valid k.hi,?_,fun v hv he => (both v hv he).1,
    fun v hv he => (both v hv he).2⟩
  intro v hv _
  rw [index_miss ok hv.2]
  exact Nat.zero_lt_one

end TwoColours.Cells.Mesh
