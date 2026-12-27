module

public import ZeroEnd

@[expose] public section

/-! Shared late-charge bounds at index zero. A nonincreasing suffix
encloses every later mesh cell. The initial ceiling need only cover the
ordinary term up to the first zero-index tile. -/
open Set
namespace TwoColours.Cells
open Reduced

structure ZeroPlan where
  start : ℕ
  suffix : ℕ → Fr
  index : ℕ → ℕ

namespace ZeroPlan
variable {n : ℕ} (z : ZeroPlan) (t : Mesh) (a : Program n)

def entry (i : ℕ) :=
  let b := (t.cells i).band
  ((b.late (t.l-1) (t.H-1) 0 t.prec).le (z.suffix i)) &&
  (z.suffix (i+1)).le (z.suffix i) &&
  ((Fr.frac z.start a.Q).le (t.x i) ||
    (b.box.diagZero (t.l-1) t.prec).le (Fr.frac a.initial a.Q))

def front :=
  let U := Fr.frac a.initial a.Q
  let b := a.bands 0
  (t.x 0).le (Fr.frac z.start a.Q) && (Fr.frac z.start a.Q).le t.w.E &&
  (Fr.frac a.ref a.Q).le U && (b.box.diagZero (t.l-1) t.prec).le U &&
  (U.add (b.late (t.l-1) (t.H-1) 0 t.prec)).le a.budget.B &&
  (U.add (z.suffix 0)).le a.budget.B && (List.range t.count).all (z.entry t a)

variable {z t a} {r : ℕ}

lemma suffix_anti (ok : z.front t a = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t.count) :
    (z.suffix j).val ≤ (z.suffix i).val := by
  simp only [front,entry,Bool.and_eq_true,List.all_eq_true,List.mem_range,Fr.vle] at ok
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ok.2 j (by omega)).1.2.trans (ih (by omega))

variable (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (hr : 5 ≤ t.l) (hl : t.l ≤ r) (hu : r ≤ t.H)
    (valid : t.Valid k.clock t.R k.strip.dh k.strip.m t.shifts)
    (prop : Proposals t.shifts) (ok : z.front t a = true)

lemma stopped {p : ℝ} (h : t.w.E.val ≤ p) :
    singleLate k.clock t.R (cuts k.clock t.shifts) 0 p = 0 := by
  have hp : t.R p = 0 := Mesh.stop _ h
  simp [singleLate,ell,hp]

include hr hl hu valid prop ok in
theorem suffix_ok (i : ℕ) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (h : (t.x i).val ≤ p) :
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
theorem start_ok
    (initial : ∀ v ∈ Ioo (0:ℝ) (t.x 0).val, v < 1 →
      (a.bands 0).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v) :
    Zero.Start k.clock t.R (cuts k.clock t.shifts) k.strip.m a.budget.B.val
      (a.ref/a.Q) (a.initial/a.Q) (z.start/a.Q) := by
  have suf := suffix_ok k hr hl hu valid prop ok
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
