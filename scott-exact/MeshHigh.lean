module

public import MeshValues
public import BlockEnd

@[expose] public section

/-! Global factorial-tail inputs from the ordinary single-index bands. -/
open Set
namespace TwoColours.Cells
open Reduced

namespace Program
variable {n r : ℕ} (a : Program n) (t : Mesh)

def ceilings := (List.finRange (n+1)).all fun i =>
  let b := a.bands i
  ((Fr.nat (t.H-1)).mul b.box.hi).le a.budget.Y &&
    b.box.bhi.le a.budget.M && b.fee.le a.budget.P && b.box.late.le a.budget.F

variable {a t} {index : ℝ → Fin (n+1)} {R : ℝ → ℝ} {u : Prices}

theorem high (hl : t.l ≤ r) (hu : r ≤ t.H) (hr : 1 ≤ t.l)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (band : ∀ v ∈ Ioo (0:ℝ) 1, v < t.w.E.val →
      (a.bands (index v)).Covers k.clock R k.strip.dh k.strip.m u v)
    (stop : ∀ v, t.w.E.val ≤ v → R v = 0)
    (hend : 1/Knots.endDen t.l t.w.E.val ≤ a.budget.M.val)
    (ok : a.ceilings t = true) :
    High k.clock R k.strip.m a.budget.Y.val a.budget.M.val a.budget.P.val a.budget.F.val := by
  simp only [ceilings,List.all_eq_true,List.mem_finRange,forall_const,Bool.and_eq_true,
    Fr.vle,Fr.vmul,Fr.vnat] at ok
  refine ⟨Fr.nn _,Fr.nn _,Fr.nn _,Fr.nn _,?_,?_,?_,?_⟩
  · intro v hv
    rcases lt_or_ge v t.w.E.val with he|he
    · have hn : (↑(r-1:ℕ):ℝ) ≤ (↑(t.H-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hu 1
      exact (mul_le_mul hn (band v hv he).cell.y.2 (eta_nn _ hv)
        (Nat.cast_nonneg _)).trans (ok _).1.1.1
    · rw [k.end_eta he,mul_zero]
      exact Fr.nn _
  · intro v hv
    rcases lt_or_ge v t.w.E.val with he|he
    · exact (band v hv he).cell.scale.2.trans (ok _).1.1.2
    · exact (k.end_scale_le he hv.2).trans ((one_div_le_one_div_of_le
        (Knots.endDen_pos t.l k.e.1.le k.hi)
        (Knots.endDen_mono hr hl k.e.1.le le_rfl)).trans hend)
  · intro v hv
    rcases lt_or_ge v t.w.E.val with he|he
    · exact (band v hv he).price.trans (ok _).1.2
    · rw [stop _ he]
      exact Fr.nn _
  · intro v hv
    rcases lt_or_ge v t.w.E.val with he|he
    · exact (band v hv he).cell.f.trans (ok _).2
    · rw [stop _ he,zero_mul,mul_zero]
      exact Fr.nn _
end Program
end TwoColours.Cells
