module

public import MeshProgram

@[expose] public section

/-! The initial interval has no uniform upper density. Its ordinary
rows do not use density, so choose the density span pointwise. -/
open Set
namespace TwoColours.Cells.Mesh
open Reduced

variable (t : Mesh) (s : AffineCell)

def initialCheck :=
  s.a.le (Fr.nat 0) && (t.x 0).le s.b && t.delta.inside s.delta &&
    s.basic t.w t.l t.H t.steps t.scale

variable {t s} {r : ℕ}

theorem initial (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.check = true)
    (h : t.initialCheck s = true)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (v : ℝ) (hv : v ∈ Ioo 0 (t.x 0).val) :
    ∃ d : Span, Frame.Covers {s.frame t.w t.l t.H t.prec with density := d}
      k.clock k.strip.dh k.strip.m v := by
  simp only [initialCheck,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_zero] at h
  obtain ⟨⟨⟨ha,hb⟩,hd⟩,hc⟩ := h
  have hbf := hc
  simp only [AffineCell.basic,Bool.and_eq_true,Fr.vle] at hbf
  have hv1 : v < 1 := ((hv.2.trans_le hb).trans_le hbf.1.1.1.1.1).trans
    (k.half.trans (by norm_num))
  obtain ⟨d,hd'⟩ := AffineCell.density_span k (show v ∈ Ioo (0:ℝ) 1 from ⟨hv.1,hv1⟩)
  exact ⟨d,(AffineCell.with_density t.prec k hl hu ⟨ha.trans hv.1.le,hv.2.trans_le hb⟩
    ((displacement hl hu ok k).widen hd) hv.1 hc hd').1⟩

end TwoColours.Cells.Mesh
