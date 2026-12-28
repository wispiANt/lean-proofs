module

public import ClockInputs
public import KnotCheck

@[expose] public section

/-! A rational half-open cell in a rank block. Both branch comparisons
are evaluated once, including the right derivative at a knot. -/
open Set
namespace TwoColours.Cells
open Reduced

structure StripCell where
  a : Fr
  b : Fr
  logE : Diff
  logQ : Diff
  logV : Diff
  logB : Diff
  tau : Span
  factor : Span
  expZ : Span

namespace StripCell
variable (s : StripCell) (w : KnotBox) (l H : ℕ)

def twice (x : Fr) := (Fr.nat 2).mul x
def join (w : KnotBox) := (Fr.nat 1).sub w.c

def data : StripData :=
  ⟨⟨s.a,s.b⟩,⟨Fr.nat (l-1),Fr.nat (H-1)⟩,Span.pt w.E,Span.pt w.L,
    Span.pt w.c,Span.pt w.lam,(twice s.b).le (Fr.nat 1),(twice s.b).le (join w),
    s.logE,s.logQ,s.logV,s.logB⟩

def box := (s.data w l H).box s.tau s.factor s.expZ

def check (steps scale : ℕ) :=
  w.F.le s.a && s.b.le w.E &&
  ((twice s.b).le (Fr.nat 1) || (Fr.nat 1).le (twice s.a)) &&
  ((twice s.b).le (join w) || (join w).le (twice s.a)) &&
  (s.data w l H).check steps scale && (s.box w l H).check steps scale

variable {s w l H} {r steps scale : ℕ} {v : ℝ}

theorem sound (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hv : v ∈ Ico s.a.val s.b.val)
    (ok : s.check w l H steps scale = true) : (s.box w l H).Covers k v := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hh⟩,ht⟩,hd⟩,hc⟩ := ok
  refine StripBox.sound k ?_ hc
  refine StripData.inputs k ?_ ⟨ha.trans hv.1,hv.2.trans_le hb⟩ hd _ _ _
  refine ⟨⟨hv.1,hv.2.le⟩,?_,Span.point _,Span.point _,Span.point _,Span.point _,?_,?_⟩
  · change (Fr.nat (l-1)).val ≤ _ ∧ _ ≤ (Fr.nat (H-1)).val
    rw [Fr.vnat,Fr.vnat]
    exact ⟨Nat.cast_le.mpr (by omega),Nat.cast_le.mpr (by omega)⟩
  · simp only [data,twice,Fr.vle,Fr.vmul,Fr.vnat,Nat.cast_ofNat,Nat.cast_one] at hh ⊢
    constructor
    · intro h; linarith [hv.2]
    · intro h; rcases hh with h'|h'
      · exact h'
      · linarith [hv.1]
  · simp only [data,twice,join,Fr.vle,Fr.vmul,Fr.vnat,Nat.cast_ofNat,Nat.cast_one,Fr.vsub,
      max_eq_right (sub_nonneg.mpr k.join.2.le)] at ht ⊢
    constructor
    · intro h; linarith [hv.2]
    · intro h; rcases ht with h'|h'
      · exact h'
      · linarith [hv.1]

end StripCell
end TwoColours.Cells
