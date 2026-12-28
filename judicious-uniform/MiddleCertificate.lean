module

public import CellBands

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr TwoColours.Cells
namespace AllColours.Bounded
open Block

structure Certificate where
  block : Block
  wing : Wing
  right : Tree Tile
  layout : Layout
  grid : Grid
  f : ℕ
  early : ℕ → Fr
  late : ℕ → Fr
  E : Fr
  L : Fr

namespace Certificate
variable (C : Certificate)

def program : Program :=
  ⟨C.grid,C.f,C.block.bands C.wing C.right C.layout.prec,C.early,C.late,C.E,C.L⟩

def test (accept : Program → Bool) :=
  !(C.wing.anchor.c.le (nat 0)) && C.wing.anchor.c.le (nat 1) &&
  !(C.block.e.le (nat 0)) && C.block.e.le (nat 2) &&
  C.block.wingCheck C.wing && C.right.all C.block.tileCheck (nat 0) C.block.e &&
  C.block.firstCheck C.wing C.grid C.layout.prec &&
  C.block.layoutCheck C.grid C.f C.layout && accept C.program

def check := C.test Program.check

variable {C} {r : ℕ} {a b : ℝ}

/-- Only the rank and split interval remain as hypotheses after kernel evaluation. -/
theorem of_test {accept : Program → Bool}
    (valid : ∀ (D : Program) {r : ℕ} {a b d w : ℝ} (P : Data r a b d w) (M : Mesh),
      34 ≤ r → r ≤ 1023 → a-b/r ≤ d → r*w ≤ 2*b → D.Encloses P M →
      accept D → UnequalScalar r a b)
    (ok : C.test accept) (hr : 34 ≤ r) (hu : r ≤ 1023)
    (s : Large.Split a b) (rank : C.block.l ≤ r ∧ r ≤ C.block.h)
    (odds : C.block.t.Has (a/b)) : UnequalScalar r a b := by
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,vle,vnat,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,not_le] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc,hc'⟩,he⟩,he'⟩,hw⟩,ht⟩,hf⟩,hl⟩,hp⟩ := ok
  let d := a-b*C.wing.anchor.c.val/r
  let w := b*C.block.e.val/r
  have hb := s.hb
  have hr' : (34:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hd : a-b/r ≤ d := sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hb.le hc') hr0.le) _
  have hw' : r*w ≤ 2*b := by
    rw [show (r:ℝ)*w = b*C.block.e.val by unfold w; field_simp,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left he' hb.le
  have ha : b < a := by nlinarith [(le_div_iff₀ hb).mp s.lo]
  have h0 : 0 < d := lt_of_lt_of_le (sub_pos.mpr
    ((div_le_self hb.le (by linarith : (1:ℝ) ≤ r)).trans_lt ha)) hd
  have h1 : d < a := sub_lt_self _ (div_pos (mul_pos hb hc) hr0)
  have h2 : 0 < w := div_pos (mul_pos hb he) hr0
  have h3 : a+w < 1 := by nlinarith [s.sum]
  let P : Data r a b d w := ⟨s,by omega,h0,h1,h2,h3⟩
  have e : C.block.Fits P := ⟨rank,odds,rfl⟩
  have join : Data.coord r a b d = -C.wing.anchor.c.val := by
    unfold Data.coord d
    field_simp
    ring
  have g := align hl
  have left := first_ok e join hw g.rank hf
  exact valid C.program P (g.mesh e) hr hu hd hw'
    ⟨g.assemble e left,bands_ok e join hw ht C.layout.prec⟩ hp

theorem sound (ok : C.check) (hr : 34 ≤ r) (hu : r ≤ 1023)
    (s : Large.Split a b) (rank : C.block.l ≤ r ∧ r ≤ C.block.h)
    (odds : C.block.t.Has (a/b)) : UnequalScalar r a b :=
  of_test (accept := Program.check) (fun D {_ _ _ _ _} P M => D.sound P M) ok hr hu s rank odds

end Certificate
end AllColours.Bounded
