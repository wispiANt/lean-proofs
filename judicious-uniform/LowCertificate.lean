module

public import LowBands
public import LowMany
public import LowTail

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr TwoColours.Cells
namespace AllColours.Bounded
open Block

structure LowCertificate where
  block : Block
  wing : LowWing
  right : Tree LowTile
  layout : LowLayout
  grid : Grid
  f : ℕ
  early : ℕ → Fr
  late : ℕ → Fr
  E : Fr
  L : Fr
  δ : Fr

namespace LowCertificate
variable (C : LowCertificate)

def program : Program :=
  ⟨C.grid,C.f,C.block.low_bands C.wing C.right C.layout.prec,C.early,C.late,C.E,C.L⟩

def geometry :=
  !(C.wing.anchor.c.le (nat 0)) && C.wing.anchor.c.le (nat 1) &&
  !(C.block.e.le (nat 0)) && C.block.e.le (nat 2) &&
  C.block.low_wingCheck C.wing && C.right.all C.block.low_tileCheck (nat 0) C.block.e &&
  C.block.low_firstCheck C.wing C.grid C.layout.prec &&
  C.block.low_layoutCheck C.grid C.f C.layout

def check :=
  C.geometry && C.grid.check && C.grid.guard C.f && C.block.tailCheck C.grid &&
  C.block.valid && C.program.bands.lowMany C.block.height.lo C.δ C.E C.L &&
  (List.range (C.block.l-1-1)).all (fun i =>
    C.program.bands.test (i+1) (C.early i) (C.late i)) &&
  (C.program.total (C.block.l-1-1)).le (nat 1)

def common :=
  C.geometry && C.grid.check && C.grid.guard C.f && C.block.tailCheck C.grid &&
  C.block.valid && C.program.bands.lowMany C.block.height.lo C.δ C.E C.L

variable {C} {r : ℕ} {a b : ℝ}

theorem of_rows (ok : C.common) (hr : 4 ≤ r)
    (s : Large.Split a b) (lo : C.block.l = r) (hi : C.block.h = r)
    (odds : C.block.t.Has (a/b))
    (cap : ℕ → ℝ)
    (rows : ∀ {d w : ℝ} (P : Data r a b d w), r*w ≤ 2*b →
      C.program.bands.Covers P (least P.clock) →
      ∀ i < r-1-1, P.Row (least P.clock) 1 (i+1) (cap i))
    (total : C.grid.limit + ∑ i ∈ Finset.range (r-1-1), cap i ≤ 1) : UnequalScalar r a b := by
  simp only [common,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨geo,hg⟩,hguard⟩,tail⟩,valid⟩,hm⟩ := ok
  simp only [geometry,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,vle,vnat,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,not_le] at geo
  obtain ⟨⟨⟨⟨⟨⟨⟨hc,hc'⟩,he⟩,he'⟩,hw⟩,ht⟩,hf⟩,hl⟩ := geo
  let d := a-b*C.wing.anchor.c.val/r
  let w := b*C.block.e.val/r
  have hb := s.hb
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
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
  have e : C.block.Fits P := ⟨⟨lo.le,hi.ge⟩,odds,rfl⟩
  have join : Data.coord r a b d = -C.wing.anchor.c.val := by
    unfold Data.coord d
    field_simp
    ring
  have g := low_align hl
  have left := low_first_ok e join hw g.rank hf
  have bnd := low_bands_ok e join hw ht C.layout.prec
  have loc := P.local_low (least P.clock) C.grid (g.mesh e) e hi tail hg hguard
    (g.assemble e left)
  have many := Bands.low_many bnd (height_lower e valid) hm
  apply P.of_least many (fun i => if i = 0 then C.grid.limit else cap (i-1))
  · intro i hi'
    cases i with
    | zero => exact P.joined _ C.grid (g.mesh e) hg loc
    | succ i => simpa using rows P hw' bnd i (by omega)
  · conv_lhs => arg 1; rw [show r-1 = r-1-1+1 by omega]
    rw [Finset.sum_range_succ']
    simpa [add_comm] using total

theorem sound (ok : C.check) (hr : 4 ≤ r)
    (s : Large.Split a b) (lo : C.block.l = r) (hi : C.block.h = r)
    (odds : C.block.t.Has (a/b)) : UnequalScalar r a b := by
  unfold check at ok
  obtain ⟨ok,sum⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨base,rows⟩ := Bool.and_eq_true_iff.mp ok
  simp only [List.all_eq_true,List.mem_range] at rows
  let cap := fun i => (C.early i).val + (C.late i).val
  apply of_rows base hr s lo hi odds cap
  · intro d w P _ bnd i hi'
    exact Bands.row bnd (by omega : 0 < i+1) (by simp only [program,low_bands]; omega)
      (rows i (by omega))
  · simpa only [vle,Program.total_eq,lo,vnat,Nat.cast_one,program,cap] using sum

end LowCertificate
end AllColours.Bounded
