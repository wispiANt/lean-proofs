module

public import CellTree

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
noncomputable section
namespace AllColours.Bounded
namespace Data
variable {r : ℕ} {a b d w v : ℝ} (P : Data r a b d w)

def point (_P : Data r a b d w) (x : Fr) := a+b*x.val/r
include P in
lemma increasing : StrictMono (coord r a b) := by
  intro x y h
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (sub_lt_sub_right h a) P.hb) P.rank_pos
lemma at_point (x : Fr) : coord r a b (P.point x) = x.val := by
  have := P.hb
  have := P.rank_pos
  unfold coord point
  field_simp
  ring
lemma point_start (x : Fr) : a ≤ P.point x :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg P.hb.le x.nn) P.rank_pos.le)
lemma point_le {x y : Fr} (h : x.val ≤ y.val) : P.point x ≤ P.point y := by
  apply P.increasing.le_iff_le.mp
  rwa [P.at_point,P.at_point]
lemma between {x y : Fr} :
    v ∈ Icc (P.point x) (P.point y) ↔ coord r a b v ∈ Icc x.val y.val := by
  simp only [mem_Icc,← P.increasing.le_iff_le (a := P.point x) (b := v),
    ← P.increasing.le_iff_le (a := v) (b := P.point y),P.at_point]
lemma point_lt {x : Fr} (h : x.val < r) : P.point x < 1 := by
  rw [point,← lt_sub_iff_add_lt',show 1-a = b by linarith [P.sum],div_lt_iff₀ P.rank_pos]
  exact mul_lt_mul_of_pos_left h P.hb
end Data

namespace Block
structure Tile where
  ramp : Bool
  offer : Offer
  cap : Right

def tileCheck (B : Block) (x y : Fr) (c : Tile) :=
  (if c.ramp then y.le B.e else B.e.le x) &&
  B.coverCheck ⟨⟨x,y⟩,c.ramp⟩ c.offer c.cap

variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {x y : Fr} {c : Tile}

lemma tile_ok (e : B.Fits P) (ok : B.tileCheck x y c)
    (hv : v ∈ Ioo (0:ℝ) 1) (hs : Data.coord r a b v ∈ Icc x.val y.val) :
    c.cap.Covers P (Large.price P.clock) v ∧
    (B.rho ⟨⟨x,y⟩,c.ramp⟩).Has (P.rho v) := by
  obtain ⟨h,hc⟩ := Bool.and_eq_true_iff.mp ok
  have hu := P.between.mpr hs
  apply cover_sound e _ hc
  refine ⟨hv,(P.point_start x).trans hu.1,hs,?_⟩
  have he : a+w = P.point B.e := by rw [Data.point,e.width]
  change if c.ramp then v ≤ a+w else a+w ≤ v
  rw [he]
  split <;> rename_i hh <;> simp [hh] at h
  · exact hu.2.trans (P.point_le h)
  · exact (P.point_le h).trans hu.1

end Block
end AllColours.Bounded
