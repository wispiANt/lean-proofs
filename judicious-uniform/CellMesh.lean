module

public import CellLayout

@[expose] public section

open Set TwoColours TwoColours.Reduced
noncomputable section
namespace AllColours.Bounded.Block.Aligned
variable {r f : ℕ} {a b d w : ℝ} {P : Data r a b d w} {B : Block} {G : Grid} {L : Layout}
    (g : B.Aligned G f L) (e : B.Fits P)
include g e

lemma interior {i : ℕ} (hi : 0 < i) (hu : i < G.n) : P.point (L.s i) < 1 := by
  have h : ∀ j, i ≤ j → j < G.n → (L.s i).val ≤ (L.s j).val := by
    intro j hij
    induction j,hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih => exact fun h => (ih (by omega)).trans (g.step j (by omega) (by omega))
  exact P.point_lt (((h (G.n-1) (by omega) (by omega)).trans_lt g.top).trans_le
    (Nat.cast_le.mpr e.rank.1))

def mesh (g : B.Aligned G f L) (e : B.Fits P) : Mesh where
  n := G.n
  x i := if i = 0 then 0 else if i < G.n then P.point (L.s i) else 1
  zero := rfl
  last := by simp [show G.n ≠ 0 by have := g.size; omega]
  mono := by
    apply monotone_nat_of_le_succ
    intro i
    have hn := g.size
    by_cases hz : i = 0
    · subst i
      simpa [show 1 < G.n by omega] using P.ha.le.trans (P.point_start (L.s 1))
    simp only [hz,ite_false,Nat.succ_ne_zero]
    split
    · split
      · exact P.point_le (g.step _ (by omega) (by omega))
      · exact (g.interior e (by omega) (by omega)).le
    · rw [ite_eq_right (by omega : ¬ i+1 < G.n)]

lemma interior_eq {i : ℕ} (hi : 0 < i) (hu : i < G.n) :
    (g.mesh e).x i = P.point (L.s i) := by simp [mesh,hi.ne',hu]

lemma first : (g.mesh e).x 1 = a := by
  rw [g.interior_eq e (by decide) (by have := g.size; omega),Data.point,g.start]
  simp

lemma endpoint : (g.mesh e).x (G.n-1) = P.point (L.s (G.n-1)) :=
  g.interior_eq e (by have := g.size; omega) (by have := g.size; omega)

lemma last_v {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (h : (g.mesh e).InCell (G.n-1) v) :
    P.V 0 v ≤ (G.terminal (G.n-1):ℝ)/f := by
  have hm := h.1
  rw [g.endpoint e] at hm
  have hx := P.increasing.monotone hm.le
  rw [P.at_point] at hx
  have hq := (P.coord_eq v).1
  have hu : (1-v)/b ≤ 1-(L.s (G.n-1)).val/B.h := by
    rw [← hq,Q]
    exact sub_le_sub_left (div_le_div₀ ((L.s (G.n-1)).nn.trans hx) hx P.rank_pos
      (Nat.cast_le.mpr e.rank.2)) _
  simp only [Data.V,Nat.zero_add,pow_one,pow_zero,mul_one]
  exact (mul_le_mul ((P.toSplit.tilt_le r hv).trans e.odds.2) hu
    (div_nonneg (sub_nonneg.mpr hv.2.le) P.hb.le) B.t.hi.nn).trans g.terminal

end AllColours.Bounded.Block.Aligned
