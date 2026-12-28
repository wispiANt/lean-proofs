module

public import LowLayout

@[expose] public section

open Set TwoColours TwoColours.Reduced
noncomputable section
namespace AllColours.Bounded.Block.LowAligned
variable {r f : ℕ} {a b d w : ℝ} {P : Data r a b d w} {B : Block} {G : Grid} {L : LowLayout}
    (g : B.LowAligned G f L) (e : B.Fits P)
include g e

lemma interior {i : ℕ} (hi : 0 < i) (hu : i < G.n) : P.point (L.s i) < 1 := by
  have h : ∀ j, i ≤ j → j < G.n → (L.s i).val ≤ (L.s j).val := by
    intro j hij
    induction j,hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih => exact fun h => (ih (by omega)).trans (g.step j (by omega) (by omega))
  exact P.point_lt (((h (G.n-1) (by omega) (by omega)).trans_lt g.top).trans_le
    (Nat.cast_le.mpr e.rank.1))

def mesh (g : B.LowAligned G f L) (e : B.Fits P) : Mesh where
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

end AllColours.Bounded.Block.LowAligned
open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
noncomputable section
namespace AllColours.Bounded.Block
variable {r f i : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block} {G : Grid} {L : LowLayout}

def LowFirstBox (P : Data r a b d w) (G : Grid) :=
  ∀ v ∈ Ioo (0:ℝ) 1, v ≤ a → P.ordinary 0 v ≤ (G.o 0:ℝ)/G.q ∧
    P.late (least P.clock) 1 0 v ≤ G.table.late 0

namespace LowAligned
variable (g : B.LowAligned G f L) (e : B.Fits P)
include g e

lemma bounds (hi : 0 < i) (hu : i < G.n-1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h : (g.mesh e).InCell i v) :
    P.ordinary 0 v ≤ (G.o i:ℝ)/G.q ∧ P.X 0 v ≤ (G.x i:ℝ)/f ∧
    P.V 0 v ≤ (G.terminal i:ℝ)/f ∧ P.late (least P.clock) 1 0 v ≤ G.table.late i := by
  unfold Mesh.InCell at h
  rw [g.interior_eq e hi (by omega),g.interior_eq e (by omega) (by omega)] at h
  obtain ⟨c,hc,hb⟩ := low_parcel_ok e (g.cells i hi hu) hv ⟨h.1.le,h.2⟩
  simp only [low_fitCost,Bool.and_eq_true,vle,vdiv,vnat] at hb
  have hl := Nat.sub_le_sub_right e.rank.1 1
  have hh := Nat.sub_le_sub_right e.rank.2 1
  have hz : 0 < B.l-1 := by have := g.rank; omega
  exact ⟨(Costs.ordinary hc.cost hv hz hl hh L.prec).trans hb.1.1.1,
    (Right.x_box hc hv hl hh 0 L.prec).2.trans hb.1.1.2,
    (Right.v_box hc 0).2.trans hb.1.2,
    (late_bound_for e hv hc.cost hc.qpos hc.q.1).trans hb.2⟩

theorem assemble (left : LowFirstBox P G) :
    P.MeshBoxes (least P.clock) G (g.mesh e) f := by
  have hn := g.size
  refine ⟨rfl,g.first e,?_,?_,?_,fun v hv h => (left v hv h).1,
    fun i hi hu v hv h => (g.bounds e hi hu hv h).1,
    fun i hi hu v hv h => (g.bounds e hi hu hv h).2.1,?_,?_,?_⟩
  · rw [g.endpoint e,show a+w = P.point B.e by rw [Data.point,e.width]]
    exact P.point_le g.width
  · rw [g.endpoint e,P.at_point]; exact g.finish
  · rw [g.endpoint e]; exact g.interior e (by omega) (by omega)
  · intro j hj hu v hv h
    rcases lt_or_eq_of_le (show j ≤ G.n-1 by omega) with h'|rfl'
    · exact (g.bounds e hj h' hv h).2.2.1
    subst j
    exact g.last_v e hv h
  · intro i hu v hv h
    rcases Nat.eq_zero_or_pos i with h0|hi
    · subst i
      exact (left v hv (h.2.trans_eq (g.first e))).2
    exact (g.bounds e hi hu hv h).2.2.2
  · intro i hi hu
    rw [g.interior_eq e hi (by omega),g.interior_eq e (by omega) (by omega)]
    exact low_group_ok e (g.cells i hi hu) (g.interior e (by omega) (by omega))
      (g.mass i hi hu).1 (g.mass i hi hu).2

end LowAligned
end AllColours.Bounded.Block
