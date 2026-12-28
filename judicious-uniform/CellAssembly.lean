module

public import CellMesh

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
noncomputable section
namespace AllColours.Bounded.Block
variable {r f i : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block} {G : Grid} {L : Layout}

def FirstBox (P : Data r a b d w) (G : Grid) :=
  ∀ v ∈ Ioo (0:ℝ) 1, v ≤ a → P.ordinary 0 v ≤ (G.o 0:ℝ)/G.q ∧
    P.late (Large.price P.clock) 1 0 v ≤ G.table.late 0

namespace Aligned
variable (g : B.Aligned G f L) (e : B.Fits P)
include g e

lemma bounds (hi : 0 < i) (hu : i < G.n-1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h : (g.mesh e).InCell i v) :
    P.ordinary 0 v ≤ (G.o i:ℝ)/G.q ∧ P.X 0 v ≤ (G.x i:ℝ)/f ∧
    P.V 0 v ≤ (G.terminal i:ℝ)/f ∧ P.late (Large.price P.clock) 1 0 v ≤ G.table.late i := by
  unfold Mesh.InCell at h
  rw [g.interior_eq e hi (by omega),g.interior_eq e (by omega) (by omega)] at h
  obtain ⟨c,hc,hb⟩ := parcel_ok e (g.cells i hi hu) hv ⟨h.1.le,h.2⟩
  simp only [fitCost,Bool.and_eq_true,vle,vdiv,vnat] at hb
  have hl := Nat.sub_le_sub_right e.rank.1 1
  have hh := Nat.sub_le_sub_right e.rank.2 1
  have hz : 0 < B.l-1 := by have := g.rank; omega
  exact ⟨(Costs.ordinary hc.cost hv hz hl hh L.prec).trans hb.1.1.1,
    (Right.x_box hc hv hl hh 0 L.prec).2.trans hb.1.1.2,
    (Right.v_box hc 0).2.trans hb.1.2,
    (late_bound e hv hc.cost hc.qpos hc.q.1).trans hb.2⟩

theorem assemble (left : FirstBox P G) :
    P.MeshBoxes (Large.price P.clock) G (g.mesh e) f := by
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
    exact group_ok e (g.cells i hi hu) (g.interior e (by omega) (by omega))
      (g.mass i hi hu).1 (g.mass i hi hu).2

end Aligned
end AllColours.Bounded.Block
