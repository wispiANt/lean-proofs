-- `CWRefOne`: ColumnWalkCore.RefOne (reference one).
module

public import Fusible.ColumnWalkCore
public import Fusible.ReferenceBit

@[expose] public section

/-! **Reference one.** The column-walk input `ColumnWalkCore.RefOne` is proved
from the compiled `ReferenceBit.reference_floor_one`:
from M on the walk start `R_k` is the grid-k floor of r, the reference bit one is
`⌊r⌋_k + b_{k+1} ≤ r`, the real visit is a trace at cut 2 from `R_k`, and `τ ≥ e ≥ 0` is the
budget `k ≤ d₀ + K`. The new state keeps the roofs, cores, order, lag and projection,
so Y is unchanged; its visit starts at `R_{k+1}`, no earlier (`D ≥ d₀`) and at a higher index
(`j ≥ i+1`), so all three margins of (11) gain at least one. Nothing is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.CWRefOne
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- From M on, the walk start `R_k` is the grid-k floor of r. -/
theorem refAt_floor {v r : ℚ} {n k : ℕ} (hk : ColumnWalkCore.M v n ≤ k) :
    ColumnWalkCore.refAt v r n k = gridFloor r k := by
  unfold ColumnWalkCore.refAt
  rw [if_pos hk]
  unfold gridFloor
  rw [ColumnWalkCore.bit_eq, div_div_eq_mul_div, div_one]
  ring

/-- **RefOne proved.** At a real visit with `τ ≥ e ≥ 0` on a column
`M ≤ k < D`, a reference bit one moves the walk start to `R_{k+1} = R_k + b_{k+1}` and the
same projection Y is reached no earlier and at a higher index: level `e+1`, τ larger by one. -/
theorem refOne : ColumnWalkCore.RefOne := by
  intro P v X V r n D l H k data Mk _kD step st e e0 re lev te
  obtain ⟨d, kk, walk, hK, hd⟩ := ColumnWalkCore.Visit.real st.visit re
  have pj := st.proj
  unfold S3Project.Projection S3Project.First at pj
  obtain ⟨-, ⟨aN, -⟩, -, -, -, fY, -⟩ := pj
  have a1 : 1 ≤ st.cA.core := WalkAdapter.core_one st.cA
  have Y1 : 1 ≤ (st.cA.core + st.N) / 2 := by linarith
  have Mk1 : ColumnWalkCore.M v n ≤ k + 1 := by omega
  have step' := step
  rw [refAt_floor Mk, refAt_floor Mk1] at step'
  have one : gridFloor r k + bit (k+1) ≤ r := by
    rw [← step']
    exact (ReferenceBit.floor_bounds r (k+1)).2.1
  have walk' : CellTrace 2 (gridFloor r k) d (cellR ((st.cA.core + st.N) / 2) kk) := by
    rw [← refAt_floor Mk]
    exact walk
  have budget : k ≤ d + (hmax ((st.cA.core + st.N) / 2) + 1 + kk) := by
    have t := te
    unfold ColumnWalkCore.State.τ at t
    omega
  obtain ⟨-, -, -, D', j, path, dD, ij⟩ :=
    ReferenceBit.reference_floor_one data.ih data.fr data.below one fY Y1 walk' budget
  rw [← refAt_floor Mk1] at path
  have vis : ColumnWalkCore.Visit v (ColumnWalkCore.refAt v r n (k+1)) ((st.cA.core + st.N) / 2)
      (hmax ((st.cA.core + st.N) / 2) + 1 + j) (D' : ℤ) := by
    unfold ColumnWalkCore.Visit
    exact ⟨_, 0, D', 0, j, CellTrace.nil _, path, rfl, by simp, Or.inl rfl⟩
  refine ⟨ColumnWalkCore.State.mk st.A st.B st.sides st.cA st.cB st.order st.s st.N st.proj
    (hmax ((st.cA.core + st.N) / 2) + 1 + j) (D' : ℤ) vis, ?_, ?_, ?_⟩
  · unfold ColumnWalkCore.State.Real
    dsimp only
    omega
  · unfold ColumnWalkCore.State.Level ColumnWalkCore.State.A0 ColumnWalkCore.State.B0
      ColumnWalkCore.State.mA ColumnWalkCore.State.mB at lev ⊢
    dsimp only
    rcases lev with ⟨h1, h2⟩ | ⟨h1, h2, el⟩ | ⟨h1, h2, el⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, el⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, el⟩)
  · unfold ColumnWalkCore.State.τ
    dsimp only
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB.CWRefOne

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWRefOne.refAt_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWRefOne.refOne
