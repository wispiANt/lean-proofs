module

public import Fusible.ClockGateProof

@[expose] public section

/-!
# `ClockRun` reduced to its index bound (`ClockRunIdx`)

`ClockRun` ((3)) has two conjuncts on a RUN row: `d_r ≥ 2` and `j + 2 ≤ d_r + B`.
The first is `ref_drop_two` (ClockGateProof.lean, every row). The second is the named premise
`ClockRunIdx`: the reference's visit to `Z(G)` and the successor run `S^{I+1}(G), …, [G, I+2]` cost
at least `j - B + 2` maps. Its content is the RUN itinerary of (first-base barrier, grid of
`Z G`, explicit successor run); it does not mention the operand, the grade or the race.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- (3), index part: on a RUN row a reference landing at `D_j` takes at least `j - B + 2` maps. -/
def ClockRunIdx : Prop := ∀ (C : ℕ) P v F g n L K, GRRow C P v F g n L K true →
  ∀ d j, DropC C (ref P v n) d (Dp C j) → j + 2 ≤ d + Bh C

/-- `ClockRun` from its index part. -/
theorem clockRun_of_idx (ci : ClockRunIdx) : ClockRun := by
  intro C P v F g n L K row d j hd
  exact ⟨ref_drop_two row hd, ci C P v F g n L K row d j hd⟩

/-- `Item3` from the 6 remaining premises, with `ClockRun` replaced by `ClockRunIdx`. -/
theorem item3_of_steps_clockidx (ci : ClockRunIdx) (r1 : GradeRun1) (mg : GradeMidGrid)
    (md : GradeMidDirect) (mc : GradeMidCross) (tl : GradeTail) : Item3 :=
  item3_of_steps_clock (clockRun_of_idx ci) r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.clockRun_of_idx
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps_clockidx
