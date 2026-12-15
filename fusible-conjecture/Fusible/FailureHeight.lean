module

public import Fusible.FirstMissingPartner
public import Fusible.GridTail

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- A failing height comparison forces its immediate successor onto a grid
strictly beyond the known global precision, at the successor's magnitude. -/
theorem first_bad_parent_height_floor {p : ℚ} (fp : IsFusible p) (ih : IH p)
    (fail : ¬ Good p) : hmax (6145/2048)+2 ≤ hmax p ∧
    ∀ m : ℕ, 3073/1024+(m:ℚ)/2048≤S p → hmax (6145/2048)+2+m ≤ hmax p := by
  obtain ⟨x,y,n,iv,miss⟩ := first_bad_parent_successor fp ih fail
  have fs : IsFusible (S p) := (succ_eq fp).1
  have gs : EnxLimit.Grid (S p) (hmax p+1) :=
    Splits.gridF fs (hmax_succ fp).le
  constructor
  · by_contra! low
    exact miss (conj_7_1_first_reference_grid iv fs gs (by omega))
  · intro m lo
    by_contra! low
    exact miss (conj_7_1_growing_grid iv m (by linarith) gs (by omega))

/-- A height-attaining split of a first failed parent has an operand
reaching the same global floor, less one. -/
theorem first_bad_parent_tall_arm {p : ℚ} (fp : IsFusible p) (ih : IH p)
    (bad : ¬Good p) (m : ℕ) (lo : 3073/1024+(m:ℚ)/2048≤S p) :
    ∃ a b, Split p a b ∧ hmax p=max (hmax a) (hmax b)+1 ∧
      hmax (6145/2048)+1+m≤max (hmax a) (hmax b) := by
  have floor := (first_bad_parent_height_floor fp ih bad).2 m lo
  have ppos : 0<p := by
    by_contra! nonpos
    exact bad (good_first_band ⟨p,fp⟩ (by linarith))
  obtain ⟨a,b,i,j,ha,hb,hv,ep,eh⟩ := fusH_inv (fusH_hmax fp) (ne_of_gt ppos)
  have h₁ := le_hmax ha
  have h₂ := le_hmax hb
  have lower := Splits.fuse_lb ha.isFusible hb.isFusible hv ep
  refine ⟨a,b,⟨ha.isFusible,hb.isFusible,hv,ep.symm⟩,?_,?_⟩ <;> omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_bad_parent_height_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_bad_parent_tall_arm
