module

public import EH26.JointSupply

/-! Separate ordinary gain from pruning. W is only a finite bookkeeping
bound for the two tests. Its value can be chosen arbitrarily late and
need not be uniform. The actual combined budget is controlled by δ. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt EH26.Cells.Grid

def Flexible := CheapLevels fun k z => Choices k fun ρ G Z =>
  ∀ δ : Rat, 0 < δ → ∀ M : Nat, ∃ C K : Nat, ∀ D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
    ∃ S : Band.Source k d, ∃ m ≥ M, ∃ W : Nat, ∃ o : Laws.Ordinary S ρ G Z K W,
      ∃ w : o.s.Sample, ∃ f : o.Finish w m,
      o.s.L.mean (fun x => (o.a.g x:Rat)) ≤ 10*Param.gain (cap k) C o.s.F.q d + 2 ∧
      f.tests.path.budget + f.tests.discard.budget ≤ δ

theorem gain_mono {C W : Nat} (h : C ≤ W) (B q d : Nat) :
    Param.gain B C q d ≤ Param.gain B W q d := by
  have l := Rat.natCast_le_natCast.mpr h
  have a := Rat.mul_le_mul_of_nonneg_right l (Rat.natCast_nonneg (a:=logL d))
  have b := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right l (Rat.natCast_nonneg (a:=d)))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=2) (Param.vpos d))))
  simp only [Param.gain,Rat.div_def]
  grind

/-- A bookkeeping coefficient always exists for prescribed costs.
It is allowed to grow with d. -/
theorem bookkeeping (C B K S d q : Nat) (u v : Rat) :
    ∃ W ≥ C, u ≤ Param.trunc B q d + (W:Rat)/logL d ∧
      v ≤ (W:Rat)/logL d + (W:Rat)*(vectors B d*
        Geo.Words.Game.Marker.precision (Cells.Scale.scale K B S d)) := by
  let t := if u - Param.trunc B q d ≤ v then v else u - Param.trunc B q d
  obtain ⟨W,h,_,f⟩ := Log.huge 1 (t*logL d) (by decide) C
  have a : t ≤ (W:Rat)/logL d := by
    apply Rat.le_of_mul_le_mul_right _ (Param.lpos d)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Param.lpos d))]
    grind
  have b := Rat.mul_nonneg (Rat.natCast_nonneg (a:=W))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=vectors B d))
      (Geo.Words.Game.Marker.precision_range (Cells.Scale.scale K B S d)).1)
  refine ⟨W,h,?_⟩
  unfold t at *
  split at a <;> grind

end EH26.Joint
