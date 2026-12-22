module

public import EH26.LawsWindows
public import EH26.NoiseClock

/-! Supply the three sampling fields of Ordinary.Finish together,
independently of the tape and the pruning rules. -/

@[expose] public section
noncomputable section
namespace EH26.Noise
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Observe Param
open EH25.Opt (cap)
open Cells.Grid
variable {k d G Z K C m : Nat} {ρ : Rat} {S : Band.Source k d}

def finish {o : Laws.Ordinary S ρ G Z K C} {w : o.s.Sample}
    (q : 0 < sampleSize d ∧ sampleSize d ≤ o.s.F.q ∧ o.s.Quiet w o.D (sampleSize d))
    (tests : o.s.Checks w K ((k-1)*Z) C)
    (decorate : ∀ z : o.s.Cohort w, ∀ i : o.s.Class w,
      Laws.Source.Cohort.Decoration i (o.setup w tests z) o.tape tests)
    (valid : ∀ z i, (decorate z i).Fits o.hd o.hz m) :
    o.Finish w m where
  h := sampleSize d - 1
  large := by rw [Nat.sub_add_cancel q.1]; exact Nat.le_refl _
  few := by rw [Nat.sub_add_cancel q.1]; exact q.2.1
  quiet := by rw [Nat.sub_add_cancel q.1]; exact q.2.2
  tests := tests
  decorate := decorate
  valid := valid

end EH26.Noise
