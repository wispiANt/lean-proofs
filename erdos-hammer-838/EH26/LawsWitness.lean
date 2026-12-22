module

public import EH26.LawsExits
public import EH26.LawsLocal

/-! Combining the law, sampling, pruning and census calculations. -/

@[expose] public section
noncomputable section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Cells.Grid
open EH25.Opt (cap)
variable {X : Type} {k d K C G Z m : Nat} {ρ : Rat}

structure Ordinary (S : Band.Source k d) (ρ : Rat) (G Z K C : Nat) where
  X : Type
  s : Source X k d
  source : s.F = S.F
  hd : 0 < d
  hz : 0 < Z
  small : s.F.q ≤ d
  hours : s.slots = List.range ((k-1)*Z)
  many : 0 < (k-1)*Z
  pos : 0 < ρ
  groups : 0 < G
  fit : G ≤ s.F.q
  D : Nat → X → Rat
  calibrated : s.Calibrated D
  a : s.Schedule D
  target : ∀ t ≤ (k-1)*Z,
    a.target t = d*((s.F.windows hd Z hz).mass - (s.F.windows hd Z hz).used t)
  gain : s.L.mean (fun x => (a.g x:Rat)) ≤ 10*Param.gain (cap k) C s.F.q d + 2
  tape : Source.Tape X k d K ((k-1)*Z)
  spelling : s.Spelling tape

namespace Ordinary
variable {S : Band.Source k d} (o : Ordinary S ρ G Z K C) (w : o.s.Sample)

def length (_ : o.s.Class w) := Extract.increment (o.s.F.windows o.hd Z o.hz).used

theorem measured (i : o.s.Class w) (t : Nat) (ht : t ∈ o.s.slots) :
    o.a.target t - o.a.target (t+1) = d*o.length w i t := by
  rw [o.hours,List.mem_range] at ht
  rw [o.target t (by omega),o.target _ ht,length,Extract.increment]
  grind

def setup (b : o.s.Checks w K ((k-1)*Z) C) (z : o.s.Cohort w) :
    z.Setup G ((k-1)*Z) ρ :=
  Source.Cohort.setup o.tape b o.pos o.hours o.many o.groups o.fit

structure Finish (m : Nat) where
  h : Nat
  large : (logL d)^2 ≤ h+1
  few : h+1 ≤ o.s.F.q
  quiet : o.s.Quiet w o.D (h+1)
  tests : o.s.Checks w K ((k-1)*Z) C
  decorate : ∀ z : o.s.Cohort w, ∀ i : o.s.Class w,
    Source.Cohort.Decoration i (o.setup w tests z) o.tape tests
  valid : ∀ z i, (decorate z i).Fits o.hd o.hz m

namespace Finish
variable {o w} (f : o.Finish w m) (hm : 0 < m) {C' : Nat}

def localData (z : o.s.Cohort w) (i : o.s.Class w) :=
  (f.decorate z i).build o.hd o.small o.hz hm S o.source (f.valid z i)

theorem cheap (le : C ≤ C') :
    Param.Cheap (o.s.pruning w o.tape f.tests o.pos) (cap k) ((k-1)*Z) C' K S.F.q d ρ := by
  rw [← o.source]
  have b := o.s.cheap w o.tape o.pos f.tests
  refine ⟨b.leaves,b.threshold,b.old,b.stopped,?_,?_⟩
  have h := Rat.natCast_le_natCast.mpr le
  · apply Rat.le_trans b.paths
    have u := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr (Param.lpos d)))
    simp only [Rat.div_def]
    grind
  · apply Rat.le_trans b.discards
    have v := Rat.natCast_le_natCast.mpr le
    have u := Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt (Rat.inv_pos.mpr (Param.lpos d)))
    have r := Rat.mul_le_mul_of_nonneg_right v (Rat.mul_nonneg
      (Rat.natCast_nonneg (a:=vectors (cap k) d))
      (Geo.Words.Game.Marker.precision_range (Cells.Scale.scale K (cap k) ((k-1)*Z) d)).1)
    simp only [Rat.div_def]
    grind

end Finish
end Ordinary
end EH26.Laws
