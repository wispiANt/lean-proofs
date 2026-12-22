module

public import EH26.LawsWitness

/-! A Witness for the parameter argument, with no joint law,
register, entropy ledger or likelihood identity as input. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Ordinary.Finish
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Cells.Grid
open EH25.Opt (cap)
variable {k d K C G Z m : Nat} {ρ : Rat} {S : Band.Source k d}
    {o : Ordinary S ρ G Z K C} {w : o.s.Sample} (f : o.Finish w m)
    (hm : 0 < m) {C' : Nat}

include f in
theorem witness (le : C ≤ C') (absorb : 10*Param.gain (cap k) C S.F.q d + 2 ≤
    Param.gain (cap k) C' S.F.q d) :
    Nonempty (Param.Witness S hm ρ G Z (2*cap k) C' K) := by
  obtain ⟨z⟩ := o.s.cohort w o.tape o.pos f.tests
  let h := o.setup w f.tests z
  let v := f.localData hm z
  let p := o.s.pruning w o.tape f.tests o.pos
  have q : o.s.F.q = S.F.q := congrArg Band.Frame.q o.source
  let joint : Joint (o.s.ledger w) (fun i => (v i).r.T)
      (fun i => empirical (v i).r.L.trees (v i).r.L.nt) p S.F.q :=
    { many := S.F.many
      grid_eq := by rw [← q]; rfl
      tree := z.tree
      all := z.all
      read := z.read }
  have ex : ∃ u : Exits (o.s.ledger w) S.F.q (cap k) d (o.length w),
      total w.xs (fun x => (u.g x:Rat)) ≤ (w.xs.length:Rat)*Param.gain (cap k) C' S.F.q d := by
    rw [← q] at absorb ⊢
    exact ⟨o.a.exits w (o.length w) o.calibrated (o.measured w),
      o.a.costs w o.calibrated (o.length w) (o.measured w) (Rat.le_trans o.gain absorb)⟩
  obtain ⟨u,price⟩ := ex
  have samp := o.s.sampling w o.calibrated (o.s.width o.tape o.spelling o.hd) f.large f.quiet
  refine ⟨{
    X := Path o.X
    I := o.s.Class w
    eq := inferInstance
    a := o.s.ledger w
    p := p
    w := v
    slots := o.hours
    joint := joint
    generated := z.generated
    removed := fun _ _ => Rat.le_refl
    leaf := fun _ _ => id
    counted := z.counted
    pre := o.s.pre w
    mid := o.s.mid w
    clock := fun _ ha => o.s.clock w ha
    inlet := fun i => h.inlet i
    outlet := fun i => h.outlet i
    byBand := ?_
    r := size (o.s.F.q-1) f.h
    used := size_pos (by have := f.few; omega)
    sampled := ?_
    exits := u
    costs := price
    cuts := f.cheap le
  }⟩
  · rw [← q]
    exact o.s.byBand w
  · rw [← q]
    exact samp

end EH26.Laws.Ordinary.Finish
