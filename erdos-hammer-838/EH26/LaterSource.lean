module

public import EH26.LaterScript

/-! Changing a register preserves old cells. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

open Laws.Source
variable {k d : Nat} (s : Laws.Source X k d) (w : s.Sample)

abbrev bare := s.script w (s.mixed w) false

theorem lock {js : List Nat} {u : Grid X → Nat}
    (spell : ∀ j ∈ js, ∀ x y, u y = u x → s.reg j y.1.1 = s.reg j x.1.1) :
    Interlock (s.fresh w) (bare s w) u js := by
  refine ⟨rfl,fun _ => rfl,?_,?_,?_⟩
  · intro x hx y hy e
    let v := s.mixed w
    change code v.ys (fun y => (v.band y,s.entry true (v.path y).1)) y =
      code v.ys (fun y => (v.band y,s.entry true (v.path y).1)) x at e
    change code v.ys (fun y => (v.band y,s.entry false (v.path y).1)) y =
      code v.ys (fun y => (v.band y,s.entry false (v.path y).1)) x
    rw [code_eq v.ys _ hy hx] at e ⊢
    exact Prod.ext (Prod.mk.inj e).1 rfl
  · intro i x hx y hy e
    let v := s.mixed w
    obtain ⟨j,t⟩ := (s.names w v true i hy hx).mp e
    apply (s.names w v false i hy hx).mpr
    rw [s.record_eq w _ _ _ (v.valid _ hy).1 (v.valid _ hx).1] at t
    exact ⟨j,(s.record_eq w _ _ _ (v.valid _ hy).1 (v.valid _ hx).1).mpr
      ⟨t.1,t.2.1,rfl,t.2.2.2⟩⟩
  intro i hi x hx y hy e r
  let v := s.mixed w
  obtain ⟨j,t⟩ := (s.names w v false i hy hx).mp e
  apply (s.names w v true i hy hx).mpr
  rw [s.record_eq w _ _ _ (v.valid _ hy).1 (v.valid _ hx).1] at t
  exact ⟨j,(s.record_eq w _ _ _ (v.valid _ hy).1 (v.valid _ hx).1).mpr
    ⟨t.1,t.2.1,spell i hi x y r,t.2.2.2⟩⟩

theorem key_hist {i : Nat} {x y : Grid X}
    (hx : x ∈ (s.mixed w).ys) (hy : y ∈ (s.mixed w).ys)
    (e : (bare s w).key i y = (bare s w).key i x) : s.hist i x.1.1 = s.hist i y.1.1 := by
  let v := s.mixed w
  obtain ⟨_,t⟩ := (s.names w v false i hy hx).mp e
  exact ((s.record_eq w false i _ (v.valid _ hy).1 (v.valid _ hx).1).mp t).2.1.symm

end EH26.Later
