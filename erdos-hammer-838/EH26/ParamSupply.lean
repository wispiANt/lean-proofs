module

public import EH26.ParamPrune
public import EH26.ParamSlack

/-! Bring the quantitative boundary down to ordinary, sampling and
pruning ledgers. The outer choices of ρ and m are proved here. -/

@[expose] public section
namespace EH26.Param
open Registers Erdos838.Core EH25.Opt Cells.Grid
open Extract (Register tol)

structure Raw (k n m d S A C K : Nat) (ε ρ : Rat) where
  X : Type
  I : Type
  eq : DecidableEq I
  a : @Account X I eq
  p : Registers.Pruning (X × Nat)
  q : Nat
  R : I → Register k n m d ε
  data : @Plan X I eq k n m d ε a p q R
  r : Nat
  used : 0 < r
  sampled : @Sampling X I eq a r q d
  exits : @Exits X I eq a q (cap k) d (fun i => (R i).length)
  clock : a.slots.length = S
  few : ∀ i ∈ a.ids, ∀ s ∈ a.slots,
    (data.slot i s).as.length + (data.slot i s).bs.length ≤ A
  costs : total a.xs (fun x => (exits.g x:Rat)) ≤ (a.xs.length:Rat)*gain (cap k) C q d
  cuts : Cheap p (cap k) S C K q d ρ

variable {k n m d S A C K b : Nat} {ε ρ : Rat}

theorem Raw.band_count (w : Raw k n m d S A C K ε ρ) (hk : 8 ≤ k) (hd : 0 < d) :
    w.q ≤ d := by
  letI := w.eq
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil w.a.xs (List.ne_nil_of_length_pos w.a.pos)
  let i := w.a.cls x
  have u := (w.R i).bands.small
  rw [w.data.bands i] at u
  exact Rat.natCast_le_natCast.mp (Extract.base_loss hk (Rat.natCast_pos.mpr hd)
    Rat.natCast_nonneg u).1

end EH26.Param
