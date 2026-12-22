module

public import EH26.AssembleBounds

/-! The sharp open upper cut is exactly the union of the individual
strict product bounds, conditional only on geometric extraction.
Completeness can be required for this union instead of every game. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt EH26.Geo.Words.Game EH26.Tail Erdos838.Core

theorem Bound.tight {P : Family → Prop} {z : Rat} (h : Bound P z) :
    ∃ y < z, Bound P y := by
  obtain ⟨pos,k,b,a,m,w,p,hp,s,sp,low,i,j,hi,e,t⟩ := h
  let D : Rat := s^2*i*(a.menu.exactN p).d
  have eq (u : Rat) : u*D = u*s^2*i*(a.menu.exactN p).d := by unfold D; grind
  have less : (j:Rat) < z*D := by rwa [eq]
  have jp := Rat.natCast_nonneg (a:=j)
  have dp : 0 < D := Rat.lt_of_mul_lt_mul_left (c:=z) (by grind) (Rat.le_of_lt pos)
  have lt := (Rat.div_lt_iff dp).mpr less
  let y := ((j:Rat)/D+z)/2
  have mid := half ((j:Rat)/D+z)
  have small : y < z := by unfold y; grind
  have big : (j:Rat)/D < y := by unfold y; grind
  have nonneg : 0 ≤ (j:Rat)/D := Rat.mul_nonneg jp (Rat.le_of_lt (Rat.inv_pos.mpr dp))
  have bnd := (Rat.div_lt_iff dp).mp big
  rw [eq] at bnd
  exact ⟨y,small,by grind,k,b,a,m,w,p,hp,s,sp,low,i,j,hi,bnd,t⟩

variable (yes : Test)

def Sound := ∀ a, Found yes a → Marked a

end EH26.Cofinal
