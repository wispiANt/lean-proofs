module

public import EH26.ObserveFees

/-! The supplement is charged by its actual nonzero probability, with
a freely chosen dyadic tail length. No factor from the ordinate alphabet. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Potential
open EH25.Opt (cap)

namespace Dense
variable {i t : Nat} (A : Dense P t i)

def flag := chance A.channel.publicLaw (fun a => a.2 ≠ 0)

private theorem symbol (n : Nat) (x : Rat) (h : 0 ≤ x) (u : x ≤ 1) (b : Nat) :
    cost x ≤ ((n:Rat)+2)*(x * bit (b ≠ 0)) + 2*bit (0=b) - 2*x + (1/2:Rat)^n := by
  by_cases e : b = 0
  · rw [e,bit_yes rfl,bit_no (show ¬ (0:Nat) ≠ 0 from fun f => f rfl)]
    have := free_zero h u
    have := Rat.pow_nonneg (n:=n) (show (0:Rat) ≤ 1/2 by decide +kernel)
    generalize (1/2:Rat)^n = z at *
    grind
  rw [bit_yes e,bit_no (Ne.symm e)]
  have := tail_zero h u n
  grind

theorem zero_mass :
    total A.channel.options (fun a => A.channel.base a*bit (0=a.2)) = 1 := by
  change total (grid A.samples.atoms (List.range (cap k+1)) Prod.mk)
    (fun a => a.1.2 * bit (0=a.2)) = 1
  rw [grid_sum]
  simp only [total_mul,single List.nodup_range (List.mem_range.mpr (Nat.succ_pos (cap k))),
    Rat.mul_one,normal]

theorem volume : total A.channel.options A.channel.base = ((cap k:Rat)+1) := by
  change total (grid A.samples.atoms (List.range (cap k+1)) Prod.mk) (fun a => a.1.2) = _
  rw [grid_sum]
  simp only [total_const,List.length_range,total_mul,normal,Rat.mul_one,Rat.natCast_add,
    Rat.natCast_ofNat]

theorem supplement (n : Nat) :
    fee (Stage.observe A) ≤ ((n:Rat)+2)*A.flag + ((cap k:Rat)+1)*(1/2:Rat)^n := by
  let C := A.channel
  have m := total_le C.options (fun a => C.base a * cost (C.mass a))
    (fun a => ((n:Rat)+2)*(C.base a*C.mass a*bit (a.2 ≠ 0)) +
      2*(C.base a*bit (0=a.2)) - 2*(C.base a*C.mass a) + C.base a*(1/2:Rat)^n)
    (by
      intro a ha
      have e := Rat.mul_le_mul_of_nonneg_left (symbol n (C.mass a) (C.mass_nn a)
        (C.thin a ha) a.2) (C.nonneg _ ha)
      grind)
  have h : total C.options (fun a => C.base a*C.mass a*bit (a.2 ≠ 0)) = A.flag :=
    (mean_law _).symm
  have z : total C.options (fun a => C.base a*bit (0=a.2)) = 1 := A.zero_mass
  have v : total C.options C.base = ((cap k:Rat)+1) := A.volume
  rw [total_add,total_sub,total_add,total_mul,h,total_mul,z,total_mul,C.sum,total_right,v] at m
  rw [charge_as_cost]
  change total C.options (fun a => C.base a * cost (C.mass a)) ≤ _
  grind

end Dense
end EH26.Observe
