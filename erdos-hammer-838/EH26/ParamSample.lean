module

public import EH26.CellsLoss
public import EH26.RegisterReady

/-! A bit per selected family member and a polynomial alphabet suffice.
The family may contain repetitions. -/

@[expose] public section
namespace EH26.Param
open Registers EH25.Geo Cells.Grid

variable {X I : Type} [DecidableEq I]

structure Sampling (a : Account X I) (r q d : Nat) where
  register : X → Nat
  names : List Nat
  nd : names.Nodup
  covers : ∀ x ∈ a.xs, register x ∈ names
  many : 0 < names.length
  family : List (List (Event X))
  ordered : ∀ es ∈ family, es.Pairwise (Follows a.xs)
  read : ∀ es ∈ family, ∀ e ∈ es, ∀ x ∈ a.xs, ∀ y ∈ a.xs, register x = register y →
    e.register x = e.register y
  balanced : (family.flatten.map (fun e => e.loss a.xs)).Perm
    (List.replicate r (a.all.map (fun e => e.loss a.xs))).flatten
  noise : prod family.flatten (fun e => e.noise a.xs) ≤ ((2:Rat)^a.xs.length)^family.length
  short : names.length ≤ d
  manyBands : family.length * (logL d)^2 ≤ r*q

namespace Sampling
variable {a : Account X I} {r q d : Nat} (s : Sampling a r q d)

def bits := logL d * a.xs.length * s.family.length

def selection : a.Selection r s.bits where
  register := s.register
  names := s.names
  nd := s.nd
  covers := s.covers
  many := s.many
  family := s.family
  ordered := s.ordered
  read := s.read
  balanced := s.balanced
  budget := by
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right s.noise
      (Rat.pow_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)))
    rw [← pow_mul,← pow_mul]
    have t : 2*s.names.length ≤ 2^(logL d) := by
      unfold logL
      rw [Nat.pow_succ]
      have := Nat.lt_log2_self (n:=d)
      have := s.short
      omega
    have e := Rat.natCast_le_natCast.mpr t
    rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at e
    rw [bits,pow_exp,pow_exp]
    exact pow_mono (Rat.pow_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
      (pow_mono (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) e _) _

theorem rate (bound : q ≤ d) :
    (s.bits:Rat) ≤ (r:Rat)*a.xs.length*((d:Rat)/logL d) := by
  have p := Rat.natCast_pos.mpr (show 0 < logL d by unfold logL; omega)
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.mul_assoc ((r:Rat)*a.xs.length),Rat.div_mul_cancel (Rat.ne_of_gt p)]
  have b := Nat.mul_le_mul_right a.xs.length
    (Nat.le_trans s.manyBands (Nat.mul_le_mul_left r bound))
  rw [← Rat.natCast_mul,← Rat.natCast_mul,← Rat.natCast_mul,Rat.natCast_le_natCast]
  unfold bits
  rw [Nat.pow_two] at b
  grind

end Sampling
end EH26.Param
