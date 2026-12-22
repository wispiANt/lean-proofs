module

public import EH26.DenseResidual

/-! One large terminal posterior covers all heavy marker exceptions.
The charge includes one maximal band term and all non-dense fees. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws
open Geo.Words.Game.Marker EH25.Geo
open Cells.Grid (logL)
variable {X : Type} {k d q B N : Nat}

theorem atom_bound (hd : 0 < d) :
    (1/2:Rat)^(48*logL d) ≤ maxAtom d := by
  have h : d ≤ 2^logL d := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold logL; omega))
  have u := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left h 48)
  rw [← Nat.pow_mul,Nat.mul_comm (logL d),Rat.natCast_pow (2:Nat),Rat.natCast_ofNat] at u
  have r := Rat.mul_le_mul_of_nonneg_left u
    (Rat.pow_nonneg (n:=48*logL d) (show (0:Rat) ≤ 1/2 by decide +kernel))
  rw [← pow_mul,show (1/2:Rat)*2 = 1 by decide +kernel,one_pow] at r
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (n:=48) hd))
  rw [maxAtom,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos hd)))]
  exact r

variable {I : Type} [DecidableEq I] {a : Account X I} {length : I → Nat → Rat}
    (z : Exits a q B d length)

def heavy (N : Nat) (x : X) := decide (maxAtom d < z.post x N)

theorem charged (hd : 0 < d) {s : Nat} (hs : s ∈ a.slots) {x : X} (hx : x ∈ a.xs)
    (h : z.post x (s+1) > maxAtom d) :
    z.target (a.cls x) (s+1) ≤ 48*(logL d:Rat) + 2*z.c x + z.g x + 12 := by
  obtain ⟨p,u,_,b,le,ov⟩ := z.exit x hx s hs (s+1) (.inr rfl)
  have g := (Box.half.pow (48*logL d)).compare
    (Box.exit p u b (z.peak x hx) (z.cost x hx) le ov)
    (Rat.le_trans (atom_bound hd) (Rat.le_of_lt h))
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at g
  grind

theorem heavy_bound (hd : 0 < d) {s : Nat} (hs : s ∈ a.slots)
    {H V : Rat} (lower : ∀ x ∈ a.xs, H ≤ z.target (a.cls x) (s+1))
    (bound : (q:Rat)*B ≤ (2:Rat)^N)
    (fee : total a.xs (fun x => (z.g x:Rat)) ≤ (a.xs.length:Rat)*V) :
    H*(empirical a.xs a.pos).mean (fun x => flag (heavy z (s+1) x)) ≤
      48*(logL d:Rat) + 2*N + V + 16 := by
  have u := total_le a.xs (fun x => H * flag (heavy z (s+1) x))
    (fun x => 48*(logL d:Rat) + 2*z.c x + z.g x + 12) (by
      intro x hx
      rw [flag,heavy]
      split
      · rename_i e
        rw [Rat.mul_one]
        exact Rat.le_trans (lower _ hx) (charged z hd hs hx (of_decide_eq_true e))
      · have := Rat.natCast_nonneg (a:=logL d)
        have := Rat.natCast_nonneg (a:=z.g x)
        have := Rat.natCast_nonneg (a:=z.c x)
        grind)
  have c := Process.maximum a.xs a.pos z.tests q B N bound z.few z.j z.mem
    (fun x => (z.c x:Rat)) (fun _ => 2) z.peak
  rw [total_const] at c
  simp only [total_mul,total_add,total_const] at u
  rw [empirical_mean]
  have t := Rat.natCast_pos.mpr a.pos
  apply Rat.le_of_mul_le_mul_left _ t
  rw [← Rat.mul_assoc, Rat.mul_comm (a.xs.length:Rat),Rat.mul_assoc,
    ← Rat.mul_assoc (a.xs.length:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt t),Rat.one_mul]
  grind

end EH26.Dense
