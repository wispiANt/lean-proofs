module

public import EH26.MarkerObservation

/-! Polynomial scales for the rational cutting. In particular the
exception estimate is O(L^-22) on the light list, and the contact
estimate is O(L^-10) per frozen line before conditioning. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Geometry Erdos838.Core EH25.Geo EH25.Geo.Cutting

def maxAtom (L : Nat) : Rat := ((L^48:Nat):Rat)⁻¹

def loss (L : Nat) : Rat :=
  (((L^12*(L+L+1)+1)*(L^12*(L+L+1)+1):Nat):Rat)*maxAtom L

def error (L : Nat) : Rat :=
  2*maxAtom L+4*maxAtom L*((L^38+(L+L+1):Nat):Rat)

private theorem growth_ineq (H L : Nat) (p : 0 < L) (le : 2*H ≤ L^2) :
    (H:Rat)*((L^12:Nat):Rat)⁻¹ ≤ 1 ∧
    2*((L^10:Nat):Rat)*((H:Rat)*((L^12:Nat):Rat)⁻¹) ≤ 1 := by
  have v := Rat.natCast_pos.mpr (Nat.pow_pos (n:=12) p)
  have b : 2*(L^10)*H ≤ L^12 := by
    rw [Nat.mul_right_comm 2,Nat.mul_comm (2*H)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (Nat.pow_add L 10 2).symm)
  have u := Rat.natCast_le_natCast.mpr b
  rw [Rat.natCast_mul (2*L^10),Rat.natCast_mul 2,Rat.natCast_ofNat] at u
  have w : H ≤ L^12 := by
    have a := Nat.mul_le_mul_right H (show 1 ≤ 2*L^10 by
      have := Nat.pow_pos (n:=10) p
      omega)
    omega
  have a := Rat.natCast_le_natCast.mpr w
  have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt v)
  have ha := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (Rat.inv_pos.mpr v))
  have hu := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (Rat.inv_pos.mpr v))
  rw [e] at ha hu
  rw [← Rat.mul_assoc]
  exact ⟨ha,hu⟩

theorem polynomial (xs : List Point) (μ : Point → Rat) (u v L : Nat)
    (nd : xs.Nodup) (few : FewOnLines xs)
    (cups : Budget xs .cup u) (caps : Budget xs .cap v)
    (p : 0 < L) (width : 2*(u+v) ≤ L^2) (labels : xs.length+1 ≤ 2^L)
    (light : ∀ x ∈ xs, 0 ≤ μ x ∧ μ x ≤ maxAtom L) (mass : total xs μ ≤ 1) :
    Nonempty (Observation xs μ (L^48*((u+v)*(u+v))+1) (loss L) (error L)) := by
  have v12 := Rat.natCast_pos.mpr (Nat.pow_pos (n:=12) p)
  have v48 := Rat.natCast_pos.mpr (Nat.pow_pos (n:=48) p)
  have ep := Rat.inv_pos.mpr v12
  have small : ((L^12:Nat):Rat)⁻¹ ≤ 1 := by
    have w := Rat.natCast_le_natCast.mpr (show 1 ≤ L^12 from Nat.pow_pos p)
    rw [Rat.natCast_ofNat] at w
    have eq := Rat.mul_inv_cancel _ (Rat.ne_of_gt v12)
    have a := Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt ep)
    grind
  have exact12 := Rat.mul_inv_cancel _ (Rat.ne_of_gt v12)
  have exact48 := Rat.mul_inv_cancel _ (Rat.ne_of_gt v48)
  have mul : L^10 * L^38 = L^48 := (Nat.pow_add L 10 38).symm
  obtain ⟨h,g⟩ := growth_ineq _ L p width
  have cap : total xs μ ≤ ((L^10 * L^38:Nat):Rat)*maxAtom L := by
    rw [mul,maxAtom,exact48]; exact mass
  have o := observation xs μ u v L (L^12) (L^12*(L+L+1)) (L^10) (L^38)
    _ _ nd few cups caps labels light (Rat.le_of_lt ep) small (Rat.inv_pos.mpr v48)
    (by rw [exact12]; exact Rat.le_refl) (Nat.le_refl _) h g cap
  rw [mul] at o
  exact o

private theorem factor (L n k h a : Nat) (p : 0 < L) (e : k+h = 48)
    (le : n ≤ a*L^k) : (n:Rat)*maxAtom L * ((L^h:Nat):Rat) ≤ a := by
  have w := Nat.mul_le_mul_right (L^h) le
  rw [Nat.mul_assoc,← Nat.pow_add,e] at w
  have t := Rat.natCast_le_natCast.mpr w
  rw [Rat.natCast_mul,Rat.natCast_mul] at t
  have b := Rat.natCast_pos.mpr (Nat.pow_pos (n:=48) p)
  have u := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt (Rat.inv_pos.mpr b))
  rw [Rat.mul_assoc (a:=(a:Rat)),Rat.mul_inv_cancel _ (Rat.ne_of_gt b),Rat.mul_one] at u
  unfold maxAtom
  rw [Rat.mul_assoc,Rat.mul_comm _ ((L^h:Nat):Rat),← Rat.mul_assoc]
  exact u

theorem loss_bound (L : Nat) (p : 0 < L) : loss L * ((L^22:Nat):Rat) ≤ 16 := by
  have a : L^12*(L+L+1)+1 ≤ 4*L^13 := by
    have u := Nat.mul_le_mul_left (L^12) (show L+L+1 ≤ 3*L by omega)
    rw [← Nat.mul_assoc,Nat.mul_right_comm,← Nat.pow_succ L 12] at u
    change L^12*(L+L+1) ≤ L^13*3 at u
    have := Nat.pow_pos (n:=13) p
    omega
  have b := Nat.mul_le_mul a a
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at b
  have t := factor L _ 26 22 16 p rfl b
  rw [Rat.natCast_ofNat] at t
  exact t

theorem error_bound (L : Nat) (p : 0 < L) : error L * ((L^10:Nat):Rat) ≤ 18 := by
  have a : L ≤ L^38 := by
    have u := Nat.mul_le_mul_left L (show 1 ≤ L^37 from Nat.pow_pos p)
    rwa [Nat.mul_one,Nat.mul_comm,← Nat.pow_succ] at u
  have b := factor L (2+4*(L^38+(L+L+1))) 38 10 18 p rfl (by omega)
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat,Rat.natCast_ofNat] at b
  unfold error
  grind

end EH26.Geo.Words.Game.Marker
