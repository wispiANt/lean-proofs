module

public import EH26.MarkerSample

/-! The probability of any heavy piece surviving the sample. The
factor (n+1)^d pays for selecting at most d specifying positions.
The remaining n−d draws give exponential decay. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Core EH25.Geo

def decay (ε : Rat) (n d : Nat) := ((n:Rat)+1)^d * (1-ε)^(n-d)

private theorem combine {ε : Rat} (pos : 0 ≤ ε) (small : ε ≤ 1) (n d : Nat) :
    (1-ε)*decay ε n (d+1) + decay ε n d ≤ decay ε (n+1) (d+1) := by
  let m : Rat := n+1
  let q := 1-ε
  have lo : 0 ≤ q := by unfold q; grind
  have hi : q ≤ 1 := by unfold q; grind
  have pow : q*q^(n-(d+1)) ≤ q^(n-d) := by
    by_cases a : d < n
    · rw [show n-d = n-(d+1)+1 by omega,Rat.pow_succ,Rat.mul_comm]
      exact Rat.le_refl
    · rwa [show n-(d+1) = 0 by omega,show n-d = 0 by omega,Rat.pow_zero,Rat.mul_one]
  have nn : 0 ≤ m := by exact Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have inc := EH25.Geo.pow_mono nn (show m ≤ m+1 by grind) d
  have u := Rat.mul_le_mul_of_nonneg_right inc (show 0 ≤ m+1 by grind)
  have sum : m^(d+1)+m^d ≤ (m+1)^(d+1) := by
    rw [Rat.pow_succ,Rat.pow_succ]
    grind
  have l := Rat.mul_le_mul_of_nonneg_left pow (Rat.pow_nonneg (n:=d+1) nn)
  have r := Rat.mul_le_mul_of_nonneg_right sum (Rat.pow_nonneg (n:=n-d) lo)
  unfold decay
  rw [Nat.add_sub_add_right,Rat.natCast_add,Rat.natCast_ofNat]
  change q*(m^(d+1)*q^(n-(d+1)))+m^d*q^(n-d) ≤ (m+1)^(d+1)*q^(n-d)
  grind

namespace Dist

variable {A D : Type} (L : Dist A) (hit : A → D → Prop) (ε : Rat)

private theorem unused_draw (n d : Nat) (r : List A → D) :
    L.mean (fun x => L.draw n (fun xs => L.count hit ε (short d xs) r (x::xs))) ≤
      (1-ε)*L.draw n (L.cost hit ε d r) := by
  rw [L.commute,← L.draw_scale]
  exact L.draw_mono _ fun xs _ _ => L.previous hit ε d r xs

theorem estimate (pos : 0 ≤ ε) (small : ε ≤ 1) (n d : Nat) (r : List A → D) :
    L.draw n (L.cost hit ε d r) ≤ decay ε n d := by
  induction n generalizing d r with
  | zero =>
    rw [draw,cost,short,count,total,total,Rat.add_zero,decay,Nat.zero_sub,Rat.pow_zero,
      Rat.mul_one,Rat.natCast_ofNat,Rat.zero_add,EH25.Geo.one_pow]
    exact flag_le _
  | succ n ih =>
    have main (d : Nat) :
        L.mean (fun x => L.draw n (fun xs => L.count hit ε (short d xs) r (x::xs))) ≤
          (1-ε)*decay ε n d :=
      Rat.le_trans (L.unused_draw hit ε n d r) (Rat.mul_le_mul_of_nonneg_left (ih d r) (by grind))
    rw [draw]
    cases d with
    | zero =>
      simp only [L.zero_cost]
      apply Rat.le_trans (main 0)
      unfold decay
      rw [Nat.sub_zero,Nat.sub_zero,Rat.pow_succ,Rat.pow_zero,Rat.pow_zero]
      grind
    | succ d =>
      let a := fun x => L.draw n (fun xs => L.count hit ε (short (d+1) xs) r (x::xs))
      let b := fun x => L.draw n (L.cost hit ε d (fun z => r (x::z)))
      have left : L.mean a ≤ (1-ε)*decay ε n (d+1) := main _
      have right : L.mean b ≤ decay ε n d := by
        rw [← L.constant (decay ε n d)]
        exact L.mono fun x _ => ih d _
      apply Rat.le_trans (b:=L.mean (fun x => a x + b x))
      · apply L.mono
        intro x _
        unfold a b
        rw [← L.draw_add]
        exact L.draw_mono _ fun xs _ _ => L.next_cost hit ε d r x xs
      · rw [L.add]
        apply Rat.le_trans _ (combine pos small n d)
        grind

end Dist
end EH26.Geo.Words.Game.Marker
