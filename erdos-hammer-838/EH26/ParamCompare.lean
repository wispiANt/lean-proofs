module

public import EH26.ParamBits

/-! The remaining local comparison charges the variation on *one*
selection to movements of earlier bits for different selected bands.
No estimate on the summed movements or summed information is assumed. -/

@[expose] public section
namespace EH26.Param
open Erdos838.Core EH25.Geo Registers Cells.Grid

variable {X : Type} {k d B C : Nat} (s : Laws.Source X k d) (w : s.Sample)

structure Comparison (B C : Nat) where
  l : Bits w.xs
  few : l.count ≤ C*largest B d*cutoff d
  short : l.T ≤ C*cutoff d
  estimate : ∀ a ∈ Laws.selections s.F.q (sampleSize d),
    distance w.xs (s.listing w a) d ≤ (C:Rat)*l.selected s.F.q a

theorem charge_nn : 0 ≤ charge s w := by
  apply total_nonneg
  intro e _
  apply total_nonneg
  intro x _
  apply total_nonneg
  intro j _
  change 0 ≤ max 0 _
  exact (show ∀ x : Rat, 0 ≤ max 0 x from fun x => by
    change 0 ≤ if (0:Rat) ≤ x then x else 0
    split <;> grind) _

theorem charge_sum :
    charge s w = total (Laws.selections s.F.q (sampleSize d))
      (fun a => distance w.xs (s.listing w a) d) := by
  unfold charge distance
  rw [total_flatten,Laws.Source.family,← total_map,List.map_map]
  exact total_map _ _

theorem combined {s : Laws.Source X k d} {w : s.Sample} (g : Comparison s w B C)
    (enough : sampleSize d ≤ s.F.q) :
    (s.F.q:Rat)^2 * charge s w ≤
      (C:Rat)*Laws.size s.F.q (sampleSize d)*(sampleSize d:Rat)^2*
        total g.l.rows g.l.movement := by
  have u := total_le _ _ _ g.estimate
  rw [← charge_sum,total_mul] at u
  have v := Rat.mul_le_mul_of_nonneg_left u
    (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=s.F.q)))
  have a := Rat.mul_le_mul_of_nonneg_left (g.l.joint enough) (Rat.natCast_nonneg (a:=C))
  grind

theorem Comparison.bound {s : Laws.Source X k d} {w : s.Sample} (g : Comparison s w B C)
    (enough : sampleSize d ≤ s.F.q) :
    Cauchy s w B (C^5) := by
  have a := pow_mono (Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)
    (charge_nn s w)) (combined g enough) 2
  have b := Rat.mul_le_mul_of_nonneg_left g.l.energy
    (Rat.pow_nonneg (n:=2) (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=C))
      (Rat.natCast_nonneg (a:=Laws.size s.F.q (sampleSize d))))
        (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=sampleSize d)))))
  have r := Rat.natCast_le_natCast.mpr
    (Nat.mul_le_mul (Nat.pow_le_pow_left g.few 2) g.short)
  simp only [Rat.natCast_mul,Rat.natCast_pow] at r
  have t := Rat.mul_le_mul_of_nonneg_left r
    (Rat.pow_nonneg (n:=2) (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.natCast_nonneg (a:=C)) (Rat.pow_nonneg (n:=2)
        (Rat.natCast_nonneg (a:=sampleSize d))))
      (show 0 ≤ mass s w from Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)))
  rw [pow_mul,pow_mul] at a
  unfold Cauchy
  have v := Rat.le_trans a b
  unfold mass at t ⊢
  unfold cost
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at t v ⊢
  grind

end EH26.Param
