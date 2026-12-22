module

public import EH26.ObserveSupplement

/-! The remaining dense input is a bound on the probability of a
nonzero supplement relative to the expected charge of that test. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Potential
open EH25.Opt (cap)
open Cells.Grid (loglog)

def information (S : Stage P) := P.avg (fun x => value (S.C.width x))

theorem budget (S : Stage P) :
    information S + 2*S.law.mean (fun i => energy (S.after i)) ≤ 2*energy P := by
  rw [information,← S.marginal (fun x => value (S.C.width x)),
    energy,← S.marginal (fun x => value (P.μ x)),← Law.scale,← Law.scale,← Law.add]
  apply mono
  intro j hj
  rw [energy,← Posterior.scale,← Posterior.scale,← Posterior.add]
  apply Posterior.mono
  intro x hx
  have m := (S.range hj).1.subset hx
  have q := (S.after j).pos _ hx
  have p := (S.range hj).2.1
  have a := unit_atom _ hx
  have t := (S.range hj).2.2
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt p)
  have r := product q a p t
  have u := product (Rat.mul_pos q p) (by grind) (S.C.pos _ m) (S.C.unit _ m)
  have z := nn p t
  rw [S.factor hj hx] at u
  grind

def quality (d C : Nat) := (C:Rat)/(loglog d:Rat)^2

theorem quality_nn (d C : Nat) : 0 ≤ quality d C := by
  unfold quality
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (Param.vpos d))))

def Dense.Rare {t i} (A : Dense P t i) (C : Nat) :=
  ∃ n : Nat, ((n:Rat)+2)*A.flag + ((cap k:Rat)+1)*(1/2:Rat)^n ≤
    quality d C * information (Stage.observe A)

def Rule.Good (C : Nat) : Rule P → Prop
  | .split _ _ _ _ c => c.plan.Rare C
  | _ => True

theorem free_charge (P : Posterior F) (f : Point → X) :
    information (Stage.plain P f) = 0 := by
  change P.avg (fun _ => value 1) = 0
  rw [P.const,short (by decide) Rat.le_refl (by grind)]
  grind

theorem sparse_fee (P : Posterior F) :
    fee (sparse P) ≤ 2*(Param.letter F.q:Rat) := by
  obtain ⟨bs,h,a⟩ := P.book (res_pos F)
  apply Rat.le_trans (alphabet P _ bs a (Param.letter F.q) ?_)
  · have v := Rat.natCast_le_natCast.mpr (show 1 ≤ Param.letter F.q by
      unfold Param.letter; omega)
    rw [Rat.natCast_ofNat] at v
    grind
  apply Nat.le_trans h
  unfold Param.letter resolution
  rw [Nat.mul_comm 2,Nat.pow_mul]
  apply Nat.pow_le_pow_left
  exact Nat.le_of_lt Nat.lt_log2_self

theorem Rule.fee_bound {C : Nat} (r : Rule P) (h : r.Good C) :
    fee r.test ≤ 2*r.findCost + 2*(Param.letter F.q:Rat)*r.scanCost +
      quality d C * information r.test := by
  cases r with
  | split _ _ _ _ c =>
    obtain ⟨n,a⟩ := h
    simp only [test,findCost,scanCost,Rat.mul_zero,Rat.zero_add]
    exact Rat.le_trans (c.plan.supplement n) a
  | find _ x _ _ =>
    have v := alphabet P (fun y => decide (x=y)) [false,true] (by intro y _; simp; grind)
      1 (by decide)
    simp only [test,findCost,scanCost,heavy,free_charge]
    rw [Rat.natCast_ofNat] at v
    grind
  | scan _ _ _ =>
    simp only [test,findCost,scanCost,sparse,free_charge,Rat.mul_zero,Rat.mul_one,Rat.zero_add,
      Rat.add_zero]
    exact sparse_fee P
  | pad _ =>
    simp only [test,findCost,scanCost,free_charge]
    rw [no_fee _ _ (by intros; rfl)]
    grind

end EH26.Observe
