module

public import EH26.SlackMesh

/-! A successful observation has extra room in its energy debit.
This absorbs the chance of skipping it on the failure branch. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Cells.Grid (loglog)
open EH25.Opt (cap)

variable {z : Point} {a b : Rat} {C : Nat}

theorem Lift.rich (H : Lift P Q z) (light : Light P) (high : Rich P i) :
    7*Param.density d ≤ 8*Q.density i := by
  have := (small_limit k d).1
  have := light z H.member
  have := H.density i
  have := high.2
  grind

def spendAt (D : Dense Q t i) := Q.avg (fun x => 1-D.channel.width x)

theorem debit (D : Dense Q t i) (many : 32 ≤ (t:Rat)*Param.density d)
    (rich : 7*Param.density d ≤ 8*Q.density i) :
    Param.density d ≤ 3*spendAt D := by
  let f := fun x => 1 - D.u (Q.square t i x)
  have h : Q.double (Q.comparable t i) ≤ Q.double (fun x y => f x + f y) :=
    Q.double_mono fun _ hx _ hy => D.comparable hx hy
  rw [Q.double_add] at h
  simp only [Posterior.double,Q.const] at h
  have a := Q.dense D.grid i
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr D.grid)
  have u := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=t))
  have w := Rat.mul_le_mul_of_nonneg_left rich (Rat.natCast_nonneg (a:=t))
  change (t:Rat)*Param.density d ≤ (t:Rat)*(3*Q.avg f)
  unfold Posterior.double at a
  grind

theorem cost_le (D : Dense Q t i) :
    spendAt D ≤ information (Stage.observe D) := by
  apply Q.mono
  intro x hx
  have b := Potential.lower (D.channel.pos _ hx) 0
  rw [Potential.line,Rat.pow_zero,Rat.one_mul,Rat.natCast_ofNat] at b
  change 1-D.channel.width x ≤ Potential.value (D.channel.width x)
  grind

theorem rare (D : Dense Q t i) (pay : Param.density d ≤ 3*spendAt D)
    (r : D.flag*(loglog d:Rat)^3 ≤ (C:Rat)*information (Stage.observe D)) :
    D.Rare (Param.flagBudget k C) := by
  refine ⟨8*loglog d,?_⟩
  let I := information (Stage.observe D)
  have l : Param.density d/4 ≤ I := by
    apply Rat.le_of_mul_le_mul_right _ (show (0:Rat) < 4 by decide)
    rw [Rat.div_mul_cancel (by decide)]
    have := cost_le D
    have := Param.density_pos d
    unfold I; grind
  have a := Rat.le_trans (Param.mesh_tail d) l
  have b := Rat.mul_le_mul_of_nonneg_left a
    (Rat.add_nonneg (Rat.natCast_nonneg (a:=cap k)) (by decide : (0:Rat) ≤ 1))
  have p := Rat.pow_pos (n:=2) (Param.vpos d)
  have u : 0 ≤ D.flag := by
    rw [Dense.flag,chance,← D.channel.publicLaw.constant 0]
    exact Registers.mono _ (fun _ _ => bit_nn _)
  have g := Rat.natCast_le_natCast.mpr (show 2 ≤ loglog d by unfold loglog; omega)
  rw [Rat.natCast_ofNat] at g
  have y := Rat.mul_le_mul_of_nonneg_right g (Rat.mul_nonneg u (Rat.le_of_lt p))
  apply Rat.le_of_mul_le_mul_right _ p
  rw [quality,Rat.mul_comm (_/_) I, Rat.mul_assoc I,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  rw [Rat.pow_succ _ 2] at r
  simp only [Param.flagBudget,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  unfold I
  grind

theorem rounded {A : Layout Q t i} {B : Windows Q.xs (Q.Separated t i)}
    (room : Room P Q z a b) (light : Light P) (high : Rich P i)
    (z₀ : Interior Q t i) (many : 32 ≤ (t:Rat)*Param.density d) (r : A.StrictBudget B C) :
    ∃ S : Posterior F, Prep P S z a b ∧ ∃ D : Dense S t i,
      D.Rare (Param.flagBudget k C) ∧ Param.density d ≤ 3*spendAt D := by
  obtain ⟨j,g⟩ := r
  have w := ((A.flag_limit B).mul (Approaches.fixed _)).lt
    ((Approaches.fixed _).mul (A.info_limit j)) g
  have l := room.eventual (f:=A.mass) (fun _ hx => A.tends hx)
  obtain ⟨n,v,u,h⟩ := ((A.eventually_ready B z₀).and (l.and w)).some
  let D := Layout.plan v
  have p := room.prepare v u
  have t := debit D many ((p.lift room.large).rich light high)
  refine ⟨_,p,D,rare D t ?_,t⟩
  rw [Layout.flag_eq]
  exact Rat.le_trans (Rat.le_of_lt h)
    (Rat.mul_le_mul_of_nonneg_left (Layout.info_le v j) Rat.natCast_nonneg)

end EH26.Slack
