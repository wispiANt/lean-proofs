module

public import EH26.SlackSupply

/-! The two scheduled stages and their combined debit. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Cells.Grid (loglog)
variable {z : Point} {a b : Rat} {C : Nat}

theorem Prep.mean_branch (H : Prep P Q z a b) (f : Nat → Rat)
    (zero : ∀ j, Occurs H.stage.law j → j ≠ H.stage.name none → f j = 0) :
    H.stage.law.mean f = a*f (H.stage.name none) := by
  rw [Stage.law,mean_image]
  change H.channel.publicLaw.mean (fun y => f (H.stage.name y)) = _
  rw [Channel.publicLaw,mean_law]
  change total (none :: P.xs.map some)
    (fun y => H.channel.base y * H.channel.mass y * f (H.stage.name y)) = _
  rw [total,mapped,H.mass,Rat.mul_one]
  have e : total P.xs (fun x => H.channel.base (some x) * H.channel.mass (some x) *
      f (H.stage.name (some x))) = total P.xs (fun _ => 0) := by
    apply total_eq
    intro x hx
    have m : some x ∈ H.channel.options := List.mem_cons_of_mem _ (List.mem_map_of_mem hx)
    have p := Rat.mul_nonneg (H.channel.nonneg _ m) (H.channel.mass_nn (some x))
    by_cases g : 0 < H.channel.base (some x) * H.channel.mass (some x)
    · have o : Occurs H.channel.publicLaw (some x) := in_law.mpr ⟨m,g⟩
      have r : Occurs H.stage.law (H.stage.name (some x)) :=
        (in_image ..).mpr ⟨some x,o,rfl⟩
      have ne : H.stage.name (some x) ≠ H.stage.name none := by
        intro t
        have u := H.stage.decode o
        rw [t,H.stage.decode H.success] at u
        cases u
      rw [zero _ r ne,Rat.mul_zero]
    rw [Rat.le_antisymm (Rat.not_lt.mp g) p,Rat.zero_mul]
  rw [e,total_const,Rat.mul_zero,Rat.add_zero]
  rfl

def carry (S : Posterior F) (R : Stage Q) : Stage S :=
  if h : S = Q then h.symm ▸ R else Stage.plain S (fun _ => ())

theorem carry_eq (R : Stage Q) : carry Q R = R := by rw [carry,dif_pos rfl]

theorem carry_proper (S : Posterior F) (R : Stage Q) (h : R.Proper) :
    (carry S R).Proper := by
  by_cases e : S = Q
  · subst S; rw [carry_eq]; exact h
  rw [carry,dif_neg e]
  exact Stage.ordinary _ _

namespace Pair
variable (T : Pair P i C)

def second (j : Nat) : Stage (T.prep.stage.after j) :=
  if j = T.prep.stage.name none then carry _ (Stage.observe T.D)
  else Stage.plain _ (fun _ => ())

theorem proper (j : Nat) : (T.second j).Proper := by
  rw [second]
  split
  · exact carry_proper _ _ (Stage.active_charge _)
  exact Stage.ordinary _ _

theorem success (f : (S : Posterior F) → Stage S → Rat) :
    f (T.prep.stage.after (T.prep.stage.name none)) (T.second (T.prep.stage.name none)) =
      f T.Q (Stage.observe T.D) := by
  rw [second,if_pos rfl,T.prep.next,carry_eq]

def remain (R : Stage Q) := R.law.mean (fun j => energy (R.after j))

theorem energy_debit :
    Param.density d + 4*T.prep.stage.law.mean (fun j => remain (T.second j)) ≤ 4*energy P := by
  let f (j : Nat) := energy (T.prep.stage.after j) - remain (T.second j)
  have g : T.a * spendAt T.D ≤ T.prep.stage.law.mean f := by
    have e : T.prep.stage.law.mean (fun j =>
        if j = T.prep.stage.name none then spendAt T.D else 0) = T.a * spendAt T.D := by
      rw [T.prep.mean_branch _ (fun _ _ h => if_neg h),if_pos rfl]
    rw [← e]
    apply Registers.mono
    intro j _
    unfold f
    split
    · rename_i q
      subst j
      rw [T.success (fun S R => energy S - remain R)]
      have := spend (Stage.observe T.D)
      change spendAt T.D + remain (Stage.observe T.D) ≤ energy T.Q at this
      grind
    have : remain (T.second j) ≤ energy (T.prep.stage.after j) := energy_le _
    grind
  have b : T.prep.stage.law.mean f + T.prep.stage.law.mean (fun j => remain (T.second j)) =
      T.prep.stage.law.mean (fun j => energy (T.prep.stage.after j)) := by
    rw [← Law.add]
    apply congr_mean
    intro j _; unfold f; grind
  have := energy_le T.prep.stage
  have := T.debit
  have := Param.density_pos d
  have := Rat.mul_le_mul_of_nonneg_right T.large (show 0 ≤ spendAt T.D by grind)
  grind

theorem second_fee (j : Nat) : fee (T.second j) ≤ quality d C * information (T.second j) := by
  by_cases e : j = T.prep.stage.name none
  · subst j
    rw [T.success (fun _ R => fee R),T.success (fun _ R => information R)]
    obtain ⟨n,h⟩ := T.rare
    exact Rat.le_trans (T.D.supplement n) h
  rw [second,if_neg e,no_fee _ _ (by intros; rfl),free_charge,Rat.mul_zero]
  exact Rat.le_refl

end Pair
end EH26.Slack
