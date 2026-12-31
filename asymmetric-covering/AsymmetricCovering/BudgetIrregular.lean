module
public import AsymmetricCovering.BudgetLoss
public import AsymmetricCovering.LineWeb
public import AsymmetricCovering.Actions
import Mathlib.Tactic.Ring

@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
open scoped Classical
noncomputable section

variable {I A K : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]
  [Field K] [Fintype K] [DecidableEq K]

omit [Fintype A] in
theorem singular_mass (F : Frame I A K) :
    (univ.filter (fun z : Space I K => first z = 0)).card * Fintype.card K ≤
      Fintype.card (Space I K) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let S := univ.filter (fun z : Space I K => first z = 0)
  have h := lines_count F Unit a
  simp only [Fintype.card_prod,Fintype.card_unit,one_mul] at h
  rw [← h]
  apply Nat.mul_le_mul_right
  apply card_le_card_of_injOn (fun z => ((),z))
  · intro z hz
    have he : first z = 0 := (mem_filter.mp hz).2
    exact mem_image.mpr ⟨((),z),mem_univ _,by simp [lineWeb,foot,he]⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

theorem irregular_mass (F : Frame I A K) :
    (∑ z : Space I K, ∑ w : K, if ¬ regular F z w then 1 else 0 : ℕ) ≤
      Fintype.card (Space I K)*(Fintype.card A + 1) := by
  have h (z : Space I K) : (∑ w : K, if ¬ regular F z w then 1 else 0 : ℕ) ≤
      Fintype.card A + (if first z = 0 then 1 else 0)*Fintype.card K := by
    rw [sum_boole]
    by_cases hz : first z = 0
    · rw [ite_eq_left hz,one_mul]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right hz,zero_mul,add_zero]
      exact irregular_targets F hz univ
  apply (sum_le_sum (s := univ) fun z _ => h z).trans
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_mul,sum_boole,mul_add,mul_one]
  exact Nat.add_le_add_left (singular_mass F) _

namespace Tower
variable {F U : Type} [Field F] [Field I] [Fintype Fˣ] [Fintype U]

def irregularSet (T : Tower F I K) (U : Type) [Fintype U] :=
  univ.filter fun x : State I K U × (Fˣ × Color I K U) =>
    ¬ regular T.frame x.1.2.1 x.2.2.2.1

theorem irregular_size (T : Tower F I K) (U : Type) [Fintype U] :
    (T.irregularSet U).card * Fintype.card K ≤
      Fintype.card (State I K U) * Fintype.card (Action F I K U) * (Fintype.card (Dir F I)+1) := by
  have hs : (T.irregularSet U).card = ∑ x : State I K U × (Fˣ × Color I K U), if ¬ regular T.frame x.1.2.1 x.2.2.2.1 then 1 else 0 := by rw [sum_boole]; rfl
  rw [show _ = _ from hs]
  let g := fun (z : Space I K) (w : K) => if ¬ regular T.frame z w then (1:ℕ) else 0
  change (∑ x : State I K U × (Fˣ × Color I K U), g x.1.2.1 x.2.2.2.1) * _ ≤ _
  simp only [State,Color,Fintype.sum_prod_type,sum_const,card_univ,smul_eq_mul,← mul_sum]
  unfold g
  have h := irregular_mass T.frame
  let c := Fintype.card I * Fintype.card (I → U) * Fintype.card Fˣ *
    Fintype.card I * Fintype.card U * Fintype.card K
  apply le_trans _ (le_trans (Nat.mul_le_mul_left c h) _)
  · unfold c
    exact le_of_eq (by ring)
  · unfold c
    simp only [Action,Dir,Fintype.card_prod]
    exact le_of_eq (by ring)

end Tower
end
end AsymmetricCovering.Geometry
