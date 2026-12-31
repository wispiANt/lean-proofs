module
public import AsymmetricCovering.BaseLabels
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-! In (5.29) independent uniform translations of the short alphabet suffice.
Transitivity on action labels gives the exact marginal by double counting. -/
@[expose] public section
namespace AsymmetricCovering.Recode
open Finset
noncomputable section
variable {F U : Type} [Field F] [AddCommGroup U] [DecidableEq F] [DecidableEq U]

abbrev Seed (F U : Type) [Field F] := Fˣ × (F → U)
abbrev Move (F U : Type) [Field F] := Fˣ × U

def transform (p : F) (s : Seed F U) (a : Move F U) : Move F U :=
  (s.1*a.1,a.2+s.2 (p+a.1)-s.2 p)

omit [DecidableEq F] [DecidableEq U] in
theorem inj (p : F) (s : Seed F U) : Function.Injective (transform p s) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  have e : a = b := mul_left_cancel (congrArg Prod.fst h : s.1*a = s.1*b)
  subst b
  simpa [transform] using h

def update (p : F) (u : U) : F → U := fun x => if x = p then 0 else u

def transport (p : F) (a b : Move F U) : Equiv.Perm (Seed F U) :=
  Equiv.prodCongr (Equiv.mulLeft (b.1*a.1⁻¹)) (Equiv.addRight (update p (b.2-a.2)))

omit [DecidableEq U] in
theorem equivariant (p : F) (a b : Move F U) (s : Seed F U) (v : Move F U) :
    transform p (transport p a b s) v = b ↔ transform p s v = a := by
  have hn : p + (v.1 : F) ≠ p := by simp
  have e : b.1*a.1⁻¹*s.1*v.1 = b.1 ↔ s.1*v.1 = a.1 := by
    rw [mul_assoc,mul_assoc]
    simp [inv_mul_eq_one,eq_comm]
  have e' : v.2 + (s.2 (p+v.1)+(b.2-a.2)) - s.2 p = b.2 ↔
      v.2+s.2 (p+v.1)-s.2 p = a.2 := by
    rw [show v.2 + (s.2 (p+v.1)+(b.2-a.2)) - s.2 p =
      (v.2+s.2 (p+v.1)-s.2 p - a.2) + b.2 by abel]
    simp [sub_eq_zero]
  simp only [transform,transport,Equiv.prodCongr_apply,Equiv.coe_mulLeft,
    Equiv.coe_addRight,Pi.add_apply,update,ite_eq_right hn,ite_true,add_zero,Prod.ext_iff,Prod.map_fst,Prod.map_snd,e,e']

variable [Fintype F] [Fintype Fˣ] [Fintype U]

def offers (p : F) (S : Finset (Move F U)) (a : Move F U) :=
  univ.filter fun s : Seed F U => a ∈ S.image (transform p s)

theorem equiprobable (p : F) (S : Finset (Move F U)) (a b : Move F U) :
    (offers p S a).card = (offers p S b).card := by
  apply card_equiv (transport p a b)
  intro s
  simp only [offers,mem_filter,mem_univ,true_and,mem_image,equivariant]

theorem marginal (p : F) (S : Finset (Move F U)) (a : Move F U) :
    Fintype.card (Move F U) * (offers p S a).card = Fintype.card (Seed F U) * S.card := by
  calc
    _ = ∑ b : Move F U, (offers p S b).card := by
      simp_rw [← equiprobable p S a]
      simp
    _ = ∑ s : Seed F U, (S.image (transform p s)).card := by
      simp only [offers,card_filter]
      rw [sum_comm]
      simp only [← card_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      simp_rw [fun s => card_image_of_injective S (inj p s)]
      simp

end
end AsymmetricCovering.Recode
