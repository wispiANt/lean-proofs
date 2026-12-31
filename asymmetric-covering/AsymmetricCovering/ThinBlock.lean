module
public import AsymmetricCovering.ThinLaw
public import AsymmetricCovering.Availability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ye Lemma 12, one block. Uniform word and recoding seed are independent
of all the action coins. The rate uses the actual achieved yield. -/
@[expose] public section
namespace AsymmetricCovering.Recode
open Finset Thin
open scoped Classical
noncomputable section

def uniform {A : Type} [Fintype A] (_ : A) : ℝ := 1 / Fintype.card A

theorem uniform_total (A : Type) [Fintype A] [Nonempty A] : ∑ x : A, uniform x = 1 := by
  have hp : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (∑ x : A, uniform x) = ∑ _ : A, 1 / (Fintype.card A : ℝ) from rfl,
    sum_const,nsmul_eq_mul,card_univ,mul_div_cancel₀ _ hp]

variable {F U : Type} [Field F] [AddCommGroup U] [DecidableEq F] [DecidableEq U]
variable {n Q L : ℕ} (e : Fin Q ≃ F) (g : Fin L ≃ U) (f : Word n → Fin Q × Fin L)

abbrev Sample (n : ℕ) (F U : Type) [Field F] := Word n × Seed F U
abbrev Block (n : ℕ) (F U : Type) [Field F] := Sample n F U × Coins (Move F U)

def active (x : Sample n F U) : Set (Move F U) := ↑(available e g f x.1 x.2)

theorem permitted_edge (z : Block n F U) (a : Move F U) (h : a ∈ permit (active e g f) z) :
    ∃ i ∉ z.1.1, firstCode e f z.1.2 (insert i z.1.1) = firstCode e f z.1.2 z.1.1 + a.1 ∧
      shortCode e g f z.1.2 (insert i z.1.1) = shortCode e g f z.1.2 z.1.1 + a.2 :=
  realize e g f z.1.1 z.1.2 a h.1

theorem tables_disjoint (z : Block n F U) :
    Disjoint (permit (active e g f) z) (forbid (active e g f) z) := Thin.disjoint _ _

variable [Fintype F] [Fintype Fˣ] [Fintype U]

def rate (F U : Type) [Field F] [Fintype Fˣ] [Fintype U] :=
  (∑ x, ((Labeling.distinctUp f x).card : ℝ)) / (Fintype.card (Move F U) * 2^n)

theorem active_mass (a : Move F U) :
    (∑ x, if a ∈ active e g f x then uniform x else 0) = rate f F U := by
  let k := fun x => (univ.filter fun s => a ∈ available e g f x s).card
  have he (x : Word n) : (∑ s : Seed F U, if a ∈ active e g f (x,s) then uniform (x,s) else 0) =
      (k x : ℝ) * (1 / Fintype.card (Sample n F U)) := by
    have h (s : Seed F U) : (if a ∈ active e g f (x,s) then uniform (x,s) else 0) =
        (if a ∈ available e g f x s then (1:ℝ) else 0) * (1 / Fintype.card (Sample n F U)) := by
      by_cases hs : a ∈ available e g f x s <;> simp [hs,active,uniform,Sample]
    simp_rw [h]
    rw [← sum_mul,sum_boole]
  rw [Fintype.sum_prod_type,sum_congr rfl (fun x _ => he x),← sum_mul,rate]
  have hh : (Fintype.card (Move F U) : ℝ) * (∑ x, (k x : ℝ)) =
      Fintype.card (Seed F U) * ∑ x, ((Labeling.distinctUp f x).card : ℝ) := by
    exact_mod_cast availability_count e g f a
  have h1 : (0:ℝ) < Fintype.card (Move F U) := by exact_mod_cast Fintype.card_pos
  have h2 : (0:ℝ) < Fintype.card (Seed F U) := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card (Sample n F U) = 2^n * Fintype.card (Seed F U) := by
    simp only [Sample,Fintype.card_prod,Word,Fintype.card_finset,Fintype.card_fin]
  rw [hcard,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  linarith


def blockWeight (τ β : ℝ) (z : Block n F U) :=
  joint uniform (τ / rate f F U) (β / (1-τ)) z

theorem block_law (τ β : ℝ) (ht : 0 ≤ τ) (hb : 0 ≤ β) (h : β ≤ 1-τ)
    (hf : τ * Fintype.card (Move F U) * 2^n ≤ ∑ x, ((Labeling.distinctUp f x).card : ℝ)) :
    Law (active e g f) (blockWeight f τ β) τ β := by
  have h1 : (0:ℝ) < Fintype.card (Move F U) := by exact_mod_cast Fintype.card_pos
  have hr : τ ≤ rate f F U := by
    unfold rate
    rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact hf
  exact make_law uniform _ _ _ _ (fun _ => by unfold uniform; positivity)
    (uniform_total _) (active_mass e g f) ht hr hb h

end
end AsymmetricCovering.Recode
