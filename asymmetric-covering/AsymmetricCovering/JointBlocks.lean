module
public import AsymmetricCovering.ThinProduct
import Mathlib.Tactic.Ring

/-! Regrouping the independent word, recoding and thinning experiments. -/
@[expose] public section
namespace AsymmetricCovering.Recode
open Finset Cells
noncomputable section

variable {F U B Ω : Type} [Field F] [DecidableEq F] [DecidableEq U]
    [Fintype F] [Fintype Fˣ] [Fintype U] [Fintype B] [DecidableEq B]
    {n Q L : ℕ} (f : Word n → Fin Q × Fin L) (τ β : ℝ)

def dataMass (w : B → Data F U) := mass (fun _ => dataWeight f τ β) w
def blockMass (z : B → Block n F U) := mass (fun _ => blockWeight f τ β) z
def sampleAt (w : B → Data F U) (x : B → Word n) (b : B) := atWord (w b) (x b)

def splitWords : ((B → Data F U) × (B → Word n)) ≃ (B → Block n F U) where
  toFun p := sampleAt p.1 p.2
  invFun z := (fun b => ((z b).1.2,(z b).2),fun b => (z b).1.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq B] [DecidableEq U] in
theorem factor_sample (w : B → Data F U) (x : B → Word n) :
    blockMass f τ β (sampleAt w x) = dataMass f τ β w * (1/2^(Fintype.card B*n)) := by
  unfold blockMass dataMass Cells.mass sampleAt
  simp only [factor_word,prod_mul_distrib,uniform,Word,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,prod_const,card_univ,div_pow,one_pow,← pow_mul]
  rw [mul_comm n,mul_comm]

theorem regroup_product (Y : (B → Block n F U) → ℝ) :
    ∑ z, blockMass f τ β z * Y z =
      ∑ w : B → Data F U, dataMass f τ β w *
        ∑ x : B → Word n, Y (sampleAt w x) / 2^(Fintype.card B*n) := by
  rw [← Equiv.sum_comp splitWords (fun z => blockMass f τ β z * Y z),Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change blockMass f τ β (sampleAt w x) * Y (sampleAt w x) = _
  rw [factor_sample]
  ring

variable [AddCommGroup U]

theorem dataMass_total : ∑ w : B → Data F U, dataMass f τ β w = 1 := by
  unfold dataMass
  rw [Cells.total]
  exact prod_eq_one fun _ _ => data_total f τ β

omit [AddCommGroup U] [DecidableEq B] [DecidableEq U] in
theorem dataMass_nonneg (hd : ∀ w : Data F U, 0 ≤ dataWeight f τ β w)
    (w : B → Data F U) : 0 ≤ dataMass f τ β w := prod_nonneg fun b _ => hd (w b)

end
end AsymmetricCovering.Recode
