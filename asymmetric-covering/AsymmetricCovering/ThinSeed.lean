module
public import AsymmetricCovering.ThinTables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Draw the recoding data once and reuse it at every word. -/
@[expose] public section
namespace AsymmetricCovering.Recode
open Finset Thin
open scoped Classical
noncomputable section
variable {F U : Type} [Field F] [AddCommGroup U] [DecidableEq F] [DecidableEq U]
  [Fintype F] [Fintype Fˣ] [Fintype U]
variable {n Q L : ℕ} (e : Fin Q ≃ F) (g : Fin L ≃ U) (f : Word n → Fin Q × Fin L)

abbrev Data (F U : Type) [Field F] := Seed F U × Coins (Move F U)

def dataWeight (τ β : ℝ) (w : Data F U) : ℝ :=
  uniform w.1 * weight (τ/rate f F U) (β/(1-τ)) w.2

def atWord (w : Data F U) (x : Word n) : Block n F U := ((x,w.1),w.2)

theorem data_total (τ β : ℝ) : ∑ w : Data F U, dataWeight f τ β w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [dataWeight,← mul_sum,weight_total,mul_one]
  exact uniform_total (Seed F U)

omit [AddCommGroup U] [DecidableEq U] in
theorem factor_word (τ β : ℝ) (w : Data F U) (x : Word n) :
    blockWeight f τ β (atWord w x) = uniform x * dataWeight f τ β w := by
  simp only [blockWeight,atWord,joint,dataWeight,uniform,Fintype.card_prod,Nat.cast_mul]
  rw [← mul_assoc (1 / _),div_mul_div_comm,one_mul]

omit [AddCommGroup U] in
theorem regroup (τ β : ℝ) (Y : Block n F U → ℝ) :
    ∑ z, blockWeight f τ β z * Y z =
    ∑ w : Data F U, dataWeight f τ β w * ∑ x : Word n, uniform x * Y (atWord w x) := by
  let p : (Data F U × Word n) ≃ Block n F U :=
    ⟨fun z => atWord z.1 z.2,fun z => ((z.1.2,z.2),z.1.1),fun _ => rfl,fun _ => rfl⟩
  rw [← Equiv.sum_comp p (fun z => blockWeight f τ β z * Y z),Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change blockWeight f τ β (atWord w x) * _ = _
  rw [factor_word,mul_comm (uniform x),mul_assoc]
  rfl

omit [AddCommGroup U] [DecidableEq U] in
include e g in
theorem move_count : Fintype.card (Move F U) = (Q-1)*L := by
  let h : Fˣ ≃ {a : F // a ≠ 0} :=
    ⟨fun a => ⟨a,a.ne_zero⟩,fun a => Units.mk0 a.val a.property,
      fun _ => Units.ext rfl,fun _ => rfl⟩
  have hf : Fintype.card F = Q := (Fintype.card_congr e.symm).trans (Fintype.card_fin Q)
  have hu : Fintype.card U = L := (Fintype.card_congr g.symm).trans (Fintype.card_fin L)
  rw [Fintype.card_prod,Fintype.card_congr h,hu]
  simp [Fintype.card_subtype_compl,hf]

theorem law_of_attains {u τ β : ℝ} (hA : Labeling.Attains Q n L u)
    (ht : 0 ≤ τ) (hb : 0 ≤ β) (h : β ≤ 1-τ) (hu : τ * (((Q-1)*L : ℕ):ℝ) ≤ u) :
    ∃ f : Word n → Fin Q × Fin L,
      Law (active e g f) (blockWeight f τ β) τ β ∧
      (∀ w : Data F U, 0 ≤ dataWeight f τ β w) ∧
      ∑ w : Data F U, dataWeight f τ β w = 1 := by
  obtain ⟨f,hf⟩ := hA
  have hx := block_law e g f τ β ht hb h (by
    rw [move_count e g]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans hf)
  refine ⟨f,hx,?_,data_total f τ β⟩
  intro w
  have hz := hx.nonneg (atWord w ∅)
  rw [factor_word] at hz
  exact nonneg_of_mul_nonneg_right hz (by unfold uniform; positivity)

end
end AsymmetricCovering.Recode
