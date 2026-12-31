module
public import AsymmetricCovering.JointBlocks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An independent seed common to all blocks. The exclusion table may be
replaced by its product law even inside a test involving the seed. -/
@[expose] public section
namespace AsymmetricCovering.Recode
open Finset Cells Thin
open scoped Classical
noncomputable section

variable {Ω X A B : Type} (p : Ω → ℝ) (m : X → ℝ)
def independent (s : Ω × X) := p s.1 * m s.2

theorem independent_nonneg (hp : ∀ z, 0 ≤ p z) (hm : ∀ x, 0 ≤ m x) (s : Ω × X) :
    0 ≤ independent p m s := mul_nonneg (hp s.1) (hm s.2)

variable [Fintype Ω] [Fintype X]

theorem independent_sum (Y : Ω → X → ℝ) :
    ∑ s, independent p m s * Y s.1 s.2 =
      ∑ z, p z * ∑ x, m x * Y z x := by
  rw [Fintype.sum_prod_type]
  simp only [independent,mul_sum,mul_assoc]

theorem independent_total (hp : ∑ z, p z = 1) (hm : ∑ x, m x = 1) :
    ∑ s, independent p m s = 1 := by
  simpa only [mul_one,hp,hm] using independent_sum p m (fun _ _ => 1)

theorem independent_first (hm : ∑ x, m x = 1) (Y : Ω → ℝ) :
    ∑ s, independent p m s * Y s.1 = ∑ z, p z * Y z := by
  simpa only [← sum_mul,hm,one_mul] using independent_sum p m (fun z _ => Y z)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem independent_table {V : B → X → Set A} {w : B → X × Coins A → ℝ} {τ β : ℝ}
    (h : ∀ b, Law (V b) (w b) τ β) :
    ∃ t : B → Set A → ℝ, (∀ b s, 0 ≤ t b s) ∧ (∀ b, ∑ s, t b s = 1) ∧
      (∀ b a, (∑ s, if a ∈ s then t b s else 0) = β) ∧
      ∀ g : Ω → (B → Set A) → ℝ,
        ∑ s, independent p (mass w) s * g s.1 (fun b => forbid (V b) (s.2 b)) =
          ∑ z, p z * ∑ t', mass t t' * g z t' := by
  obtain ⟨t,h1,h2,h3,h4⟩ := product_table h
  refine ⟨t,h1,h2,h3,fun g => ?_⟩
  rw [independent_sum p (mass w) (fun z x => g z (fun b => forbid (V b) (x b)))]
  exact sum_congr rfl fun z _ => congrArg (p z * ·) (h4 (g z))

variable {F U : Type} [Field F] [DecidableEq F] [DecidableEq U]
    [Fintype F] [Fintype Fˣ] [Fintype U]
    {n Q L : ℕ} (f : Word n → Fin Q × Fin L) (τ β : ℝ)

theorem independent_regroup (Y : Ω → (B → Block n F U) → ℝ) :
    ∑ s, independent p (dataMass f τ β) s *
      ∑ x : B → Word n, Y s.1 (sampleAt s.2 x) =
      (2:ℝ)^(Fintype.card B*n) * ∑ z, p z * ∑ b, blockMass f τ β b * Y z b := by
  rw [independent_sum p _ (fun z w => ∑ x : B → Word n, Y z (sampleAt w x)),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [regroup_product,mul_left_comm]
  apply congrArg (p z * ·)
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_left_comm]
  apply congrArg (dataMass f τ β w * ·)
  rw [mul_sum]
  exact sum_congr rfl fun x _ => (mul_div_cancel₀ _ (by positivity)).symm

end
end AsymmetricCovering.Recode
