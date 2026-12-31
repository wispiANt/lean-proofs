module
public import AsymmetricCovering.ThinSeed

/-! Independent blocks, with possibly different local labelings. -/
@[expose] public section
namespace AsymmetricCovering.Thin
open Finset
open scoped Classical
noncomputable section

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {V : B → Ω → Set A} {m : B → Ω × Coins A → ℝ} {τ β : ℝ}

theorem product_total (h : ∀ b, Law (V b) (m b) τ β) :
    ∑ z, Cells.mass m z = 1 := by
  rw [Cells.total]
  exact prod_eq_one fun b _ => (h b).total

theorem product_permit (h : ∀ b, Law (V b) (m b) τ β) (b : B) (a : A) :
    (∑ z, if a ∈ permit (V b) (z b) then Cells.mass m z else 0) = τ := by
  have he := Cells.cylinder m (fun c => (h c).total) {b}
    (fun c x => a ∈ permit (V c) x) τ (fun c _ => (h c).p_mass a)
  simpa [Cells.prob] using he

def permits (V : B → Ω → Set A) (z : B → Ω × Coins A) :=
  univ.filter fun p : B × A => p.2 ∈ permit (V p.1) (z p.1)

theorem product_count (h : ∀ b, Law (V b) (m b) τ β) :
    ∑ z, Cells.mass m z * ((permits V z).card : ℝ) =
      Fintype.card B * (Fintype.card A : ℝ) * τ := by
  unfold permits
  simp only [← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp only [product_permit h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul]

theorem product_table (h : ∀ b, Law (V b) (m b) τ β) :
    ∃ t : B → Set A → ℝ, (∀ b s, 0 ≤ t b s) ∧ (∀ b, ∑ s, t b s = 1) ∧
      (∀ b a, (∑ s, if a ∈ s then t b s else 0) = β) ∧
      ∀ g : (B → Set A) → ℝ,
        ∑ z, Cells.mass m z * g (fun b => forbid (V b) (z b)) =
          ∑ s, Cells.mass t s * g s := by
  refine ⟨fun b => push (m b) (forbid (V b)),fun b => (exclude_law (h b)).1,
    fun b => (exclude_law (h b)).2.1,fun b => (exclude_law (h b)).2.2,?_⟩
  intro g
  have e := push_eval (Cells.mass m) (fun z b => forbid (V b) (z b)) g
  simp_rw [push_product m (fun b => forbid (V b))] at e
  exact e.symm

end
end AsymmetricCovering.Thin
