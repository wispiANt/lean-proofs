module
public import AsymmetricCovering.Paint
public import AsymmetricCovering.BudgetIrregular
public import AsymmetricCovering.Collisions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096

/-! Sum the record bound over all output colors and source states. -/
public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Labeling
open scoped Classical
variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [AddCommGroup U] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype K] [Fintype U] [Fintype Ω]
  (T : Tower F I K)

theorem record_loss (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (q : ℝ) (R : Ω → Tables F I K U)
    (S : Ω → State I K U → Finset (Action F I K U))
    (f : Ω → State I K U → Action F I K U → Fˣ × Color I K U)
    (hd : ∀ z X e, (f z X e).1 = e.1.2)
    (hr : ∀ z X, ∀ e ∈ S z X,
      T.original (R z) X.1 X.2.1 X.2.2 e (f z X e).2 ∨
      ∃ a, T.other (R z) X.1 X.2.1 X.2.2 e (f z X e).2 a)
    (hj : ∀ i u v, u ≠ v → (∑ z, p z *
      (if (R z).marked i u ∧ (R z).marked i v then (1:ℝ) else 0)) ≤ q^2) :
    let r := (Fintype.card (Dir F I):ℝ)
    ∑ z, p z * ∑ X, ∑ y, excess (S z X) (f z X) y ≤
      Fintype.card (State I K U) * (Fintype.card (Action F I K U):ℝ) *
        (r^2*q^2 + r*(r+1)/Fintype.card K) := by
  intro r
  let E := fun X y z => (S z X).filter fun e => f z X e = y
  have hc (X y z) (e) (he : e ∈ E X y z) : e.1.2 = y.1 :=
    (hd z X e).symm.trans (congrArg Prod.fst (mem_filter.mp he).2)
  have hrec (X : State I K U) (y : Fˣ × Color I K U) (z) (e) (he : e ∈ E X y z) :
      T.original (R z) X.1 X.2.1 X.2.2 e y.2 ∨
      ∃ a, T.other (R z) X.1 X.2.1 X.2.2 e y.2 a := by
    obtain ⟨hm,rfl⟩ := mem_filter.mp he
    exact hr z X e hm
  refine duplicate_sum p S f r q (Fintype.card K) (by positivity) (Nat.cast_nonneg _)
    (T.irregularSet U) ?_ ?_ ?_ ?_
  · unfold r
    exact_mod_cast T.irregular_size U
  · simp only [Action,Color,Dir,Fintype.card_prod]
    exact le_of_eq (by ring)
  · intro X y hy
    have h : regular T.frame X.2.1 y.2.2.1 := by
      by_contra hn
      exact hy (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact T.regular_excess p hp q R (E X y) X.1 X.2.1 X.2.2 y.1 y.2 h
      (hc X y) (hrec X y) (hj y.2.1)
  · intro X y _
    have hb (z) : excess (S z X) (f z X) y ≤ r := by
      have h := records_bound (E X y z) (hc X y z) (hrec X y z)
      apply Nat.cast_le.mpr
      exact (Nat.sub_le _ 1).trans (h.trans (max_le Fintype.card_pos (card_le_univ _)))
    exact (sum_le_sum (s := univ) (fun z _ => mul_le_mul_of_nonneg_left (hb z) (hp z))).trans
      (by rw [← sum_mul,hs,one_mul])

end AsymmetricCovering.Geometry.Tower
