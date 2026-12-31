module
public import AsymmetricCovering.BudgetCore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Aggregate permissible arrivals and duplicate records for Proposition 1. -/
@[expose] public section
namespace AsymmetricCovering.Labeling
open Finset
noncomputable section

variable {Ω X Y A : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq Y] [DecidableEq A]

def excess (R : Finset A) (f : A → Y) (y : Y) : ℝ :=
  (((R.filter fun a => f a = y).card - 1 : ℕ) : ℝ)

omit [Fintype A] in
theorem fiber_charge (P R : Finset A) (f : A → Y) (hs : R ⊆ P) :
    (P.card:ℝ) ≤ (P.image f).card + ((P \ R).card:ℝ) + ∑ y, excess R f y := by
  have e : (∑ y : Y, (if y ∈ P.image f then (1:ℝ) else 0)) = (P.image f).card := by rw [sum_boole,filter_mem_eq_inter,univ_inter]
  have hc := sum_card_fiberwise_eq_card_filter R univ f
  rw [filter_true_of_mem (fun _ _ => mem_univ _)] at hc
  have he : (R.card:ℝ) ≤ (P.image f).card + ∑ y, excess R f y := by
    rw [← hc,Nat.cast_sum,← e,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    unfold excess
    split
    · exact_mod_cast (show (R.filter fun a => f a = y).card ≤
        1 + ((R.filter fun a => f a = y).card-1) by omega)
    · rename_i hy
      have h : R.filter (fun a => f a = y) = ∅ := by
        ext a
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun h => hy (mem_image.mpr ⟨a,hs h.1,h.2⟩)
      simp [h]
  have eq : ((P \ R).card:ℝ) + R.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  linarith

omit [DecidableEq A] in
theorem duplicate_sum (p : Ω → ℝ) (R : Ω → X → Finset A) (f : Ω → X → A → Y)
    (r q M : ℝ) (hM : 0 < M) (hr : 0 ≤ r) (bad : Finset (X × Y))
    (hbad : (bad.card:ℝ)*M ≤ Fintype.card X * (Fintype.card A:ℝ) * (r+1))
    (hy : Fintype.card Y ≤ Fintype.card A)
    (hreg : ∀ x y, (x,y) ∉ bad →
      ∑ z, p z * excess (R z x) (f z x) y ≤ r^2*q^2)
    (hmax : ∀ x y, (x,y) ∈ bad →
      ∑ z, p z * excess (R z x) (f z x) y ≤ r) :
    ∑ z, p z * ∑ x, ∑ y, excess (R z x) (f z x) y ≤
      Fintype.card X * (Fintype.card A:ℝ) * (r^2*q^2 + r*(r+1)/M) := by
  classical
  let E := fun z (w : X × Y) => excess (R z w.1) (f z w.1) w.2
  have hh (w : X × Y) : (∑ z, p z * E z w) ≤
      r^2*q^2 + (if w ∈ bad then (1:ℝ) else 0)*r := by
    rcases w with ⟨x,y⟩
    split
    · rw [one_mul]
      exact (hmax x y ‹_›).trans (le_add_of_nonneg_left (by positivity))
    · rw [zero_mul,add_zero]
      exact hreg x y ‹_›
  have h := sum_le_sum (s := univ) fun w _ => hh w
  rw [sum_comm,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,
    nsmul_eq_mul,Nat.cast_mul,← sum_mul,sum_boole,filter_mem_eq_inter,univ_inter] at h
  simp_rw [← mul_sum,Fintype.sum_prod_type] at h
  rw [mul_add]
  apply h.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hy) (Nat.cast_nonneg _)) (by positivity)
  · rw [← mul_div_assoc,le_div_iff₀ hM]
    linarith only [mul_le_mul_of_nonneg_right hbad hr]


omit [DecidableEq Y] in
theorem discard_sum (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (P : Ω → Finset A)
    (R : Ω → X → Finset A) (shift : A → Equiv.Perm X)
    (U V : Ω → A → Finset X) [DecidableEq X] (b ξ : ℝ)
    (cover : ∀ z x a, a ∈ P z → a ∉ R z x → shift a x ∈ U z a ∨ shift a x ∈ V z a)
    (hu : ∀ a, ∑ z, p z * ((U z a).card:ℝ) ≤ Fintype.card X * b)
    (hv : ∀ a, ∑ z, p z * ((V z a).card:ℝ) ≤ Fintype.card X * ξ) :
    ∑ z, p z * ∑ x, (((P z \ R z x).card):ℝ) ≤
      Fintype.card X * (Fintype.card A:ℝ) * (b+ξ) := by
  have h (z : Ω) : ∑ x, ((P z \ R z x).card:ℝ) ≤
      ∑ a, (((U z a).card:ℝ) + (V z a).card) := by
    have e (x : X) : ((P z \ R z x).card:ℝ) =
        ∑ a, if a ∈ P z \ R z x then (1:ℝ) else 0 := by
      rw [sum_boole,filter_mem_eq_inter,univ_inter]
    simp_rw [e]
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    rw [sum_boole,← Nat.cast_add,Nat.cast_le]
    apply le_trans _ (card_union_le (U z a) (V z a))
    apply card_le_card_of_injOn (shift a)
    · intro x hx
      have hx' := mem_sdiff.mp (mem_filter.mp hx).2
      exact mem_union.mpr (cover z x a hx'.1 hx'.2)
    · exact (shift a).injective.injOn
  apply (sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (h z) (hp z)).trans
  simp only [mul_sum,mul_add]
  rw [sum_comm]
  simp only [sum_add_distrib]
  have hh := add_le_add (sum_le_sum (s := univ) fun a _ => hu a)
    (sum_le_sum (s := univ) fun a _ => hv a)
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hh
  exact hh.trans (le_of_eq (by ring))

theorem floor_loss (T m q α ξ M : ℝ) (hT : 0 ≤ T) (hm : 0 ≤ m)
    (hq : 0 ≤ q) (hM : 0 < M) :
    (ξ + T*q + (m*T)*q*(1 - (⌊(1-α)*M⌋₊:ℝ)/M) + ξ) +
      ((m*T)^2*q^2 + (m*T)*(m*T+1)/M) ≤ frozenLoss T m q α ξ M := by
  have h : 1 - (⌊(1-α)*M⌋₊:ℝ)/M ≤ α + 1/M := by
    have he : (1-α) - 1/M ≤ (⌊(1-α)*M⌋₊:ℝ)/M := by
      rw [le_div_iff₀ hM,sub_mul,div_mul_cancel₀ _ hM.ne']
      linarith [Nat.lt_floor_add_one ((1-α)*M)]
    linarith
  unfold frozenLoss coreLoss
  have hl := mul_le_mul_of_nonneg_left h (show 0 ≤ (m*T)*q by positivity)
  simp only [div_eq_mul_inv] at hl ⊢
  linarith

/-- The source sum is unnormalized. U and V bound discarded arrivals at
unreserved and reserved destinations, respectively. The two duplicate
hypotheses are precisely the inputs to duplicate_sum. -/
theorem frozen_count (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (P : Ω → Finset A)
    (R : Ω → X → Finset A) (f : Ω → X → A → Y) (hR : ∀ z x, R z x ⊆ P z)
    (τ T m q α ξ M : ℝ) (hT : 0 ≤ T) (hm : 0 ≤ m) (hq : 0 ≤ q) (hM : 0 < M)
    (hP : τ * Fintype.card A ≤ ∑ z, p z * ((P z).card:ℝ))
    (hd : ∑ z, p z * ∑ x, (((P z \ R z x).card):ℝ) ≤
      Fintype.card X * (Fintype.card A:ℝ) *
        (ξ + T*q + (m*T)*q*(1 - (⌊(1-α)*M⌋₊:ℝ)/M) + ξ))
    (he : ∑ z, p z * ∑ x, ∑ y, excess (R z x) (f z x) y ≤
      Fintype.card X * (Fintype.card A:ℝ) * ((m*T)^2*q^2 + (m*T)*(m*T+1)/M)) :
    (τ - frozenLoss T m q α ξ M) * Fintype.card X * Fintype.card A ≤
      ∑ z, p z * ∑ x, (((P z).image (f z x)).card:ℝ) := by
  have h := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ =>
      fiber_charge (P z) (R z x) (f z x) (hR z x)) (hp z)
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,mul_add] at h
  have hl : τ * Fintype.card A * Fintype.card X ≤
      ∑ z, p z * ((Fintype.card X:ℝ) * (P z).card) := by
    have h' := mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
    rw [sum_mul] at h'
    exact h'.trans (sum_le_sum fun z _ => le_of_eq (by ring))
  have hh := mul_le_mul_of_nonneg_left (floor_loss T m q α ξ M hT hm hq hM)
    (show 0 ≤ Fintype.card X * (Fintype.card A:ℝ) by positivity)
  linarith only [hl,h,hd,he,hh]

end
end AsymmetricCovering.Labeling
