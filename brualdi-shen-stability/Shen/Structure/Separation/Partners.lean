module

public import Shen.Structure.Separation.Balls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Separation
open Finset
variable {m n : ℕ} {A : Board m n} {γ : ℝ} {i : Fin m} {U V : Finset (Fin m)}

def fraction (U S : Finset (Fin m)) : ℝ := ((U ∩ S).card : ℝ) / U.card

def delta (γ : ℝ) := γ^4 / 1000

def neighbors (A : Board m n) (γ : ℝ) (V : Finset (Fin m)) (p : Fin m) :=
  V.filter fun q => eta γ ≤ rho A p q

def partnerCount (A : Board m n) (γ : ℝ) (i : Fin m) (U V : Finset (Fin m)) : ℕ :=
  ∑ p ∈ U \ ball A i (3 * eta γ), (neighbors A γ (V \ ball A i (3 * eta γ)) p).card

theorem partnerCount_eq (A : Board m n) (γ : ℝ) (i : Fin m) (U V : Finset (Fin m)) :
    partnerCount A γ i U V = ((U ×ˢ V).filter fun z =>
      3 * eta γ < rho A i z.1 ∧ 3 * eta γ < rho A i z.2 ∧ eta γ ≤ rho A z.1 z.2).card := by
  unfold partnerCount
  rw [card_filter,sum_product]
  rw [show U \ ball A i (3 * eta γ) = U.filter (fun p => 3 * eta γ < rho A i p) by
    ext; simp, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : 3 * eta γ < rho A i p
  · simp only [hp,↓reduceIte,true_and]
    rw [← card_filter]
    congr 1
    ext
    simp [neighbors,and_assoc]
  simp [hp]

theorem fraction_nonneg (U S : Finset (Fin m)) : 0 ≤ fraction U S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem outside (hU : U.Nonempty) (S : Finset (Fin m)) :
    ((U \ S).card : ℝ) = (1 - fraction U S) * U.card := by
  have hu : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have e : (U \ S).card + (U ∩ S).card = U.card := card_sdiff_add_card_inter U S
  unfold fraction
  rw [sub_mul,div_mul_cancel₀ _ hu.ne',one_mul]
  exact eq_sub_of_add_eq (by exact_mod_cast e)

private theorem rectangle {P Q : Finset (Fin m)} (hP : P ⊆ U \ ball A i (3 * eta γ))
    (hQ : Q ⊆ V \ ball A i (3 * eta γ))
    (h : ∀ p ∈ P, ∀ q ∈ Q, eta γ ≤ rho A p q) :
    (P.card : ℝ) * Q.card ≤ partnerCount A γ i U V := by
  have e : P.card * Q.card ≤ partnerCount A γ i U V := by
    rw [partnerCount_eq,← card_product]
    apply card_le_card
    intro z hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have h₁ := hP hp
    have h₂ := hQ hq
    simp only [mem_sdiff,mem_ball,not_le] at h₁ h₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁.1,h₂.1⟩,h₁.2,h₂.2,h _ hp _ hq⟩
  exact_mod_cast e

private theorem separated_rectangle (p : Fin m) :
    (((U \ (ball A i (3 * eta γ) ∪ ball A p (2 * eta γ))).card : ℝ)) *
      ((V \ ball A i (3 * eta γ)) \ neighbors A γ (V \ ball A i (3 * eta γ)) p).card ≤
      partnerCount A γ i U V := by
  apply rectangle
  · intro x hx
    simp only [mem_sdiff,mem_union,not_or] at hx
    exact mem_sdiff.mpr ⟨hx.1,hx.2.1⟩
  · exact sdiff_subset
  intro x hx y hy
  simp only [mem_sdiff,mem_union,not_or,mem_ball,not_le] at hx
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have e : rho A p y < eta γ := not_le.mp fun h => hn (mem_filter.mpr ⟨hy,h⟩)
  have ht := rho_triangle A p y x
  rw [rho_symm A y x] at ht
  linarith only [ht,hx.2.2,e]

/-- Deterministic partner estimate for any two nonempty opposite-sign
populations meeting the two coverage tests. -/
theorem partner_bound (hU : U.Nonempty) (hV : V.Nonempty)
    (one : fraction U (ball A i (3 * eta γ)) + fraction V (ball A i (3 * eta γ))
      ≤ 1 - γ^2/2)
    (two : ∀ p, let S := ball A i (3 * eta γ) ∪ ball A p (2 * eta γ)
      fraction U S + fraction V S ≤ 2 - γ^2) :
    delta γ * U.card * V.card ≤ partnerCount A γ i U V := by
  let S := ball A i (3 * eta γ)
  let P := U \ S
  let Q := V \ S
  let a := γ^2/4
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) (by norm_num)
  have hP : a * U.card ≤ P.card := by
    dsimp [P]
    rw [outside hU]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    change fraction U S + fraction V S ≤ 1 - γ^2/2 at one
    dsimp [a]
    linarith only [one,fraction_nonneg V S,sq_nonneg γ]
  have hQ : 2 * a * V.card ≤ Q.card := by
    dsimp [Q]
    rw [outside hV]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    change fraction U S + fraction V S ≤ 1 - γ^2/2 at one
    dsimp [a]
    linarith only [one,fraction_nonneg U S]
  have hp : 0 ≤ a * V.card := mul_nonneg ha (Nat.cast_nonneg _)
  have hbase : delta γ * U.card * V.card ≤ a * U.card * (a * V.card) := by
    have he : delta γ ≤ a * a := by
      dsimp [delta,a]
      linarith only [sq_nonneg (γ^2)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans (by apply le_of_eq; ring)
  refine hbase.trans ?_
  by_cases all : ∀ p ∈ P, a * V.card ≤ (neighbors A γ Q p).card
  · calc
      _ ≤ (P.card : ℝ) * (a * V.card) := mul_le_mul_of_nonneg_right hP hp
      _ = ∑ _p ∈ P, a * V.card := by simp
      _ ≤ ∑ p ∈ P, ((neighbors A γ Q p).card : ℝ) := sum_le_sum all
      _ = _ := by rw [← Nat.cast_sum]; rfl
  push Not at all
  obtain ⟨p,_,hpoor⟩ := all
  let T := S ∪ ball A p (2 * eta γ)
  let N := neighbors A γ Q p
  have hnear : a * V.card ≤ ((Q \ N).card : ℝ) := by
    have he : (Q \ N).card + N.card = Q.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have he' : ((Q \ N).card : ℝ) + (N.card : ℝ) = Q.card := by exact_mod_cast he
    change (N.card : ℝ) < a * V.card at hpoor
    linarith only [hQ,he',hpoor]
  have hout : V \ T ⊆ N := by
    intro y hy
    simp only [T,mem_sdiff,mem_union,not_or,mem_ball,not_le] at hy
    have e : 0 ≤ eta γ := div_nonneg (sq_nonneg _) (by norm_num)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy.1,hy.2.1⟩,by linarith only [hy.2.2,e]⟩
  have hsmall : 1 - fraction V T < a := by
    have hv : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr hV
    apply lt_of_mul_lt_mul_right _ hv.le
    rw [← outside hV]
    exact lt_of_le_of_lt (by exact_mod_cast card_le_card hout : ((V \ T).card : ℝ) ≤ N.card) hpoor
  have hfar : a * U.card ≤ ((U \ T).card : ℝ) := by
    rw [outside hU]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have e : fraction U T + fraction V T ≤ 2 - γ^2 := two p
    dsimp [a] at hsmall ⊢
    linarith only [e,hsmall,sq_nonneg γ]
  exact (mul_le_mul hfar hnear hp (Nat.cast_nonneg _)).trans (separated_rectangle p)

end BrualdiShen.Separation
