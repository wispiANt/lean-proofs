module

public import Joined.FrozenRankTestNest
public import Joined.Last.LevelsD
public import Joined.UniformPrefix

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem filter_expect_by_indicators {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) :
    (𝔼 x ∈ S.filter P, f x) =
    (𝔼 x ∈ S, if P x then f x else 0)/(𝔼 x ∈ S, if P x then (1 : ℝ) else 0) := by
  simp only [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases hS : (S.card : ℝ) = 0
  · simp [show S = ∅ by exact card_eq_zero.mp (by exact_mod_cast hS)]
  · rw [div_div_div_cancel_right₀ hS]

/-- Uniform pushforward remains uniform after filtering by a property
of the image. -/
theorem uniform_expect_filter_map {α β : Type*} (S : Finset α) (T : Finset β)
    (g : α → β) (h : ∀ f : β → ℝ, (𝔼 x ∈ S, f (g x)) = 𝔼 y ∈ T, f y)
    (P : β → Prop) [DecidablePred P] (f : β → ℝ) :
    (𝔼 x ∈ S.filter (fun x => P (g x)), f (g x)) = 𝔼 y ∈ T.filter P, f y := by
  rw [filter_expect_by_indicators,filter_expect_by_indicators,
    h (fun y => if P y then f y else 0),h (fun y => if P y then 1 else 0)]

/-- Two uniform orders conditioned on disjoint prefixes give the
sequential disjoint sampling law in a single part. -/
theorem disjoint_order_prefix_law {n k l : ℕ} (hkl : k+l ≤ n) (f : Row n → Row n → ℝ) :
    (𝔼 o ∈ (univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
      (fun o => Disjoint (orderedPrefix o.1 k) (orderedPrefix o.2 l)),
      f (orderedPrefix o.1 k) (orderedPrefix o.2 l)) =
    𝔼 U ∈ slice n k, 𝔼 V ∈ Uᶜ.powersetCard l, f U V := by
  classical
  let S := slice n k
  let T := slice n l
  let g (o : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := (orderedPrefix o.1 k,orderedPrefix o.2 l)
  have hLaw (F : Row n × Row n → ℝ) : (𝔼 o, F (g o)) = 𝔼 p ∈ S ×ˢ T, F p := by
    rw [← univ_product_univ,expect_product,expect_product]
    simp only [g]
    calc
      _ = 𝔼 a : Equiv.Perm (Fin n), 𝔼 V ∈ T, F (orderedPrefix a k,V) :=
        expect_congr rfl (fun a _ => uniform_order_prefix (show l ≤ n by omega)
          (fun V => F (orderedPrefix a k,V)))
      _ = _ := uniform_order_prefix (show k ≤ n by omega) (fun U => 𝔼 V ∈ T, F (U,V))
  rw [uniform_expect_filter_map univ (S ×ˢ T) g hLaw (fun p => Disjoint p.1 p.2)
    (fun p => f p.1 p.2)]
  let q := (n-k).choose l
  have hq : 0 < q := Nat.choose_pos (by omega)
  have ht (U : Row n) : T.filter (fun V => Disjoint U V) = Uᶜ.powersetCard l := by
    ext V
    have hd : Disjoint U V ↔ V ⊆ Uᶜ := by
      constructor
      · exact fun h x hx => mem_compl.mpr (fun hU => disjoint_left.mp h hU hx)
      · exact disjoint_compl_right.mono_right
    simp [T,slice,hd,and_comm]
  have hc (U : Row n) (hU : U ∈ S) : (Uᶜ.powersetCard l).card = q := by
    rw [card_powersetCard,card_compl,Fintype.card_fin,(mem_powersetCard.mp hU).2]
  have hAverage (U : Row n) (hU : U ∈ S) :
      (𝔼 V ∈ T, if Disjoint U V then f U V else 0) =
      (q : ℝ)/(T.card : ℝ)*(𝔼 V ∈ Uᶜ.powersetCard l, f U V) := by
    rw [expect_eq_sum_div_card,← sum_filter,ht,expect_eq_sum_div_card,← hc U hU]
    have hp : ((Uᶜ.powersetCard l).card : ℝ) ≠ 0 := by rw [hc U hU]; exact_mod_cast hq.ne'
    field_simp
  have H := filter_expect_by_indicators (S ×ˢ T) (fun p => Disjoint p.1 p.2)
    (fun p => f p.1 p.2)
  rw [H,expect_product,expect_product,expect_congr rfl hAverage,← mul_expect]
  have hDen : (𝔼 U ∈ S, 𝔼 V ∈ T, if Disjoint U V then (1 : ℝ) else 0) =
      (q : ℝ)/(T.card : ℝ) := by
    have hConst (U : Row n) (hU : U ∈ S) :
        (𝔼 V ∈ T, if Disjoint U V then (1 : ℝ) else 0) = (q : ℝ)/(T.card : ℝ) := by
      rw [expect_eq_sum_div_card,← sum_filter,ht,sum_const,nsmul_eq_mul,mul_one,hc U hU]
    rw [expect_congr rfl hConst,expect_const (by
      apply powersetCard_nonempty.mpr
      simpa using (show k ≤ n by omega))]
  rw [hDen,mul_div_cancel_left₀]
  have hT : (T.card : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    apply card_ne_zero.mpr
    apply powersetCard_nonempty.mpr
    simpa using (show l ≤ n by omega)
  exact div_ne_zero (by exact_mod_cast hq.ne') hT

end WindowRanks
