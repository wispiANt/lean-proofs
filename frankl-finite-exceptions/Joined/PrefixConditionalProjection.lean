module

public import Joined.CentralPairDisintegration
public import Joined.CutoffInsertionProjection

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A uniform finite pushforward disintegrates any integrable test
through conditional expectations on the image fibres. -/
theorem uniform_fiber_conditional_mean {Ω X : Type*} [DecidableEq X]
    (S : Finset Ω) (T : Finset X) (π : Ω → X)
    (hMap : ∀ o ∈ S, π o ∈ T)
    (hLaw : ∀ F : X → ℝ, (𝔼 o ∈ S, F (π o)) = 𝔼 X' ∈ T, F X')
    (F : Ω → ℝ) :
    (𝔼 o ∈ S, F o) = 𝔼 x ∈ T, 𝔼 o ∈ S.filter (fun o => π o = x), F o := by
  classical
  have hProb (x : X) (hx : x ∈ T) :
      ((S.filter (fun o => π o = x)).card : ℝ)/S.card = 1/(T.card : ℝ) := by
    have H := hLaw (fun y => if y = x then 1 else 0)
    have he : (T.filter (fun y => y = x)) = {x} := by
      ext y
      simp only [mem_filter,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.symm ▸ hx,h⟩⟩
    simpa only [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,he,
      card_singleton,Nat.cast_one] using H
  simp only [expect_eq_sum_div_card]
  rw [← sum_fiberwise_of_maps_to hMap F,Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro x hx
  have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne'
  have hs : (S.card : ℝ) ≠ 0 := by
    intro hz
    have H := hProb x hx
    rw [hz,div_zero] at H
    exact (one_div_ne_zero ht) H.symm
  have hFibre : ((S.filter (fun o => π o = x)).card : ℝ) ≠ 0 := by
    intro hz
    have H := hProb x hx
    rw [hz,zero_div] at H
    exact (one_div_ne_zero ht) H.symm
  have H := hProb x hx
  field_simp at H ⊢
  rw [H]

/-- Averaging any function of the orders through their central row
is equivalent to averaging over its two independent uniform slices at the given prefix lengths. -/
theorem ordered_prefix_pair_conditioned_mean {n m : ℕ}
    (k l : ℕ) (hk : k ≤ n) (hl : l ≤ m) (F : (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) → ℝ) :
    (𝔼 o : (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)), F o) =
    𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l,
      𝔼 o ∈ univ.filter (fun o : (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) =>
        orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V), F o := by
  classical
  let p (o : (Equiv.Perm (Fin n) × Equiv.Perm (Fin m))) := (orderedPrefix o.1 k,orderedPrefix o.2 l)
  let T := slice n k ×ˢ slice m l
  have hMap (o : (Equiv.Perm (Fin n) × Equiv.Perm (Fin m))) (_ : o ∈ univ) : p o ∈ T :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o.1 hk⟩,
      mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o.2 hl⟩⟩
  have hLaw (G : Row n × Row m → ℝ) : (𝔼 o : (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)), G (p o)) = 𝔼 X ∈ T, G X := by
    rw [← univ_product_univ,show T = slice n k ×ˢ slice m l from rfl,
      expect_product,expect_product]
    calc
      _ = 𝔼 e : Equiv.Perm (Fin n), 𝔼 V ∈ slice m l, G (orderedPrefix e k,V) :=
        expect_congr rfl (fun e _ => uniform_order_prefix hl (fun V => G (orderedPrefix e k,V)))
      _ = _ := uniform_order_prefix hk (fun U => 𝔼 V ∈ slice m l, G (U,V))
  rw [uniform_fiber_conditional_mean univ T p hMap hLaw F,
    show T = slice n k ×ˢ slice m l from rfl,expect_product]
  simp only [p,Prod.mk.injEq]

/-- Averaging any function of the orders through their central row
is equivalent to averaging over its two independent uniform slices at the given prefix lengths. -/
theorem rank_row_conditioned_mean {a : Parameters} {b : Split a}
    (k l : ℕ) (hk : k ≤ b.m) (hl : l ≤ b.N) (F : ChainOrders b → ℝ) :
    (𝔼 o : ChainOrders b, F o) =
    𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l,
      𝔼 o ∈ univ.filter (fun o : ChainOrders b =>
        orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V), F o := by
  exact ordered_prefix_pair_conditioned_mean k l hk hl F

/-- Averaging any function of the orders through their central row
is equivalent to averaging over its two independent uniform slices. -/
theorem central_row_conditioned_mean {a : Parameters} {b : Split a}
    (hk : b.K ≤ b.m) (hl : b.g ≤ b.N) (F : ChainOrders b → ℝ) :
    (𝔼 o : ChainOrders b, F o) =
    𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
      𝔼 o ∈ univ.filter (fun o : ChainOrders b =>
        orderedPrefix o.1 b.K = U ∧ orderedPrefix o.2 b.g = V), F o := by
  exact rank_row_conditioned_mean b.K b.g hk hl F

end WindowRanks
