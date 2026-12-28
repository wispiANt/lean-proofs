module

public import Joined.Tree.DesignationOrders
public import Joined.Tree.PoolLikelihood
public import Joined.Tree.ProductLikelihoodTilt

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

/-- Weighting the actual slot permutation and then reading its pool
is exactly integration against the normalized two-cell likelihood. -/
theorem slot_likelihood_exact {n k j i : ℕ} (M P : Row n)
    (hM : M ∈ slice n (j+i)) (hP : P ∈ slice n k) (hocc : (M∩P).card = i)
    (w : Fin n → ℝ) (hw : ∀ x, 0 < w x) (f : Row n → ℝ) :
    let L (T : Row n) := Real.exp (logCellLikelihood univ w j i T)
    (𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M,w x)*f (π • P))/
      (𝔼 π : Equiv.Perm (Fin n), ∏ x ∈ π • M,w x) =
      𝔼 T ∈ slice n k, (L T/smean univ k L)*f T := by
  intro Q
  have hk := card_le_card (mem_powersetCard.mp hP).1
  rw [(mem_powersetCard.mp hP).2] at hk
  have hi := card_le_card (show M ∩ P ⊆ P from inter_subset_right)
  rw [hocc,(mem_powersetCard.mp hP).2] at hi
  have hj : j ≤ (univ : Row n).card-k := by
    have hc : (M\P).card = j := by
      rw [card_sdiff,inter_comm P M,hocc,(mem_powersetCard.mp hM).2,Nat.add_sub_cancel]
    have hh := card_le_card (show M\P ⊆ univ\P from sdiff_subset_sdiff_left P (subset_univ _))
    rwa [hc,card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hP).2] at hh
  rw [weighted_slot_design M P hM hP hocc w f]
  change (wmean univ w (j+i) (fun S => 𝔼 T ∈ ((univ : Row n).powersetCard k).filter
    (fun T => (S∩T).card=i), f T)) = _
  rw [weighted_pool_marginal univ w f k j i hk hj hi (fun x _ => hw x)]
  change (𝔼 T ∈ slice n k, Q T*f T)/smean univ k Q = _
  rw [expect_div]
  exact expect_congr rfl fun T _ => by ring

/-- With independent designation weights in the two parts, an actual
pool event uses the product of the two normalized likelihoods. -/
theorem product_slot_likelihood_exact
    {n m k l j i j' i' : ℕ} (M P : Row n) (N R : Row m)
    (hM : M ∈ slice n (j+i)) (hP : P ∈ slice n k) (hocc : (M∩P).card = i)
    (hN : N ∈ slice m (j'+i')) (hR : R ∈ slice m l) (hocc' : (N∩R).card = i')
    (w : Fin n → ℝ) (u : Fin m → ℝ) (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x)
    (f : Row n × Row m → ℝ) :
    let W (π : Equiv.Perm (Fin n)) := ∏ x ∈ π • M,w x
    let V (ρ : Equiv.Perm (Fin m)) := ∏ x ∈ ρ • N,u x
    let Q (X : Row n) := Real.exp (logCellLikelihood univ w j i X)
    let Z (Y : Row m) := Real.exp (logCellLikelihood univ u j' i' Y)
    (𝔼 π, 𝔼 ρ, W π*V ρ*f (π • P,ρ • R))/((𝔼 π, W π)*(𝔼 ρ, V ρ)) =
      (𝔼 XY ∈ (slice n k)×ˢ(slice m l),
        (Q XY.1/smean univ k Q)*(Z XY.2/smean univ l Z)*f XY) := by
  intro W V Q Z
  have h₂ (π : Equiv.Perm (Fin n)) :
      (𝔼 ρ, V ρ*f (π • P,ρ • R))/(𝔼 ρ, V ρ) =
        𝔼 Y ∈ slice m l, (Z Y/smean univ l Z)*f (π • P,Y) :=
    slot_likelihood_exact N R hN hR hocc' u hu (fun Y => f (π • P,Y))
  have he (π : Equiv.Perm (Fin n)) :
      (W π*(𝔼 ρ, V ρ*f (π • P,ρ • R)))/(𝔼 ρ, V ρ) =
        W π*(𝔼 Y ∈ slice m l, (Z Y/smean univ l Z)*f (π • P,Y)) := by
    rw [mul_div_assoc,h₂]
  calc
    _ = (𝔼 π, (W π*(𝔼 ρ, V ρ*f (π • P,ρ • R)))/(𝔼 ρ, V ρ))/(𝔼 π, W π) := by
      simp only [mul_assoc,← mul_expect,← expect_div]
      rw [div_div,mul_comm (𝔼 ρ, V ρ)]
    _ = (𝔼 π, W π*(𝔼 Y ∈ slice m l, (Z Y/smean univ l Z)*f (π • P,Y)))/(𝔼 π, W π) := by
      simp only [he]
    _ = (𝔼 X ∈ slice n k, (Q X/smean univ k Q)*
        (𝔼 Y ∈ slice m l, (Z Y/smean univ l Z)*f (X,Y))) :=
      slot_likelihood_exact M P hM hP hocc w hw
        (fun X => 𝔼 Y ∈ slice m l, (Z Y/smean univ l Z)*f (X,Y))
    _ = _ := by rw [expect_product]; simp only [mul_assoc,← mul_expect]

private theorem slot_likelihood_normalized {n k j i : ℕ} (M P : Row n)
    (hM : M ∈ slice n (j+i)) (hP : P ∈ slice n k) (hocc : (M∩P).card = i)
    (w : Fin n → ℝ) (hw : ∀ x, 0 < w x) :
    let Q (T : Row n) := Real.exp (logCellLikelihood univ w j i T)
    (𝔼 T ∈ slice n k, Q T/smean univ k Q) = 1 := by
  intro Q
  have h₀ : 0 < (𝔼 π : Equiv.Perm (Fin n), ∏ x ∈ π • M,w x) := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun _ _ => prod_pos fun x _ => hw x) univ_nonempty) (by positivity)
  have h := slot_likelihood_exact M P hM hP hocc w hw (fun _ => 1)
  simp only [mul_one,div_self h₀.ne'] at h
  simpa only [mul_one] using h.symm

/-- Read two parts under independent marked designations. The local
likelihood budgets add in the exponential branch-failure bound. -/
theorem actual_product_slot_event_bound
    {n m k l j i j' i' : ℕ} (M P : Row n) (N R : Row m)
    (hM : M ∈ slice n (j+i)) (hP : P ∈ slice n k) (hocc : (M∩P).card = i)
    (hN : N ∈ slice m (j'+i')) (hR : R ∈ slice m l) (hocc' : (N∩R).card = i')
    (w : Fin n → ℝ) (u : Fin m → ℝ) (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x)
    (E : Row n × Row m → Prop) [DecidablePred E] (X Y : ℝ)
    (hX : let Q (T : Row n) := Real.exp (logCellLikelihood univ w j i T)
      (𝔼 T ∈ slice n k, (Q T/smean univ k Q-1)^2) ≤ Real.exp X-1)
    (hY : let Z (T : Row m) := Real.exp (logCellLikelihood univ u j' i' T)
      (𝔼 T ∈ slice m l, (Z T/smean univ l Z-1)^2) ≤ Real.exp Y-1) :
    let W (π : Equiv.Perm (Fin n)) := ∏ x ∈ π • M,w x
    let V (ρ : Equiv.Perm (Fin m)) := ∏ x ∈ ρ • N,u x
    let p := 𝔼 XY ∈ (slice n k)×ˢ(slice m l), if E XY then (1 : ℝ) else 0
    (𝔼 π, 𝔼 ρ, W π*V ρ*(if E (π • P,ρ • R) then (1 : ℝ) else 0))/
      ((𝔼 π, W π)*(𝔼 ρ, V ρ)) ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) := by
  intro W V p
  rw [product_slot_likelihood_exact M P N R hM hP hocc hN hR hocc' w u hw hu
    (fun T => if E T then (1 : ℝ) else 0)]
  let Q (T : Row n) := Real.exp (logCellLikelihood univ w j i T)
  let Z (T : Row m) := Real.exp (logCellLikelihood univ u j' i' T)
  let f (T : Row n) := Q T/smean univ k Q
  let g (T : Row m) := Z T/smean univ l Z
  let A := 𝔼 T ∈ slice n k, (f T-1)^2
  let B := 𝔼 T ∈ slice m l, (g T-1)^2
  have hA : 0 ≤ A := expect_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := expect_nonneg (fun _ _ => sq_nonneg _)
  have hf := slot_likelihood_normalized M P hM hP hocc w hw
  have hg := slot_likelihood_normalized N R hN hR hocc' u hu
  have hbound := product_likelihood_event_bound (slice n k) (slice m l) ⟨P,hP⟩ ⟨R,hR⟩ f g hf hg E
  change (𝔼 XY ∈ (slice n k)×ˢ(slice m l), f XY.1*g XY.2*(if E XY then (1 : ℝ) else 0)) ≤ _
  refine hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)))
  rw [Real.exp_add]
  apply sub_le_sub_right
  have hX' : 1+A ≤ Real.exp X := by change A ≤ Real.exp X-1 at hX; linarith
  have hY' : 1+B ≤ Real.exp Y := by change B ≤ Real.exp Y-1 at hY; linarith
  exact mul_le_mul hX' hY' (by positivity) (Real.exp_nonneg _)

end WindowTree
