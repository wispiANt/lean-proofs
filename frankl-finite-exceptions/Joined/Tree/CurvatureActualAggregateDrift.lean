module

public import Joined.Tree.CurvatureActualWeightBridge

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

set_option maxHeartbeats 800000 in
/-- The aggregate weight under the two actual orders can be
transported between nested positions, with the drift and quadratic
remainder from the two central label cells. -/
theorem curvature_actual_aggregate_drift {m N k l d : ℕ}
    (A B : Row m) (C D : Row N) (hA : A ∈ slice m k) (hC : C ∈ slice N l)
    (hB : A ⊆ B) (hD : D ⊆ C) (hdI : (B \ A).card = d) (hdO : (C \ D).card = d)
    (c : Fin m → ℝ) (e : Fin N → ℝ) (W : Row m → Row N → ℝ)
    (h h' : ℝ → ℝ) (L F v s : ℝ) (hL : 0 ≤ L) (hF : 0 ≤ F) :
    let S := slice m k ×ˢ slice N l
    let Z (U : Row m) (V : Row N) := (∑ x ∈ U,c x)+(∑ y ∈ V,e y)
    (∀ o ∈ S, |W o.1 o.2| ≤ 1) →
    (∀ o ∈ S, |h' (Z o.1 o.2)| ≤ L) →
    (∀ o ∈ S, ∀ x : ℝ, |h (Z o.1 o.2+x)-h (Z o.1 o.2)-h' (Z o.1 o.2)*x| ≤ F*x^2) →
    (𝔼 o ∈ S, ((𝔼 x ∈ o.1ᶜ, (c x)^2)+(𝔼 y ∈ o.2, (e y)^2))) ≤ v →
    (𝔼 o ∈ S, ((𝔼 x ∈ o.1ᶜ, c x)^2+(𝔼 y ∈ o.2, e y)^2)) ≤ s →
    |𝔼 p : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)), W (p.1 • A) (p.2 • C)*
      (h (Z (p.1 • B) (p.2 • D))-h (Z (p.1 • A) (p.2 • C)))| ≤
      L*(d : ℝ)*Real.sqrt (2*s)+2*F*((d : ℝ)*v+(d : ℝ)^2*s) := by
  intro S Z hW hLip hTaylor hv hs
  have hd₁ : d ≤ m-k := by
    rw [← hdI,← (mem_powersetCard.mp hA).2,card_sdiff_of_subset hB]
    have h := card_le_univ B
    simp only [Fintype.card_fin] at h
    omega
  have hd₂ : d ≤ l := by
    rw [← hdO,← (mem_powersetCard.mp hC).2]
    exact card_le_card sdiff_subset
  have hU (o : Row m × Row N) (ho : o ∈ S) : d ≤ o.1ᶜ.card := by
    rw [card_compl,(mem_powersetCard.mp (mem_product.mp ho).1).2,Fintype.card_fin]
    exact hd₁
  have hV (o : Row m × Row N) (ho : o ∈ S) : d ≤ o.2.card := by
    rwa [(mem_powersetCard.mp (mem_product.mp ho).2).2]
  rw [curvature_actual_frame_bridge A B C D hA hC hB hD hdI hdO
    (fun U V X Y => W U V*(h (Z X Y)-h (Z U V))),← expect_product']
  have he := curvature_endpoint_weight_shift S (fun o => o.1ᶜ) (fun o => o.2) d hU hV c e
    (fun o => Z o.1 o.2) (fun o => W o.1 o.2) h h' L F v s hL hF hW hLip hTaylor hv hs
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun o ho => ?_))) he
  have heq (X : Row m) (hX : X ∈ o.1ᶜ.powersetCard d) (Y : Row N) (hY : Y ∈ o.2.powersetCard d) :
      Z (o.1∪X) (o.2 \ Y) = Z o.1 o.2+(∑ x ∈ X,c x)-(∑ y ∈ Y,e y) := by
    have hdis : Disjoint o.1 X := disjoint_compl_right.mono_right (mem_powersetCard.mp hX).1
    have h := sum_sdiff (mem_powersetCard.mp hY).1 (f := e)
    dsimp only [Z]
    rw [sum_union hdis]
    linarith only [h]
  rw [mul_expect]
  refine expect_congr rfl fun X hX => ?_
  rw [mul_expect]
  exact expect_congr rfl fun Y hY => by rw [heq X hX Y hY]

end WindowTree
