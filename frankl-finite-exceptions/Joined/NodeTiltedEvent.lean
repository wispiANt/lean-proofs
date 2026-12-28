module

public import Joined.Tree.ProductSlotLikelihood

@[expose] public section

open LastTools
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeTiltBound {n : ℕ} (k j i : ℕ) (w : Fin n → ℝ) (X : ℝ) : Prop :=
  ∃ ε η osc B : ℝ, 0 < ε ∧ 0 ≤ η ∧ 0 ≤ osc ∧
    (∀ x, ε ≤ w x) ∧ (∀ x y, |w x - w y| ≤ osc) ∧
    i+1 ≤ k ∧ j+1 ≤ n-k ∧ n ≤ 3*(n-k) ∧ 2*i ≤ k ∧ 2*j ≤ n-k ∧
    (i:ℝ) ≤ η*k ∧ (j:ℝ) ≤ η*n ∧ (↑(2:ℕ):ℝ)*(↑(8:ℕ)*η/ε)*osc ≤ B ∧
    (1+Real.exp B+B)*((↑(2:ℕ):ℝ)*(↑(8:ℕ)*η/ε))^2 *
      ((k:ℝ)/(n+1-k:ℕ))*(∑ x, (w x-1)^2) ≤ X

open scoped Pointwise in
theorem node_tilted_event {m N k l j i j' i' : ℕ} (M U : Row m) (R V : Row N)
    (hM : M ∈ slice m (j+i)) (hU : U ∈ slice m k) (hi : (M ∩ U).card = i)
    (hR : R ∈ slice N (j'+i')) (hV : V ∈ slice N l) (hi' : (R ∩ V).card = i')
    (w : Fin m → ℝ) (v : Fin N → ℝ) (X Y : ℝ)
    (hx : NodeTiltBound k j i w X) (hy : NodeTiltBound l j' i' v Y)
    (E : RowPair m N → Prop) [DecidablePred E] :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • R, v y
    let p := 𝔼 Z ∈ productSlice m N k l, if E Z then (1:ℝ) else 0
    (𝔼 π, 𝔼 ρ, F π*G ρ*(if E (π • U,ρ • V) then (1:ℝ) else 0)) /
      ((𝔼 π, F π)*(𝔼 ρ, G ρ)) ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) := by
  have one {a k j i : ℕ} (w : Fin a → ℝ) (X : ℝ) (h : NodeTiltBound k j i w X) :
      (∀ x, 0 < w x) ∧
      let Q (T : Row a) := Real.exp (logCellLikelihood univ w j i T)
      (𝔼 T ∈ slice a k, (Q T/smean univ k Q-1)^2) ≤ Real.exp X-1 := by
    obtain ⟨e,η,d,B,he,hη,hd,hw,hwd,hi,hj,hs,hii,hjj,h₁,h₂,hb,hx⟩ := h
    simp only [Nat.cast_ofNat] at hb hx
    refine ⟨fun x => he.trans_le (hw x),?_⟩
    have h' := pool_likelihood_second_moment univ w k j i e η d B he hη hd
      (fun x _ => hw x) (fun x _ y _ => hwd x y) hi (by simpa using hj)
      (by simpa using hs) hii (by simpa using hjj) h₁ (by simpa using h₂) hb
    simp only [card_univ,Fintype.card_fin] at h'
    exact h'.trans (sub_le_sub (Real.exp_le_exp.mpr hx) le_rfl)
  exact actual_product_slot_event_bound M U R V hM hU hi hR hV hi' w v
    (one w X hx).1 (one v Y hy).1 E X Y (one w X hx).2 (one v Y hy).2

end Window.Pairs
