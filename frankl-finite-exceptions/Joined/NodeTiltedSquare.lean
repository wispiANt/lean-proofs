module

public import Joined.NodeTiltedEvent

@[expose] public section

open LastTools
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 220000

private theorem slot_sq_normal {α : Type} (S : Finset α) (hS : S.Nonempty) (u : α → ℝ) (t : ℝ)
      (hu : (𝔼 x ∈ S, u x) = 1) (ht : (𝔼 x ∈ S, (u x-1)^2) ≤ Real.exp t-1) :
      (𝔼 x ∈ S, u x^2) ≤ Real.exp t := by
    have he (x : α) : (u x-1)^2 = u x^2-2*u x+1 := by ring
    simp only [he,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hS,hu] at ht
    linarith only [ht]

private theorem product_square_estimate {α β : Type*} (S : Finset α) (T : Finset β)
    (a : α → ℝ) (b : β → ℝ) (f : α × β → ℝ) (X Y : ℝ)
    (ha : (𝔼 x ∈ S, a x^2) ≤ Real.exp X) (hb : (𝔼 y ∈ T, b y^2) ≤ Real.exp Y) :
    (𝔼 p ∈ S ×ˢ T, a p.1*b p.2*f p) ≤ Real.exp (X+Y)+(𝔼 p ∈ S ×ˢ T, (f p)^2) := by
  calc
    _ ≤ 𝔼 p ∈ S ×ˢ T, ((a p.1*b p.2)^2+(f p)^2) := by
      exact expect_le_expect fun p _ => by linarith only [sq_nonneg (a p.1*b p.2-f p),sq_nonneg (f p),sq_nonneg (a p.1*b p.2)]
    _ ≤ _ := by
      rw [expect_add_distrib,Real.exp_add]
      refine add_le_add ?_ le_rfl
      simp only [mul_pow,expect_product,← mul_expect,← expect_mul]
      exact mul_le_mul ha hb (expect_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le

open scoped Pointwise in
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
open scoped Pointwise in
theorem node_tilted_square {m N k l j i j' i' : ℕ} (M U : Row m) (R V : Row N)
    (hM : M ∈ slice m (j+i)) (hU : U ∈ slice m k) (hi : (M ∩ U).card = i)
    (hR : R ∈ slice N (j'+i')) (hV : V ∈ slice N l) (hi' : (R ∩ V).card = i')
    (w : Fin m → ℝ) (v : Fin N → ℝ) (X Y : ℝ)
    (hx : NodeTiltBound k j i w X) (hy : NodeTiltBound l j' i' v Y)
    (f : RowPair m N → ℝ) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • R, v y
    (𝔼 π, 𝔼 ρ, F π*G ρ*f (π • U,ρ • V)) /
      ((𝔼 π, F π)*(𝔼 ρ, G ρ)) ≤ Real.exp (X+Y) + 𝔼 Z ∈ productSlice m N k l, (f Z)^2 := by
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
  dsimp only
  have h₁ := one w X hx
  have h₂ := one v Y hy
  have hh := product_slot_likelihood_exact M U R V hM hU hi hR hV hi' w v h₁.1 h₂.1 f
  dsimp only at hh
  refine hh.le.trans ?_
  let Q (T : Row m) := Real.exp (logCellLikelihood univ w j i T)
  let Z (T : Row N) := Real.exp (logCellLikelihood univ v j' i' T)
  let a (T : Row m) := Q T/smean univ k Q
  let b (T : Row N) := Z T/smean univ l Z
  have ha := slot_sq_normal (slice m k) ⟨U,hU⟩ a X (slot_likelihood_normalized M U hM hU hi w h₁.1) h₁.2
  have hb := slot_sq_normal (slice N l) ⟨V,hV⟩ b Y (slot_likelihood_normalized R V hR hV hi' v h₂.1) h₂.2

  have goal := product_square_estimate (slice m k) (slice N l) a b f X Y ha hb
  unfold productSlice
  unfold a b Q Z at goal
  exact goal

end Window.Pairs
