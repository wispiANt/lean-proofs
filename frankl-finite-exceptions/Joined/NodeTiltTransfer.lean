module

public import Joined.NodeTiltedEvent

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_tilt_transfer {m N k l j i j' i' : ℕ} (M U : Row m) (R V : Row N)
    (hM : M ∈ slice m (j+i)) (hU : U ∈ slice m k) (hi : (M ∩ U).card = i)
    (hR : R ∈ slice N (j'+i')) (hV : V ∈ slice N l) (hi' : (R ∩ V).card = i')
    (w : Fin m → ℝ) (v : Fin N → ℝ) (X Y : ℝ)
    (hx : NodeTiltBound k j i w X) (hy : NodeTiltBound l j' i' v Y)
    (f : RowPair m N → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) (p : ℝ)
    (hp : (𝔼 Z ∈ productSlice m N k l, f Z) ≤ p) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • R, v y
    let a := (𝔼 π, 𝔼 ρ, F π*G ρ*f (π • U,ρ • V))/((𝔼 π, F π)*(𝔼 ρ, G ρ))
    a ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) ∧
      (p ≤ 1 → a ≤ 2*Real.sqrt p*Real.exp ((X+Y)/2)) := by
  intro F G a
  have h := node_tilted_event M U R V hM hU hi hR hV hi' w v X Y hx hy (fun x => f x = 1)
  have he (x : RowPair m N) : (if f x = 1 then (1:ℝ) else 0) = f x := by
    rcases hf x with hx|hx <;> simp [hx]
  dsimp only at h
  simp_rw [he] at h
  have hh : a ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) :=
    h.trans (add_le_add hp (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _)))
  refine ⟨hh,fun hp' => ?_⟩
  have hn : 0 ≤ p := le_trans (expect_nonneg (fun x _ => by
    rcases hf x with hx|hx <;> simp [hx])) hp
  have h₀ {n k j i : ℕ} {w : Fin n → ℝ} {Z : ℝ} (h : NodeTiltBound k j i w Z) : 0 ≤ Z := by
    obtain ⟨e,η,o,B,he,hη,ho,_,_,_,_,_,_,_,_,_,hb,hh⟩ := h
    have : 0 ≤ B := le_trans (by positivity) hb
    exact le_trans (by positivity) hh
  have h₁ : 1 ≤ Real.exp ((X+Y)/2) := Real.one_le_exp (by linarith [h₀ hx,h₀ hy])
  have h₂ : Real.sqrt (Real.exp (X+Y)-1) ≤ Real.exp ((X+Y)/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [pow_two,← Real.exp_add,add_halves]
    linarith
  have h₃ : p ≤ Real.sqrt p := by
    exact (Real.le_sqrt hn hn).mpr (by nlinarith)
  exact hh.trans (by nlinarith only [h₃,mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg p),
    mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg p)])

end Window.Pairs
