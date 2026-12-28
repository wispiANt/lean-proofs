module

public import Joined.DesignationScoreMgf
public import Joined.RootTail
public import Joined.RootTailAbsorption

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem designation_root_mean {Ω α β : Type*} [DecidableEq α] [DecidableEq β]
    (out : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ out, 0 ≤ p o) (hu : ∑ o ∈ out, p o = 1)
    (X : Ω → Finset α) (Y : Ω → Finset β) (M : Finset α) (N : Finset β)
    (n k m j : ℕ) (w c : α → ℝ) (v d : β → ℝ)
    (b L D r S ε : ℝ) (hb : 0 < b) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hr : 1 ≤ r) (hS : 0 < S) (he : 0 ≤ ε)
    (hx : DesignationData M n k w c b L D r S ε)
    (hy : DesignationData N m j v d b L D r S ε)
    (hX : DesignationLaw out p X M n k w) (hY : DesignationLaw out p Y N m j v)
    (P δ A : ℝ) (hP : 1 ≤ P) (hδ : 0 < δ) (hA : 0 ≤ A) (hAP : A ≤ P^2)
    (ht : 40 ≤ δ*P) (hlarge : 12 ≤ (δ/40)^3*P)
    (Q : Ω → ℤ) (z₀ U : ℤ) (hz : 0 < z₀) (hzU : z₀ ≤ U) (hU : (U:ℝ) ≤ r*A)
    (hclip : ∀ o ∈ out, Q o ≤ U)
    (hcert : ∀ o ∈ out, z₀ ≤ Q o → r*δ*P/10 ≤ (∑ x ∈ X o, c x) - ∑ y ∈ Y o, d y) :
    let E := Real.exp (2*L)
    let C := 8*E^2/b*(1+2)*2 + 2*(2:ℝ)^2*E^2
    C*D*(1+ε*S^2) ≤ δ*P/20 → (∑ o ∈ out, p o * (Q o:ℝ)) ≤ z₀ := by
  intro E C hcost
  let H := C*D*(1+ε*S^2)
  have h₁ := designation_score_mgf out p X M n k w c b L D r S ε 2 hb hL hD
    (by linarith) hS he (by norm_num) hx hX (2*1) (by norm_num)
  have h₂ := designation_score_mgf out p Y N m j v d b L D r S ε 2 hb hL hD
    (by linarith) hS he (by norm_num) hy hY (-(2*1)) (by norm_num)
  refine root_mean_of_designation_tails out p (fun o => ∑ x ∈ X o, c x)
    (fun o => ∑ y ∈ Y o, d y) Q z₀ U hp hu hclip 1 (r*δ*P/10) (r*H) (r*H)
    (by norm_num) h₁ h₂ hcert ?_ ?_
  · linarith [show (z₀:ℝ) ≤ U by exact_mod_cast hzU]
  rw [show (r*H+r*H)/2-1*(r*δ*P/10) = r*H-r*δ*P/10 by ring]
  refine le_trans ?_ (root_tail_absorption r P δ A H hr hP hδ hA hAP ht hlarge hcost)
  exact mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) < z₀ by exact_mod_cast hz])
    (Real.exp_pos _).le

end Window.Pairs
