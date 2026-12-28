module

public import Joined.DesignationLawExp
public import Joined.DesignationScoreBudget

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem designation_score_mgf {Ω α : Type*} [DecidableEq α] (out : Finset Ω) (p : Ω → ℝ)
    (X : Ω → Finset α) (M : Finset α) (n k : ℕ) (w z : α → ℝ)
    (b L D r S ε R : ℝ) (hb : 0 < b) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hS : 0 < S) (he : 0 ≤ ε) (hR : 0 ≤ R)
    (hd : DesignationData M n k w z b L D r S ε)
    (hlaw : DesignationLaw out p X M n k w) (s : ℝ) (hs : |s| ≤ R) :
    let E := Real.exp (R*L)
    let C := 8*E^2/b*(1+R)*R + 2*R^2*E^2
    (∑ o ∈ out, p o * Real.exp (s * ∑ x ∈ X o, z x)) ≤ Real.exp (r*(C*D*(1+ε*S^2))) := by
  intro E C
  obtain ⟨hv,hy⟩ := designation_score_budget M n k w z b L D r S ε hD hr hS he hd
  obtain ⟨hm,hd',hw,hz,hbound,_⟩ := hd
  rw [designation_law_exp out p X M n k w hlaw z s 0]
  simp only [mul_zero,Real.exp_zero,one_mul,sub_zero]
  refine (designation_uniform_mgf M n k hm hd' w z b R L (D*r*(1+ε*S^2)) hb hR hL
    (by positivity) hw hz hbound s hs hv hy).trans_eq ?_
  change Real.exp (C*(D*r*(1+ε*S^2))) = _
  congr 1
  ring

end Window.Pairs
