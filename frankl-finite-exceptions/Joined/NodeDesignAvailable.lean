module

public import Joined.NodeDesignTemplate
public import Joined.Short.Eventually

@[expose] public section

open WindowShort
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter in
theorem node_design_available {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : ℕ} (hq : 12000 < q) :
    ∀ᶠ i in atTop,
    let a := s.params i
    let b := Split.pure a (K i)
    let z := 12*a.r/q+1
    let u := a.r*b.g-b.N-z
    z ≤ a.t ∧ b.N+u+z = a.r*b.g ∧ (u:ℤ) = a.u+a.t-z ∧
    ∃ (A : Row b.m) (label : Fin u ↪ Fin b.N), A.card+z = a.t ∧
      ∀ e f : ℕ, e ≤ a.t-z → f ≤ u →
      ∃ (M : Row b.m) (T : Row b.N), M ⊆ A ∧ M.card = e ∧ T ⊆ univ.map label ∧ T.card = f ∧
        T = (univ.filter fun j : Fin u => j.val < T.card).map label := by
  filter_upwards [hLoc.1,location_fractions hs hCase hLoc] with i hi hf
  intro a b z u
  obtain ⟨hval,ht,hu,_⟩ := hs.1 i
  have hr : 0 < a.r := lt_of_lt_of_le (by decide : 0 < 3) hval.1
  have hn : b.m < a.n := hi.2
  have hN : 0 < b.N := Nat.sub_pos_of_lt hn
  have hN' : (0:ℝ) < b.N := by exact_mod_cast hN
  have hr' : (0:ℝ) < a.r := by exact_mod_cast hr
  have h2 := (div_le_div_iff₀ hN' hr').mp hf.2.2.2.2.2.2
  have hrg : a.r*b.g ≤ 2*b.N := by rw [mul_comm];exact_mod_cast h2
  have hsum : b.N+a.t+a.r*b.K = a.n := by
    rw [Nat.add_assoc]
    exact Nat.sub_add_cancel hn.le
  have hprod : a.r*b.g+a.r*b.K = a.r*a.d := by
    rw [← Nat.mul_add,show b.g+b.K = a.d from Nat.sub_add_cancel hi.1]
  have hu' : (0:ℤ) ≤ (a.r:ℤ)*a.d-a.n := hu
  have hnn : a.n ≤ a.r*a.d := by exact_mod_cast sub_nonneg.mp hu'
  have ht' : a.t ≤ b.m := Nat.le_add_right _ _
  obtain ⟨hz,he,ha⟩ := node_design_template hr hq ht ht' (by omega : b.N+a.t ≤ a.r*b.g) hrg
  refine ⟨hz,he,?_,ha⟩
  change (u:ℤ) = (a.r:ℤ)*a.d-a.n+a.t-z
  rw [← Nat.cast_mul]
  change b.N+u+z = a.r*b.g at he
  omega

end Window.Pairs
