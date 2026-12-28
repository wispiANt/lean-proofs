module

public import Joined.NodeMergerBound

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_merger_limit {ι : Type*} (f : Filter ι) (P M S r B e z x : ι → ℝ)
    (h A q J C T : ℝ) (hh : 2 < h) (hu : h < 256/127) (ha : 0 ≤ A)
    (hq : 0 < q) (ht : 0 ≤ T) (hc : 0 ≤ C)
    (hs : Tendsto (fun i => S i/P i) f (𝓝 0)) (hr : Tendsto r f atTop)
    (hm : Tendsto (fun i => (2*M i)^(3/2:ℝ)/P i^2) f (𝓝 0))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, |e i| ≤ ε*|B i|)
    (hdata : ∀ᶠ i in f, 1 ≤ M i ∧ 1 ≤ B i ∧ 0 < P i ∧ 0 ≤ e i ∧ z i ≤ J*r i/q+1 ∧
      let D := A*B i+e i
      let V := (92/3 : ℝ)*((2*M i)^(h-1)*(q^3*D))^(2/h)/q
      x i ≤ z i/r i + 5*D + C/P i^2*(5*V + T*(S i^2 + P i^2/r i))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, x i ≤ J/q + 5*A*B i + ε*B i := by
  intro ε hε
  let W := 5*(92/3:ℝ)*(1+q^3*(A+1))/q
  have hr' : Tendsto (fun i => 1/r i) f (𝓝 0) := tendsto_const_nhds.div_atTop hr
  have h₁ : Tendsto (fun i => 1/r i+C*(W*((2*M i)^(3/2:ℝ)/P i^2)+
      T*((S i/P i)^2+1/r i))) f (𝓝 0) := by
    simpa using hr'.add (((hm.const_mul W).add (((hs.pow 2).add hr').const_mul T)).const_mul C)
  filter_upwards [hdata,hr.eventually (eventually_gt_atTop 0),he 1 one_pos,
    he (ε/10) (by positivity),h₁.eventually (gt_mem_nhds (by positivity : 0 < ε/2))]
    with i hi hi' h₂ h₃ h₄
  obtain ⟨hm',hb,hp,he',hz,hx⟩ := hi
  have hb' : 0 ≤ B i := by linarith
  rw [abs_of_nonneg he',abs_of_nonneg hb',one_mul] at h₂
  rw [abs_of_nonneg he',abs_of_nonneg hb'] at h₃
  have hx' := node_merger_bound h (M i) (B i) (e i) A q (P i) (S i) (r i) T C (z i) J
    (x i) hh hu hm' hb ha hq hp hi' ht hc hz he' h₂ hx
  change 1/r i+C*(W*((2*M i)^(3/2:ℝ)/P i^2)+T*((S i/P i)^2+1/r i)) < ε/2 at h₄
  unfold W at h₄
  linarith only [hx',h₃,mul_le_mul_of_nonneg_right h₄.le hb']

end Window.Pairs
