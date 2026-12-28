module

public import Joined.NodeMergerLimit
public import Joined.NodePriceLimit
public import Joined.NodeScaleLimit

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_repaired_limit {ι : Type*} (f : Filter ι) (P S L M r B ν x : ι → ℝ)
    (q J : ℕ) (A C D θ R δ h T H : ℝ) (hq : 0 < q) (hJ : 4 ≤ J)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hθ : 0 < θ) (hδ : 0 < δ)
    (hh : 2 < h) (hu : h < 256/127) (ht : 0 ≤ T) (hH : 0 ≤ H)
    (hp : Tendsto P f atTop) (hr : Tendsto r f atTop) (hs : Tendsto (fun i => S i/P i) f (𝓝 0))
    (K₀ : ℝ)
    (hdata : ∀ᶠ i in f, 0 ≤ L i ∧ L i ≤ P i^(11/10:ℝ) ∧ M i = 10*q*L i ∧
      0 ≤ ν i ∧ ν i ≤ C*P i^(-(196/100):ℝ) ∧ 1 ≤ B i ∧ 1 ≤ M i) :
    let a := A*q^2/δ^2
    let Z i := (J*r i/q)+1
    let e i := 16/P i^4+R^3*(6*(8*R^2+16*R*K₀)*(a*B i*Real.exp (100*(D+1)+1)*
      (Real.exp (-(Real.log (P i))/2))^θ) + 12*R*(a*B i)*Real.exp 1*(S i/P i) +
      2*L i*(2*(2*R*(2/P i^4)+1/P i^4)+2*R*ν i))
    (∀ᶠ i in f, 0 ≤ e i ∧
      let U := 96*(A*B i)*Real.exp (D+1)/(δ^2*(q:ℝ)^(J-3))+e i
      let V := (92/3 : ℝ)*((2*M i)^(h-1)*((q:ℝ)^3*U))^(2/h)/q
      x i ≤ Z i/r i + 5*U + H/P i^2*(5*V + T*(S i^2 + P i^2/r i))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, x i ≤ (J:ℝ)/q +
      480*A*Real.exp (D+1)*B i/(δ^2*(q:ℝ)^(J-3)) + ε*B i := by
  intro a Z e hx ε hε
  have hq' : (0:ℝ) < q := by positivity
  obtain ⟨hl,hv,hm⟩ := node_scale_limit f P L M ν q C hq' hc hp (by
    filter_upwards [hdata] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1⟩)
  have he := node_price_limit f P S L (fun i => a*B i) B ν a K₀ θ D R hθ hp hs hl hv
    (hdata.mono fun i hi => ⟨hi.2.2.2.2.2.1,rfl⟩)
  let c := 96*A*Real.exp (D+1)/(δ^2*(q:ℝ)^(J-3))
  have h := node_merger_limit f P M S r B e Z x h c q J H T hh hu (by unfold c;positivity)
    hq' ht hH hs hr hm he (by
      filter_upwards [hdata,hx,hp.eventually (eventually_gt_atTop 0)] with i hi hxi hp'
      refine ⟨hi.2.2.2.2.2.2,hi.2.2.2.2.2.1,hp',hxi.1,le_rfl,?_⟩
      dsimp only
      rw [show c*B i = 96*(A*B i)*Real.exp (D+1)/(δ^2*(q:ℝ)^(J-3)) by unfold c;ring]
      exact hxi.2) ε hε
  filter_upwards [h] with i hi
  apply hi.trans_eq
  unfold c
  ring

end Window.Pairs
