module

public import Joined.NodeLeafBound
public import Joined.NodeRepairedLimit

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 4000000

open Filter Topology in
theorem node_error_limit {ι : Type*} (f : Filter ι) (P S B : ι → ℝ) (r : ι → ℕ)
    (q J : ℕ) (A C D θ R δ h T K₀ : ℝ) (hq : 0 < q) (hJ : 4 ≤ J)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hθ : 0 < θ) (hr₀ : 0 ≤ R) (hδ : 0 < δ)
    (hh : 2 < h) (hu : h < 256/127) (ht : 1 ≤ T) (hk : 0 ≤ K₀)
    (hp : Tendsto P f atTop) (hr : Tendsto r f atTop) (hs : Tendsto (fun i => S i/P i) f (𝓝 0))
    (hdata : ∀ᶠ i in f, 1 ≤ B i ∧ 1 ≤ S i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f,
      let L := ⌊P i^(11/10:ℝ)⌋₊
      let M := 10*q*L
      let X := C*P i^(-(196/100):ℝ)
      let a := A*q^2/δ^2*B i
      let e := 16/P i^4+R^3*(6*(8*R^2+16*R*K₀)*(a*Real.exp (100*(D+1)+1)*
        (Real.exp (-(Real.log (P i))/2))^θ) + 12*R*a*Real.exp 1*(S i/P i) +
        2*L*(2*(2*R*(2/P i^4)+1/P i^4)+2*R*(X+X)))
      let U := 96*(A*B i)*Real.exp (D+1)/(δ^2*(q:ℝ)^(J-3))+e
      let V := (92/3 : ℝ)*((2*(M:ℝ))^(h-1)*((q:ℝ)^3*U))^(2/h)/q
      let C₁ := 130*completedMergerMeanError 2300000 h
      (↑(J*r i/q+1:ℕ):ℝ)/r i + 5*U +
        C₁/P i^2 * (8*2^(q+2)) * (5*V + (4*(1+1/260)*T)*(S i^2 + P i^2/r i))
        ≤ (J:ℝ)/q+480*A*Real.exp (D+1)*B i/(δ^2*(q:ℝ)^(J-3))+ε*B i := by
  let L i := ⌊P i^(11/10:ℝ)⌋₊
  let M i := 10*q*L i
  let X i := C*P i^(-(196/100):ℝ)
  let a i := A*q^2/δ^2*B i
  let e i := 16/P i^4+R^3*(6*(8*R^2+16*R*K₀)*(a i*Real.exp (100*(D+1)+1)*
        (Real.exp (-(Real.log (P i))/2))^θ) + 12*R*a i*Real.exp 1*(S i/P i) +
        2*(L i:ℝ)*(2*(2*R*(2/P i^4)+1/P i^4)+2*R*(X i+X i)))
  let U i := 96*(A*B i)*Real.exp (D+1)/(δ^2*(q:ℝ)^(J-3))+e i
  let V i := (92/3 : ℝ)*((2*(M i:ℝ))^(h-1)*((q:ℝ)^3*U i))^(2/h)/q
  let C₁ := 130*completedMergerMeanError 2300000 h
  let x i := (↑(J*r i/q+1:ℕ):ℝ)/r i + 5*U i +
        C₁/P i^2 * (8*2^(q+2)) * (5*V i + (4*(1+1/260)*T)*(S i^2 + P i^2/r i))
  have hc₁ : 0 ≤ C₁ := by unfold C₁ completedMergerMeanError; positivity
  have hr' : Tendsto (fun i => (r i:ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp hr
  refine node_repaired_limit f P S (fun i => L i) (fun i => M i) (fun i => r i) B
    (fun i => X i+X i) x q J A (2*C) D θ R δ h (4*(1+1/260)*T) (C₁*(8*2^(q+2)))
    hq hJ ha (by positivity) hθ hδ hh hu (by positivity) (by positivity) hp hr' hs K₀ ?_ ?_
  · filter_upwards [hp.eventually (eventually_ge_atTop 1),hdata] with i hi hd
    have hl : 1 ≤ L i := Nat.le_floor (by simpa using Real.one_le_rpow hi (by norm_num : (0:ℝ) ≤ 11/10))
    refine ⟨by positivity,Nat.floor_le (by positivity),?_,by unfold X;positivity,?_,hd.1,?_⟩
    · simp [M]
    · unfold X; exact le_of_eq (by ring)
    · exact_mod_cast (show 1 ≤ M i by unfold M; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  · filter_upwards [hp.eventually (eventually_ge_atTop 1),hdata] with i hi hd
    obtain ⟨hb,hs'⟩ := hd
    refine ⟨show 0 ≤ e i by unfold e a X;positivity,?_⟩
    change x i ≤ _ + 5*U i + _ * (5*V i + _)
    unfold x
    rw [show C₁/P i^2*(8*2^(q+2)) = C₁*(8*2^(q+2))/P i^2 by ring]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    refine add_le_add ?_ le_rfl
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (J*r i) q

end Window.Pairs
