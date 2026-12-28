module

public import Joined.TripleMerger

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_uniform_cost (L T M η F G K : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (hM : 1 ≤ M)
    (hη : 0 < η) (hF : 0 ≤ F) (hG : 0 ≤ G) (hK : 0 ≤ K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (p₁ p₂ : ℝ≥0) (a N H₀ R P : ℝ),
    1 ≤ a → a ≤ 2 → 0 ≤ N → N ≤ M → 0 ≤ H₀ → H₀ ≤ M → N*H₀ ≤ M →
    p₁+(p₂:ℝ) ≤ T → 1 ≤ R → 1 ≤ P →
    let u₁ : ℝ × ℝ := (a-1,1)
    let v₁ : ℝ × ℝ := (-1,1)
    let energy (u : ℝ × ℝ) := 2*(u.1^2*(p₁:ℝ)+u.2^2*(p₂:ℝ))
    let m := (N*H₀)*(1+2*(((u₁.1-v₁.1)/2)^2*(p₁:ℝ)+((u₁.2-v₁.2)/2)^2*(p₂:ℝ)))
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let J := 8 * (m * (4*L)^2)^4 + 128 * (m*2)^4 * Q / η^4
    let C₀ (u : ℝ × ℝ) := 8*L*((N*H₀)*(1+energy u))/η + 4*((N*H₀)*energy u)*L^2 + 800*(N*H₀)/η^2
    let C₁ (u : ℝ × ℝ) := 10*L*((N*H₀)*(1+energy u))/η
    let H := C₀ u₁+C₁ u₁+C₀ v₁+C₁ v₁
    let m₀ := N*(1+2*((((a-1)-(-1))/2)^2*(p₁:ℝ)+(((0:ℝ)-0)/2)^2*(0:ℝ)))
    let J₀ := 8 * (m₀ * (4*L)^2)^4 + 128 * (m₀*2)^4 * Q / η^4
    (2*((1+R^2)*P*(G*(K/P))) +
        (64*R*(1+J)*P^2/P^2 + (C₀ u₁+C₁ u₁)*(64*R)^2*P^2/P^2 +
          2*H*(64*R)*P^2/P^2 + 2*H*(64*R)^2*P^3/(P^2*P)) +
        H₀*(128*R*(max 1 N)*(F*K+64*R*(1+J₀))*(P^2/P^2+(1/P)*P^2/P+P^3/(P^2*P)))) ≤
      W*R^2 := by
  let U := M*(1+2*T)
  let Q' := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
  let J' := 8 * (U * (4*L)^2)^4 + 128 * (U*2)^4 * Q' / η^4
  let C := 8*L*(M*(1+2*T))/η + 4*(M*(2*T))*L^2 + 800*M/η^2
  let D := 10*L*(M*(1+2*T))/η
  let B := C+D+C+D
  have hM' : 0 < M := by linarith
  have hU : 0 ≤ U := by unfold U; positivity
  have hQ : 0 ≤ Q' := by unfold Q'; positivity
  have hJ : 0 ≤ J' := by unfold J'; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2*(2*(G*K)) + (64*(1+J') + (C+D)*64^2 + 2*B*64 + 2*B*64^2) +
    M*(128*M*(F*K+64*(1+J'))*3),by positivity,?_⟩
  intro p₁ p₂ a N H₀ R P ha ha' hn hn' hh hh' hnh ht hr hp u₁ v₁ energy m Q J C₀ C₁ H m₀ J₀
  have hP : 0 < P := by linarith
  have hR : 0 < R := by linarith
  have hs : (a-1)^2 ≤ 1 := by nlinarith
  have hs' : (((a-1)-(-1))/2)^2 ≤ 1 := by nlinarith
  have ht' : (p₁:ℝ) ≤ T := by linarith [p₂.coe_nonneg]
  have hu : energy u₁ ≤ 2*T := by
    simp only [energy,u₁,one_pow,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hs p₁.coe_nonneg]
  have hv : energy v₁ ≤ 2*T := by
    simp only [energy,v₁,neg_sq,one_pow,one_mul]
    linarith
  have hmu : m ≤ U := by
    simp only [m,u₁,v₁,sub_self,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,add_zero,U]
    gcongr
    exact (mul_le_of_le_one_left p₁.coe_nonneg hs').trans ht'
  have hm₀ : m₀ ≤ U := by
    simp only [m₀,mul_zero,add_zero,U]
    gcongr
    exact (mul_le_of_le_one_left p₁.coe_nonneg hs').trans ht'
  have hj : J ≤ J' := by
    have hm : 0 ≤ m := by unfold m; positivity
    change 0 ≤ Q at hQ
    unfold J J' Q Q'
    gcongr
  have hj₀ : J₀ ≤ J' := by
    have hm : 0 ≤ m₀ := by unfold m₀; positivity
    unfold J₀ J' Q Q'
    gcongr
  have hcd (u) (he : energy u ≤ 2*T) : C₀ u ≤ C ∧ C₁ u ≤ D := by
    have hne : 0 ≤ energy u := by unfold energy; positivity
    unfold C₀ C₁ C D
    constructor <;> gcongr
  have hc := add_le_add (hcd _ hu).1 (hcd _ hu).2
  have hb : H ≤ B := add_le_add (add_le_add hc (hcd _ hv).1) (hcd _ hv).2
  have hmax : max 1 N ≤ M := max_le hM hn'
  have hr' : R ≤ R^2 := by nlinarith
  have hr'' : 1+R^2 ≤ 2*R^2 := by nlinarith
  have hn₀ : 0 ≤ J₀ := by unfold J₀ Q m₀; positivity
  calc
    _ = 2*((1+R^2)*(G*K)) + (64*R*(1+J)+(C₀ u₁+C₁ u₁)*64^2*R^2+
          2*H*64*R+2*H*64^2*R^2) +
        H₀*(128*max 1 N*(F*K*R+64*R^2*(1+J₀))*3) := by field_simp; ring
    _ ≤ 2*((2*R^2)*(G*K)) + (64*R^2*(1+J')+(C+D)*64^2*R^2+
          2*B*64*R^2+2*B*64^2*R^2) +
        M*(128*M*(F*K*R^2+64*R^2*(1+J'))*3) := by gcongr
    _ = _ := by ring

end Window.Pairs
