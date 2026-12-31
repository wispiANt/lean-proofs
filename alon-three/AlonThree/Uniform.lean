module

public import AlonThree.Reduction
public import AlonThree.Numeric

@[expose] public section

/-! # Uniform descent from a single prepared step

Choose the scale threshold before the target order and the child.
The preparation fixes the directory but leaves the permutations free.
-/
namespace AlonThree.Plan
open Stage Descent Filter

def Single : Prop :=
  ∀ {b C D E v y n τ : ℕ} {c p Δ : ℝ} {a : Stage c v}
    (step : Stage.Step b C a)
    (child : Result step.next (p+Δ) (slotRate b (C*v)) (y-τ)
      (target v y n τ) (z D E (C*v) (y-τ)))
    (_ : Setup b v τ child.X child.col (Fintype.card child.P) step.next.loss),
    2000000*(b+1) ≤ C → 100 ≤ v → c ≤ 1 → 0 < p → p+Δ ≤ 1 → 0 ≤ Δ →
    RateBounds b C v → a.Survives b p → Window v y n → τ+C*v+2 ≤ y →
    Numeric b C v τ (Fintype.card child.P) (Fintype.card child.X)
      (Fintype.card (Frame.Site child.X child.P step.next.V)) Δ →
    (2:ℝ)^(2*(C*v)) ≤ (Fintype.card (Frame.Site child.X child.P step.next.V):ℝ)/
      2^(z D E (C*v) (y-τ)) →
    Amplify.nextZ v (τ/v^4) (z D E (C*v) (y-τ)) ≤ z D E v y →
    z D E v y ≤ y-1 → Nonempty (Result a p (slotRate b v) y n (z D E v y))

theorem uniform_of_single (single : Single) : UniformDescent := by
  intro b C D E c hb _ hC _ hc
  filter_upwards [eventual_numeric b C (2*(D+16)) hb hC,
    eventual_setup b (2*(D+16)) hb] with v num setup
  intro a step p p' y n τ hp hp' hΔ rates survive large win height st child
  obtain ⟨Δ,rfl⟩ : ∃ Δ, p' = p+Δ := ⟨p'-p,by ring⟩
  rw [add_sub_cancel_left] at hΔ
  have hv : 100 ≤ v := by have := large.pos; omega
  have grow : v+3 ≤ C*v := by
    have := Nat.mul_le_mul_right v (show 4 ≤ C by omega)
    omega
  have gap : τ+C*v+2 ≤ y := by
    have tall := st.height
    have square : (C*v)^2 ≤ (C*v)^8 := Nat.pow_le_pow_right (by omega) (by decide)
    have enough : C*v+2 ≤ (C*v)^2 := by nlinarith
    omega
  have childwin := (window_step win (by omega) grow gap).1
  let N := Fintype.card (Frame.Site child.X child.P step.next.V)
  have half : 2^(y-τ-1) ≤ N := child.fits.half childwin
  have size : 2^(10*b*τ) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by have := st.log_size; omega)).trans half
  have eq : N = Fintype.card child.P * Fintype.card step.next.V + Fintype.card child.X := by
    simp [N, Fintype.card_sigma, Nat.add_comm]
  have bounds := num τ _ _ _ _ Δ st.low st.high eq step.bound child.few child.many size hΔ
  have hx : Fintype.card child.X ≤ Fintype.card child.P :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans bounds.pay
  obtain ⟨u⟩ := setup τ st.low st.high child.X child.col _ step.next.loss bounds.blocks hx le_rfl
  refine single (D := D) (E := E) step child u hC hv (by linarith) hp hp'
    (le_trans (by positivity) hΔ) rates survive win gap bounds ?_ ?_ ?_
  · have limit := (z_bounds D E (by omega : 100 ≤ C*v) st.height).2.1
    rw [le_div_iff₀ (by positivity), ← pow_add]
    have hn : 2^(2*(C*v)+z D E (C*v) (y-τ)) ≤ N :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans half
    exact_mod_cast hn
  · have lower := (z_bounds D E hv height).1
    have jump := st.budget
    unfold Amplify.nextZ
    omega
  · have limit := (z_bounds D E hv height).2.1
    omega

end AlonThree.Plan
