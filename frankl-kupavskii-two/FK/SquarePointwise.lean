module

public import EMC.SwapAvg
public import FK.SquareParams

@[expose] public section

/-! A pointwise sum of squares, followed by its exact expansion as a
linear combination of the joint moments. -/

namespace FK.Square
open EMC.Cert (κ d H3 H4 H22)
open EMC FK.Cert Finset
noncomputable section

variable {p : Params} {a M lo hi : ℝ} {k : ℝ}

private lemma circle (z : ℝ) :
    (-2*z/(1+z^2))^2 + ((1-z^2)/(1+z^2))^2 = 1 := by
  have : 0 < 1 + z^2 := by positivity
  field_simp
  ring

private lemma shift (sg : Signs p k a M lo hi) :
    σ p k * h p k = p.C - (1-q p k)*(p.u-p.b*(p.τ)^2) - q p k*D p k :=
  mul_div_cancel₀ _ sg.σ_pos.ne'

private lemma cancel (sg : Signs p k a M lo hi) : (p.j)^2 = 2*p.b*(D p k+d k) := by
  unfold D
  rw [sub_add_cancel, mul_div_cancel₀ _ (mul_pos (by norm_num) sg.b_pos).ne']

private lemma square_id (sg : Signs p k a M lo hi) (G U S P J : ℝ)
    (hP : P = p.b*S^2 + p.ℓ*S + p.u) (hJ : J = p.j*S + h p k) :
    (U+P)^2+G*((D p k)^2+J^2-2*D p k*P)-2*(G*U)*(p.C+R p k*S) =
      (1-G)*(U+P)^2 + G*((P-D p k+q p k*U)^2+(J-σ p k*U)^2) +
      2*(1-q p k)*p.b*(G*U)*(S-p.τ)^2 := by
  have he : (1-q p k)*(P-p.b*(S-p.τ)^2) + q p k*D p k + σ p k*J = p.C + R p k*S := by
    rw [hP, hJ, R, mul_add (σ p k), shift sg]
    ring
  have hc : (q p k)^2 + (σ p k)^2 = 1 := circle (p.x)
  linear_combination 2*G*U*he - G*U^2*hc

private lemma raw_nonneg (sg : Signs p k a M lo hi) {G U : ℝ} (hG : G = 0 ∨ G = 1)
    (hY : 0 ≤ G * U) (S : ℝ) :
    0 ≤ (U+(p.b*S^2 + p.ℓ*S + p.u))^2 +
      G*((D p k)^2+(p.j*S+h p k)^2-2*D p k*(p.b*S^2 + p.ℓ*S + p.u)) -
      2*(G*U)*(p.C+R p k*S) := by
  rw [square_id sg G U S _ _ rfl rfl]
  have h₀ : 0 ≤ G := by rcases hG with rfl | rfl <;> norm_num
  have h₁ : 0 ≤ 1 - G := by rcases hG with rfl | rfl <;> norm_num
  have hq := sub_pos.mpr sg.q_lt
  have hb := sg.b_pos
  positivity

/-- A linear form in all the moments involved in the test. The last
variable is the expectation of (U+dG)L², where the degree-two part cancels. -/
def terms (p : Params) (k U₂ U G L L₂ L₃ L₄ UL GL₁ GU GUL Z : ℝ) :=
  U₂ + 2*p.u*U + (p.u)^2 + ((D p k)^2+(h p k)^2-2*D p k*p.u)*G
    + (-2*p.C)*GU + (-6*R p k)*GUL + 6*p.u*p.ℓ*L + (9*(p.ℓ)^2+18*p.b*p.u)*L₂
    + 6*p.ℓ*UL + (6*p.j*h p k-6*D p k*p.ℓ)*GL₁
    + 18*p.b*Z + 54*p.b*p.ℓ*L₃ + 81*(p.b)^2*L₄

set_option maxHeartbeats 500000 in
private lemma terms_nonneg (sg : Signs p k a M lo hi) {G U : ℝ} (hG : G = 0 ∨ G = 1)
    (hY : 0 ≤ G * U) (L : ℝ) :
    0 ≤ terms p k (U^2) U G L (L^2) (L^3) (L^4) (U*L) (G*L) (G*U) (G*U*L)
      ((U+d k*G)*L^2) := by
  convert raw_nonneg sg hG hY (3*L) using 1
  unfold terms
  linear_combination -9*G*L^2*(cancel sg)

variable {α : Type*} {A : Finset α}

lemma expectation (sg : Signs p k a M lo hi) (hA : A.Nonempty) {G U L : α → ℝ}
    (hG : ∀ x ∈ A, G x = 0 ∨ G x = 1) (hY : ∀ x ∈ A, 0 ≤ G x * U x) :
    0 ≤ terms p k (avg A fun x => U x^2) (avg A U) (avg A G) (avg A L)
        (avg A fun x => L x^2) (avg A fun x => L x^3) (avg A fun x => L x^4)
        (avg A fun x => U x*L x) (avg A fun x => G x*L x)
        (avg A fun x => G x*U x) (avg A fun x => G x*U x*L x)
        (avg A fun x => (U x+d k*G x)*L x^2) := by
  have ha : 0 ≤ avg A (fun x => terms p k (U x^2) (U x) (G x) (L x) (L x^2) (L x^3)
      (L x^4) (U x*L x) (G x*L x) (G x*U x) (G x*U x*L x) ((U x+d k*G x)*L x^2)) :=
    div_nonneg (sum_nonneg fun x hx => terms_nonneg sg (hG x hx) (hY x hx) (L x))
      (by positivity)
  simpa only [terms, avg_add, avg_mul_left, avg_const hA] using ha

end
end FK.Square
