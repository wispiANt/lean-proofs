module

public import Mathlib.Tactic
public import Joined.PairDefinitions

@[expose] public section

open scoped NNReal
namespace Window.Pairs

set_option maxHeartbeats 2400000

theorem triple_conditional_algebra (a d : ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 0 < d)
    (hden : 0 < 2 * (1+a)^2 * (1+d*(v : ℝ)) - 3*d*(1+a)*(v : ℝ)) :
    let L := 1+a
    let D := tripleStrength a d v
    let N := 1+D*L*(v : ℝ)
    let p := D/2
    let q := 2*D/3
    let σ := L*(1-2*a)*(v : ℝ)
    let J := 1+q*(σ/(1-a))
    let h := q*(L/(2*(1-a)))^2/J
    let s := (1-a^2)*(v : ℝ)
    let A := 1+p*s
    let B := 1+h*(s/A)
    0 < D ∧ 0 ≤ σ ∧ 0 ≤ s ∧
    q * L^2 = d*(1+q*(σ/2)) ∧ N = (1+d*(v : ℝ))*(1+q*(σ/2)) ∧
    N^2 = (1+d*(v : ℝ))*A*B*J ∧ p*L^2/A + h*(2-L/A)^2/B = d := by
  intro L D N p q σ J h s A B
  have hu : 0 < 1-a := by linarith
  have ht : 0 ≤ 1-2*a := by linarith
  have hL : 0 < L := by unfold L; positivity
  have hD : 0 < D := div_pos (by positivity) hden
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hs : 0 ≤ s := mul_nonneg (by nlinarith) v.coe_nonneg
  have hA : 0 < A := by unfold A; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hh : 0 ≤ h := by unfold h; positivity
  have hB : 0 < B := by unfold B; positivity
  have hqL : q * L^2 = d*(1+q*(σ/2)) := by
    have e : D * (2 * (1+a)^2 * (1+d*(v : ℝ)) - 3*d*(1+a)*(v : ℝ)) = 3*d :=
      div_mul_cancel₀ _ hden.ne'
    unfold q σ L
    linarith only [e]
  have hN : N = (1+d*(v : ℝ))*(1+q*(σ/2)) := by
    rw [add_mul, one_mul, mul_right_comm d, ← hqL]
    unfold N q σ L
    ring
  refine ⟨hD,hσ,hs,hqL,hN,?_,?_⟩
  · have he : A*B*J = N*(1+q*(σ/2)) := by
      calc
        _ = A*J + q*(L/(2*(1-a)))^2*s := by unfold B h; field_simp
        _ = _ := by
          unfold A J N p q s σ L
          field_simp
          ring
    rw [mul_assoc (1+d*(v : ℝ)), mul_assoc (1+d*(v : ℝ)), he]
    rw [mul_left_comm, ← hN, sq]
  · have ht' : A*B = A+h*s := by unfold B; field_simp
    have hnum : p*L^2+h*(2-L)^2+4*p*h*s = d*(A+h*s) := by
      apply mul_right_cancel₀ hJ.ne'
      calc
        _ = p*L^2*J + q*(L/(2*(1-a)))^2*(2-L)^2 + 4*p*q*(L/(2*(1-a)))^2*s := by
          unfold h
          field_simp
        _ = N*(q*L^2) := by
          unfold J N p q s σ L
          field_simp
          ring
        _ = d*(N*(1+q*(σ/2))) := by rw [hqL]; ring
        _ = d*(A+h*s)*J := by
          rw [mul_assoc d, show (A+h*s)*J = A*J + q*(L/(2*(1-a)))^2*s by
            unfold h; field_simp]
          congr 1
          unfold A J N p q s σ L
          field_simp
          ring
    calc
      _ = (p*L^2+h*(2-L)^2+4*p*h*s)/(A*B) := by
        field_simp
        rw [show B = 1+h*(s/A) from rfl]
        field_simp
        unfold A
        ring
      _ = d := by rw [ht', hnum, mul_div_cancel_right₀ _ (by positivity)]

end Window.Pairs
