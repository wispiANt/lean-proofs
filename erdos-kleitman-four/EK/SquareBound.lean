module

public import EK.SquareTest
public import EK.GlobalSpec
public import EMC.Moments

@[expose] public section


open Finset EMC EK.Counting
noncomputable section
namespace EK.Square

variable {k : ℕ} {F : Family k}

/-- Certificate input before eliminating moments. -/
theorem bound_nonneg (hk : 4 ≤ k) (hf : NoFour F) (hs : Shifted F)
    (p : Params) (hp : p.Valid) (hγ : p.γ = (Finite.gamma k : ℝ))
    (hζ : p.ζ = 3/5) (hd : p.d = GlobalSpec.d k)
    (hb : (k:ℝ)/(k+1) ≤ p.β) {l h u f : ℝ}
    (hh : 0 ≤ h) (hmaj : ∀ z, p.z₂ k*z^2+p.z₁*z ≤ l+h*quartic u f z)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X) :
    let a := density F k
    let m := a - (Finite.E k : ℝ)*two k k (pair F)
    let w := moment F k 2
    0 ≤ p.bound (GlobalSpec.B₂ k a m w) (1-(Finite.E k : ℝ)*a) a m w
      (moment F k 3) (moment F k 4) (correctionBound F p l h u f) := by
  obtain ⟨_,_,hu,_,hul,hu₂,hz⟩ := GlobalSpec.spectral hk F
  have he := shifted_test (by omega) hf hs p hp hγ hζ hd hb hh hmaj hy hu₂ hu hul
    (by rw [hd, ← density_avg]; exact hz)
  have hm : avg (layer k univ) (fun X => ind F X * Linear.U F X) =
      density F k - (Finite.E k : ℝ)*two k k (pair F) := Slope.avg_mass F
  rw [hm, ← density_avg] at he
  exact he

private lemma prob_succ {n k j : ℕ} (hjk : j ≤ k) (hjn : j ≤ n) :
    inclusionProb n k (j+1) = inclusionProb n k j * (k-j : ℝ) / (n-j : ℝ) := by
  rw [inclusionProb, inclusionProb, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjk, Nat.cast_sub hjn]
  rw [div_mul_eq_div_div]
  ring

theorem moment_values (F : Family k) {j : ℕ} (hj : 3 ≤ j) (hn : j < 4*k+1) :
    let N := Finite.n k
    let C := Finite.moment N j
    let S := fun i : ℕ => ∑ x, coeff k (ind F) x ^ i
    moment F j 2 = ((j*(N-j)/(N*(N-1)) : ℚ) : ℝ)*S 2 ∧
    moment F j 3 = (C.1 : ℝ)*S 3 ∧
    moment F j 4 = (C.2.2 : ℝ)*(S 2)^2 + (C.2.1 : ℝ)*S 4 := by
  have hc := sum_coeff k (ind F)
  have hn' : j < Fintype.card (Point k) := by simpa [Point] using hn
  have e₂ := avg_lin_sq (by omega : 0 < j) hn' hc
  have e₃ := lin_cube hn'.le hc
  have e₄ := lin_fourth hn'.le hc
  dsimp only at e₃ e₄
  simp only [Point, Fintype.card_fin] at e₂ e₃ e₄
  rw [prob_succ (by omega : 3 ≤ j) (by omega), prob_succ (by omega : 2 ≤ j) (by omega),
      prob_succ (by omega : 1 ≤ j) (by omega), inclusionProb_one] at e₄
  rw [prob_succ (by omega : 2 ≤ j) (by omega),
      prob_succ (by omega : 1 ≤ j) (by omega), inclusionProb_one] at e₃
  dsimp only [moment, Finite.moment, Finite.n]
  unfold kap at e₂
  push_cast at e₂ e₃ e₄ ⊢
  exact ⟨e₂, e₃, e₄⟩

end EK.Square
