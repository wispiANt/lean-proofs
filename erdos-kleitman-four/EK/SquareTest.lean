module

public import EK.SquareError
public import EK.Linear

@[expose] public section


open Finset EMC EK.Counting
noncomputable section
namespace EK.Square
variable {k : ℕ} {F : Family k}

lemma weighted_eq (F : Family k) (p : Params) (c : Point k → ℝ) :
    three (weighted F p c) =
    avg (layer k univ) (fun X => Slope.T F X*p.correction (lin c X)) := by
  unfold three weighted Slope.T Slope.J K tri pair
  simp only [avg_mul_right, avg_mul_left]
  simp only [mul_assoc, avg_mul_left]

lemma quartic_avg {α : Type*} {S : Finset α} (hs : S.Nonempty)
    {L : α → ℝ} (hL : avg S L = 0) (u f : ℝ) :
    avg S (fun x => quartic u f (L x)) =
    avg S (fun x => L x^4) + 2*u*avg S (fun x => L x^3) +
    (2*f+u^2)*avg S (fun x => L x^2) + f^2 := by
  have e (z : ℝ) : quartic u f z =
      z^4+2*u*z^3+(2*f+u^2)*z^2+2*u*f*z+f^2 := by unfold quartic; ring
  simp only [e, avg_add, avg_mul_left, avg_const hs, hL, mul_zero, add_zero]

def error (p : Params) (k l h u f t S₂ b Z₂ Z₃ Z₄ : ℝ) :=
  (p.A₀+l)*t+p.A₂*V k*S₂*b+h*(Z₄+2*u*Z₃+(2*f+u^2)*Z₂+f^2)

structure Tangent (p : Params) (k r l h u f : ℝ) : Prop where
  hr : 0 < r
  hh : 0 < h
  value : p.z₂ k*r^2-p.z₁*r = l+h*(r^2-u*r+f)^2
  deriv : p.z₁-2*p.z₂ k*r = 2*h*(r^2-u*r+f)*(u-2*r)
  positive : h*r^2*(u-r)^2 ≤ h*f^2+l

theorem error_bound_of_majorant (hk : 0 < k) (hf : NoFour F) (p : Params) (hp : p.Valid)
    (c : Point k → ℝ) (hc : ∑ i, c i = 0) {l h u f : ℝ}
    (hh : 0 ≤ h) (hmaj : ∀ z, p.z₂ k*z^2+p.z₁*z ≤ l+h*quartic u f z) :
    avg (layer k univ) (fun X => Slope.T F X*p.correction (lin c X)) ≤
    error p k l h u f (three (tri F)) (∑ i, c i^2)
      (avg (layer (k+1) univ) (ind (univ \ F)))
      (avg (layer (k+1) univ) fun X => lin c X^2)
      (avg (layer (k+1) univ) fun X => lin c X^3)
      (avg (layer (k+1) univ) fun X => lin c X^4) := by
  have hn : k+1 ≤ Fintype.card (Point k) := by simp [Point]; omega
  have hs : (layer (k+1) (univ : Block k)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; exact hn)
  have e := error_avg hk hf p hp c hc (g := fun z => h*quartic u f z)
    (fun z => mul_nonneg hh (sq_nonneg _))
    hmaj
  rw [weighted_eq, avg_mul_left, quartic_avg hs (avg_lin hn hc)] at e
  exact e

lemma Tangent.bound {p : Params} {k r l h u f : ℝ} (ht : Tangent p k r l h u f) :
    ∀ z, p.z₂ k*z^2+p.z₁*z ≤ l+h*quartic u f z :=
  majorant ht.hr ht.hh ht.value ht.deriv ht.positive

def moment (F : Family k) (j i : ℕ) :=
  avg (layer j univ) (fun X => lin (coeff k (ind F)) X ^ i)

def correctionBound (F : Family k) (p : Params) (l h u f : ℝ) :=
  error p k l h u f (three (tri F)) (∑ i, coeff k (ind F) i ^ 2)
    (avg (layer (k+1) univ) (ind (univ \ F)))
    (moment F (k+1) 2) (moment F (k+1) 3) (moment F (k+1) 4)

/-- From combinatorial positivity and spectral estimates to
the exact scalar bound for the square test. -/
theorem shifted_test (hk : 0 < k) (hf : NoFour F) (hs : Shifted F)
    (p : Params) (hp : p.Valid) (hγ : p.γ = (Finite.gamma k : ℝ))
    (hζ : p.ζ = 3/5) (hd : p.d = ((k:ℝ)-1)/(3*k))
    (hb : (k:ℝ)/(k+1) ≤ p.β) {l h u f : ℝ}
    (hh : 0 ≤ h) (hmaj : ∀ z, p.z₂ k*z^2+p.z₁*z ≤ l+h*quartic u f z)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X)
    {B₂ c₀ : ℝ} (hu₂ : avg (layer k univ) (fun X => Linear.U F X^2) ≤ B₂)
    (hu : avg (layer k univ) (Linear.U F) = c₀)
    (hul : avg (layer k univ) (fun X => Linear.U F X*lin (coeff k (ind F)) X) =
      moment F k 2)
    (hz : avg (layer k univ) (fun X =>
      (Linear.U F X+p.d*ind F X)*lin (coeff k (ind F)) X^2) =
      (c₀+p.d*avg (layer k univ) (ind F))*moment F k 2+(1+p.d)*moment F k 3) :
    0 ≤ p.bound B₂ c₀ (avg (layer k univ) (ind F))
      (avg (layer k univ) fun X => ind F X * Linear.U F X)
      (moment F k 2) (moment F k 3) (moment F k 4) (correctionBound F p l h u f) := by
  have hn : k < Fintype.card (Point k) := by simp [Point]; omega
  have ne : (layer k (univ : Block k)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  have hc := sum_coeff k (ind F)
  have hgl := avg_mul_lin hk hn (ind F) hc
  have hl₂ := avg_lin_sq hk hn hc
  simp only [sq] at hl₂
  have he := error_bound_of_majorant hk hf p hp _ hc hh hmaj
  refine p.test hp ne (G := ind F) ?_ ?_ hu₂ hu rfl rfl (avg_lin hn.le hc)
    rfl rfl rfl hul ?_ ?_ hz he
  · intro X _
    unfold ind
    split <;> norm_num
  · intro X hx
    have hX := hy X hx
    unfold Slope.Y at hX
    rw [hγ,hζ]
    push_cast at hX
    unfold Linear.U
    convert hX using 1
    ring
  · unfold moment
    simp only [sq]
    exact hgl.trans hl₂.symm
  · rw [hγ, hd]
    exact Linear.test hk hb hs

end EK.Square
