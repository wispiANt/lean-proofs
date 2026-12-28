module

public import Joined.WindowHomogeneous.SliceStein
public import Joined.WindowHomogeneous.SteinSolution

@[expose] public section

/-! The value of the odd function of 16.1 under the uniform law, to `o(τ)`. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ : ℝ}

/-- `σ`, with `σ² = (N-d)/N`. -/
noncomputable def rowSigma (d N : ℕ) : ℝ := Real.sqrt (((N:ℝ)-d)/N)

theorem rowSigma_facts (h : RowScores d m N v τ) : 1/2 ≤ rowSigma d N ∧ rowSigma d N ≤ 1 ∧
    (rowSigma d N)^2 = ((N:ℝ)-d)/N ∧ 1/2 ≤ (rowSigma d N)^2 := by
  have hc := h.card; have hl := h.large
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd : (2:ℝ)*d ≤ N := by exact_mod_cast (by omega : 2*d ≤ N)
  have hd₀ : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have h₁ : 1/2 ≤ ((N:ℝ)-d)/N := by rw [le_div_iff₀ hN]; linarith
  have h₂ : ((N:ℝ)-d)/N ≤ 1 := by rw [div_le_one hN]; linarith
  have h₃ : (rowSigma d N)^2 = ((N:ℝ)-d)/N := Real.sq_sqrt (by linarith)
  refine ⟨Real.le_sqrt_of_sq_le (by linarith),Real.sqrt_le_one.mpr h₂,h₃,by rw [h₃]; exact h₁⟩

/-- Half the third cumulant, `κ₃/2 = dΣv³/(2(N-1))`. -/
noncomputable def halfCubic (d : ℕ) (v : Fin N → ℝ) : ℝ := d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))

theorem halfCubic_le (h : RowScores d m N v τ) : |halfCubic d v| ≤ τ/2 := by
  have hN : (1:ℝ) < N := by
    have := h.card; have := h.large; exact_mod_cast (by omega : 1 < N)
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have h₁ : |∑ x, (v x)^3| ≤ τ*∑ x, (v x)^2 := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_pow]
    calc |v a|^3 = |v a| *|v a|^2 := by ring
      _ = |v a| *(v a)^2 := by rw [sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.bd a) (sq_nonneg _)
  unfold halfCubic
  rw [abs_div,abs_mul,abs_of_pos hd,abs_of_pos (by linarith : 0 < 2*((N:ℝ)-1)),
    div_le_iff₀ (by linarith)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
  have h₃ : d*(τ*∑ x, (v x)^2) = τ*((N:ℝ)-1) := by rw [← h.norm]; ring
  linarith

theorem steinErr_nonneg (hτ : 0 ≤ τ) : 0 ≤ steinErr d N τ := by unfold steinErr; positivity

theorem uniMean_add (φ ψ : ℝ → ℝ) :
    uniMean d m v (fun x => φ x+ψ x) = uniMean d m v φ+uniMean d m v ψ := by
  simp only [uniMean_eq]; exact arrMean_add _ _

theorem uniMean_mul (c : ℝ) (φ : ℝ → ℝ) :
    uniMean d m v (fun x => c*φ x) = c*uniMean d m v φ := by
  simp only [uniMean_eq]; exact arrMean_mul _ _

theorem uniMean_sub (φ ψ : ℝ → ℝ) :
    uniMean d m v (fun x => φ x-ψ x) = uniMean d m v φ-uniMean d m v ψ := by
  have h := uniMean_add (d := d) (m := m) (v := v) φ (fun x => -1*ψ x)
  rw [uniMean_mul] at h
  have h₂ : (fun x => φ x-ψ x) = fun x => φ x+-1*ψ x := by funext x; ring
  rw [h₂,h]; ring

theorem uniMean_abs [Nonempty (RowPos d m ≃ Fin N)] {φ : ℝ → ℝ} {C : ℝ}
    (h : ∀ x, |φ x| ≤ C) : |uniMean d m v φ| ≤ C := by
  rw [uniMean_eq]
  refine abs_arrMean_le.trans ((arrMean_mono fun p => h _).trans (le_of_eq (arrMean_const C)))

theorem scale_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (ρ x : ℝ) :
    HasDerivAt (fun x => f (x/ρ)) (f' (x/ρ)/ρ) x := by
  have := (hf (x/ρ)).scomp x ((hasDerivAt_id x).div_const ρ)
  refine this.congr_deriv ?_
  simp; ring

/-- Stein's identity in the unit scale `Y = V/σ`. -/
theorem stein_unit (h : RowScores d m N v τ) {φ ψ₀ ψ₁ : ℝ → ℝ} {B : ℝ}
    (hS : Smooth φ ψ₀ ψ₁ B) :
    |uniMean d m v (fun x => x/rowSigma d N*φ (x/rowSigma d N))-
      (uniMean d m v (fun x => ψ₀ (x/rowSigma d N))+halfCubic d v/rowSigma d N*
        uniMean d m v (fun x => ψ₁ (x/rowSigma d N)))| ≤ 8*B*steinErr d N τ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := rowSigma_facts h
  set ρ := rowSigma d N with hρ
  have hB := hS.nonneg
  have hρ₀ : 0 < ρ := by linarith
  have i₁ : 1/ρ ≤ 2 := by rw [div_le_iff₀ hρ₀]; linarith
  have i₀ : 0 < 1/ρ := by positivity
  have hsm : Smooth (fun x => φ (x/ρ)) (fun x => ψ₀ (x/ρ)/ρ) (fun x => ψ₁ (x/ρ)/ρ/ρ) (8*B) := by
    refine ⟨scale_deriv hS.d₀ ρ,fun x => (scale_deriv hS.d₁ ρ x).div_const ρ,fun x y => ?_,
      fun x => ?_,fun x => ?_⟩
    · have e : ψ₁ (x/ρ)/ρ/ρ-ψ₁ (y/ρ)/ρ/ρ = (1/ρ)^2*(ψ₁ (x/ρ)-ψ₁ (y/ρ)) := by ring
      rw [e,abs_mul,abs_of_nonneg (by positivity)]
      have e₂ : |x/ρ-y/ρ| = 1/ρ*|x-y| := by
        rw [← sub_div,abs_div,abs_of_pos hρ₀]; ring
      have h₅ := hS.lip (x/ρ) (y/ρ)
      rw [e₂] at h₅
      calc _ ≤ (1/ρ)^2*(B*(1/ρ*|x-y|)) := mul_le_mul_of_nonneg_left h₅ (by positivity)
        _ = (1/ρ)^3*(B*|x-y|) := by ring
        _ ≤ 2^3*(B*|x-y|) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ i₀.le i₁ 3)
            (by positivity)
        _ = _ := by ring
    · have e : ψ₀ (x/ρ)/ρ = 1/ρ*ψ₀ (x/ρ) := by ring
      rw [e,abs_mul,abs_of_pos i₀]
      have := mul_le_mul i₁ (hS.b₀ (x/ρ)) (abs_nonneg _) (by norm_num); linarith
    · have e : ψ₁ (x/ρ)/ρ/ρ = (1/ρ)^2*ψ₁ (x/ρ) := by ring
      rw [e,abs_mul,abs_of_nonneg (by positivity)]
      have := mul_le_mul (pow_le_pow_left₀ i₀.le i₁ 2) (hS.b₁ (x/ρ)) (abs_nonneg _)
        (by norm_num)
      linarith
  have key := slice_stein h (by linarith) (hsm.global h.pos.le)
  have hN : (N:ℝ)/(N-d) = 1/ρ^2 := by rw [h₃,one_div_div]
  have a₁ : uniMean d m v (fun x => x*φ (x/ρ)) = ρ*uniMean d m v (fun x => x/ρ*φ (x/ρ)) := by
    rw [← uniMean_mul]; congr 1; funext x; field_simp
  have a₂ : uniMean d m v (fun x => ψ₀ (x/ρ)/ρ) = 1/ρ*uniMean d m v (fun x => ψ₀ (x/ρ)) := by
    rw [← uniMean_mul]; congr 1; funext x; ring
  have a₃ : uniMean d m v (fun x => ψ₁ (x/ρ)/ρ/ρ) =
      1/ρ^2*uniMean d m v (fun x => ψ₁ (x/ρ)) := by
    rw [← uniMean_mul]; congr 1; funext x; field_simp
  rw [a₁,a₂,a₃,hN] at key
  change |1/ρ^2*(ρ*_)-(1/ρ*_+halfCubic d v*(1/ρ^2*_))| ≤ _ at key
  set X := uniMean d m v (fun x => x/ρ*φ (x/ρ))
  set Y := uniMean d m v (fun x => ψ₀ (x/ρ))
  set Z := uniMean d m v (fun x => ψ₁ (x/ρ))
  have e : X-(Y+halfCubic d v/ρ*Z) =
      ρ*(1/ρ^2*(ρ*X)-(1/ρ*Y+halfCubic d v*(1/ρ^2*Z))) := by field_simp
  rw [e,abs_mul,abs_of_pos hρ₀]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans key

/-- First order, for a function with a bounded Lipschitz derivative. -/
theorem stein_unit_first (h : RowScores d m N v τ) {φ ψ₀ : ℝ → ℝ} {B : ℝ}
    (hd : ∀ x, HasDerivAt φ (ψ₀ x) x) (hb : ∀ x, |ψ₀ x| ≤ B)
    (hl : ∀ x y, |ψ₀ x-ψ₀ y| ≤ B*|x-y|) :
    τ*|uniMean d m v (fun x => x/rowSigma d N*φ (x/rowSigma d N))-
      uniMean d m v (fun x => ψ₀ (x/rowSigma d N))| ≤ 4*B*steinErr d N τ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := rowSigma_facts h
  set ρ := rowSigma d N with hρ
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hτ := h.pos
  have hρ₀ : 0 < ρ := by linarith
  have i₁ : 1/ρ ≤ 2 := by rw [div_le_iff₀ hρ₀]; linarith
  have i₀ : 0 < 1/ρ := by positivity
  have hL := global_first (φ := fun x => φ (x/ρ)) (ψ₀ := fun x => ψ₀ (x/ρ)/ρ) (B := 4*B)
    (by linarith) hτ (by linarith [h.small]) (scale_deriv hd ρ) (fun x => by
      have e : ψ₀ (x/ρ)/ρ = 1/ρ*ψ₀ (x/ρ) := by ring
      rw [e,abs_mul,abs_of_pos i₀]
      have := mul_le_mul i₁ (hb (x/ρ)) (abs_nonneg _) (by norm_num); linarith) (fun x y => by
      have e : ψ₀ (x/ρ)/ρ-ψ₀ (y/ρ)/ρ = 1/ρ*(ψ₀ (x/ρ)-ψ₀ (y/ρ)) := by ring
      rw [e,abs_mul,abs_of_pos i₀]
      have e₂ : |x/ρ-y/ρ| = 1/ρ*|x-y| := by
        rw [← sub_div,abs_div,abs_of_pos hρ₀]; ring
      have h₅ := hl (x/ρ) (y/ρ)
      rw [e₂] at h₅
      calc _ ≤ 1/ρ*(B*(1/ρ*|x-y|)) := mul_le_mul_of_nonneg_left h₅ i₀.le
        _ = (1/ρ)^2*(B*|x-y|) := by ring
        _ ≤ 2^2*(B*|x-y|) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ i₀.le i₁ 2)
            (by positivity)
        _ = _ := by ring)
  have key := slice_stein h (by positivity) hL
  have hN : (N:ℝ)/(N-d) = 1/ρ^2 := by rw [h₃,one_div_div]
  have a₀ : uniMean d m v (fun _ => (0:ℝ)) = 0 := by
    have := uniMean_mul (d := d) (m := m) (v := v) 0 (fun _ => 0); simpa using this
  have a₁ : uniMean d m v (fun x => x*φ (x/ρ)) = ρ*uniMean d m v (fun x => x/ρ*φ (x/ρ)) := by
    rw [← uniMean_mul]; congr 1; funext x; field_simp
  have a₂ : uniMean d m v (fun x => ψ₀ (x/ρ)/ρ) = 1/ρ*uniMean d m v (fun x => ψ₀ (x/ρ)) := by
    rw [← uniMean_mul]; congr 1; funext x; ring
  rw [a₀,a₁,a₂,hN,mul_zero,add_zero] at key
  set X := uniMean d m v (fun x => x/ρ*φ (x/ρ))
  set Y := uniMean d m v (fun x => ψ₀ (x/ρ))
  have e : X-Y = ρ*(1/ρ^2*(ρ*X)-1/ρ*Y) := by field_simp
  have h₅ : |X-Y| ≤ 4*B/τ*steinErr d N τ := by
    rw [e,abs_mul,abs_of_pos hρ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans key
  have := mul_le_mul_of_nonneg_left h₅ hτ.le
  refine this.trans (le_of_eq ?_)
  field_simp

variable {g G g' g'' : ℝ → ℝ} {κ : ℝ}

/-- `ψ = (H-g)c·u-c(H-1/2)` in the unit scale. -/
noncomputable def oddGap (g : ℝ → ℝ) : ℝ → ℝ :=
  od fun x => rootTau*cobell x*(1-g x)-rootTau/2

theorem rootTau_le : rootTau ≤ 3 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [Real.pi_le_four]⟩

/-- `Eψ(V/σ) = κ₃/(6σ)+O(κτ)+o(τ)`. -/
theorem oddGap_mean (P : SymStep g G g' g'' κ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ : ℝ}, RowScores d m N v τ →
      |uniMean d m v (fun x => oddGap g (x/rowSigma d N))-halfCubic d v/rowSigma d N/3| ≤
        6*κ*τ+B*steinErr d N τ := by
  obtain ⟨B,hB,b⟩ := P.bounds
  refine ⟨12*B,by linarith,fun {d m N} _ {v τ} h => ?_⟩
  have := h.nonempty
  obtain ⟨h₁,h₂,h₃,h₄⟩ := rowSigma_facts h
  set ρ := rowSigma d N with hρ
  have hρ₀ : 0 < ρ := by linarith
  have S : Smooth (ev (stP G)) (od (stP₁ g G)) (ev (stP₂ g G g')) B :=
    ⟨ev_deriv P.dP P.P₁_zero,od_deriv P.dP₁ P.P₁_zero,
      ev_lip P.dP₂ fun x hx => (b x hx).2.2.2.1,od_abs fun x hx => (b x hx).2.1,
      ev_abs fun x hx => (b x hx).2.2.1⟩
  have k₁ := stein_unit h S
  have k₂ := stein_unit_first h (od_deriv P.dF P.F_zero)
    (ev_abs fun x hx => (b x hx).2.2.2.2.1) (ev_lip P.dF₁ fun x hx => (b x hx).2.2.2.2.2)
  rw [← hρ] at k₁ k₂
  have e₁ (y : ℝ) : oddGap g y = od (stP₁ g G) y-y*ev (stP G) y := by
    unfold oddGap od ev stP₁; split_ifs <;> ring
  have e₂ (y : ℝ) : ev (stP₂ g G g') y+1/3 =
      (ev (stF₁ g G g') y-y*od (stF g G) y)+
        ev (fun x => (x^2-1)*(rootTau*cobell x*(x-G x))) y := by
    unfold od ev; split_ifs with hy
    · linarith [stF_stein (g := g) (G := G) (g' := g') y]
    · linarith [stF_stein (g := g) (G := G) (g' := g') (-y)]
  have hsmall (y : ℝ) : |ev (fun x => (x^2-1)*(rootTau*cobell x*(x-G x))) y| ≤ 6*κ := by
    refine ev_abs (fun x hx => ?_) y
    obtain ⟨g₁,g₂⟩ := P.gap hx
    by_cases hk : κ ≤ x
    · rw [g₂ hk]; simp; exact P.pos.le
    · have hx₁ : x ≤ 1 := by linarith [P.le]
      have hu : cobell x ≤ 2 := by
        unfold cobell
        have : Real.exp (x^2/2) ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by nlinarith)
        have h₅ : Real.exp (1/2)*Real.exp (1/2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2)]
      have hu₀ : 0 < cobell x := Real.exp_pos _
      have hr := rootTau_pos; have hr₁ := rootTau_le
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hu₀]
      have q₁ : |x^2-1| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
      have q₂ : rootTau*cobell x ≤ 6 := by nlinarith
      calc _ ≤ 1*(6*κ) := mul_le_mul q₁ (mul_le_mul q₂ g₁ (abs_nonneg _) (by norm_num))
            (by positivity) (by norm_num)
        _ = _ := by ring
  set Z := uniMean d m v (fun x => ev (stP₂ g G g') (x/ρ)) with hZ
  have z₁ : uniMean d m v (fun x => oddGap g (x/ρ)) =
      uniMean d m v (fun x => od (stP₁ g G) (x/ρ))-
        uniMean d m v (fun x => x/ρ*ev (stP G) (x/ρ)) := by
    rw [← uniMean_sub]; congr 1; funext x; exact e₁ _
  have z₂ : Z+1/3 = -(uniMean d m v (fun x => x/ρ*od (stF g G) (x/ρ))-
      uniMean d m v (fun x => ev (stF₁ g G g') (x/ρ)))+
      uniMean d m v (fun x => ev (fun x => (x^2-1)*(rootTau*cobell x*(x-G x))) (x/ρ)) := by
    have h₅ : uniMean d m v (fun _ => (1/3:ℝ)) = 1/3 := by
      rw [uniMean_eq]; exact arrMean_const _
    rw [neg_sub,← uniMean_sub,← uniMean_add,← h₅,hZ,← uniMean_add]
    congr 1; funext x; exact e₂ _
  have z₃ := uniMean_abs (d := d) (m := m) (v := v) fun x => hsmall (x/ρ)
  have hτ := h.pos
  have hH : |halfCubic d v/ρ| ≤ τ := by
    rw [abs_div,abs_of_pos hρ₀,div_le_iff₀ hρ₀]
    have := halfCubic_le h; nlinarith
  have z₄ : τ*|Z+1/3| ≤ 4*B*steinErr d N τ+6*κ*τ := by
    rw [z₂]
    have := mul_le_mul_of_nonneg_left z₃ hτ.le
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hτ.le).trans ?_
    rw [mul_add,abs_neg]; linarith
  have z₅ : uniMean d m v (fun x => oddGap g (x/ρ))-halfCubic d v/ρ/3 =
      -(uniMean d m v (fun x => x/ρ*ev (stP G) (x/ρ))-
        (uniMean d m v (fun x => od (stP₁ g G) (x/ρ))+halfCubic d v/ρ*Z))-
        halfCubic d v/ρ*(Z+1/3) := by rw [z₁]; ring
  rw [z₅]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul]
  have := mul_le_mul_of_nonneg_right hH (abs_nonneg (Z+1/3))
  linarith

end WindowHomogeneous
