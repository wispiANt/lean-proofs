module
public import OneSixteenth.NearAlt.Basic

@[expose] public section


/-! Bonami–Beckner hypercontractivity on the cube, `(2 → 4)` at noise `ρ = 1/√3`, by the
two-point inequality and induction over coordinates; and the dual form
`Σ_S 3^{-|S|} φ̂(S)² ≤ (𝔼|φ|^{4/3})^{3/2}`. -/
namespace FangHuang
namespace NA
open Finset
variable {n : ℕ}

/-- `Σ_{S ⊆ J} w(S) χ_S`. -/
noncomputable def poly (J : Finset (Fin n)) (w : Finset (Fin n) → ℝ) (x : Vertex n) : ℝ :=
  ∑ S ∈ J.powerset, w S * chi S x

noncomputable def rho : ℝ := Real.sqrt (1/3)

theorem rho_sq : rho ^ 2 = 1/3 := Real.sq_sqrt (by norm_num)

theorem rho_nonneg : 0 ≤ rho := Real.sqrt_nonneg _

theorem poly_insert (J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J) (w : Finset (Fin n) → ℝ)
    (x : Vertex n) :
    poly (insert i J) w x = poly J w x + chi {i} x * poly J (fun S => w (insert i S)) x := by
  unfold poly
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  rw [LC.chi_insert_single i S this]; ring

theorem poly_toggle (J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J) (w : Finset (Fin n) → ℝ)
    (x : Vertex n) : poly J w (toggle i x) = poly J w x := by
  unfold poly
  refine sum_congr rfl fun S hS => ?_
  rw [chi_toggle (fun h => hi (mem_powerset.mp hS h))]

theorem chi_single_toggle (i : Fin n) (x : Vertex n) : chi {i} (toggle i x) = - chi {i} x := by
  rw [chi_single, chi_single, toggle_self]; cases x i <;> simp

theorem chi_single_sq (i : Fin n) (x : Vertex n) : chi {i} x * chi {i} x = 1 := by
  rw [chi_single]; cases x i <;> simp

theorem ex_chi_inv (i : Fin n) (ψ : Vertex n → ℝ) (hψ : ∀ x, ψ (toggle i x) = ψ x) :
    ex (fun x => chi {i} x * ψ x) = 0 := by
  have h := sum_toggle i (fun x => chi {i} x * ψ x)
  simp only [chi_single_toggle, hψ, neg_mul, sum_neg_distrib] at h
  rw [ex, show ∑ x, chi {i} x * ψ x = 0 by linarith, zero_div]

/-- **Hypercontractivity** `‖T_ρ f‖₄⁴ ≤ ‖f‖₂⁴`, `ρ = 1/√3`, for `f` on the coordinates `J`. -/
theorem hyper_four (J : Finset (Fin n)) (a : Finset (Fin n) → ℝ) :
    ex (fun x => poly J (fun S => rho ^ S.card * a S) x ^ 4) ≤ (∑ S ∈ J.powerset, a S ^ 2) ^ 2 := by
  induction J using Finset.induction_on generalizing a with
  | empty =>
    simp [poly, chi, ex_const]
    rw [← pow_mul]
  | insert i J hi ih =>
    set G := poly J (fun S => rho ^ S.card * a S)
    set K := poly J (fun S => rho ^ S.card * a (insert i S))
    have hG := ih a
    have hK := ih (fun S => a (insert i S))
    have e (x : Vertex n) : poly (insert i J) (fun S => rho ^ S.card * a S) x = G x + rho * chi {i} x * K x := by
      rw [poly_insert J i hi]
      have : poly J (fun S => rho ^ (insert i S).card * a (insert i S)) x = rho * K x := by
        unfold K poly; rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have : i ∉ S := fun h => hi (mem_powerset.mp hS h)
        simp only; rw [card_insert_of_notMem this, pow_succ]; ring
      rw [this]; ring
    have e4 (x : Vertex n) : (G x + rho * chi {i} x * K x) ^ 4 =
        (G x ^ 4 + 6 * rho^2 * (G x ^ 2 * K x ^ 2) + rho^4 * K x ^ 4) +
          chi {i} x * (4 * rho * G x ^ 3 * K x + 4 * rho^3 * G x * K x ^ 3) := by
      have h := chi_single_sq i x
      have h3 : chi {i} x ^ 3 = chi {i} x := by rw [pow_succ, sq, h, one_mul]
      have h4 : chi {i} x ^ 4 = 1 := by rw [show chi {i} x ^ 4 = (chi {i} x * chi {i} x)^2 by ring, h]; norm_num
      have h2 : chi {i} x ^ 2 = 1 := by rw [sq, h]
      linear_combination (6 * rho^2 * G x ^ 2 * K x ^ 2) * h2 + (rho^4 * K x^4) * h4 +
        (4 * rho^3 * G x * K x ^ 3) * h3
    simp_rw [e, e4]
    rw [ex_add, ex_chi_inv i _ (fun x => by simp only [G, K, poly_toggle J i hi]), add_zero,
      ex_add, ex_add, ex_mul, ex_mul, rho_sq, show rho ^ 4 = (rho^2)^2 by ring, rho_sq]
    have hc := ex_cauchy (fun x => G x ^ 2) (fun x => K x ^ 2)
    simp only [← pow_mul] at hc
    set α := ∑ S ∈ J.powerset, a S ^ 2
    set β := ∑ S ∈ J.powerset, a (insert i S) ^ 2
    have hα : 0 ≤ α := sum_nonneg fun _ _ => sq_nonneg _
    have hβ : 0 ≤ β := sum_nonneg fun _ _ => sq_nonneg _
    have hGK : ex (fun x => G x ^ 2 * K x ^ 2) ≤ α * β := by
      have h0 : 0 ≤ ex (fun x => G x ^ 4) := ex_nonneg fun x => by positivity
      have h1 : 0 ≤ ex (fun x => K x ^ 4) := ex_nonneg fun x => by positivity
      have : ex (fun x => G x ^ 2 * K x ^ 2) ^ 2 ≤ (α * β) ^ 2 := by
        refine hc.trans ?_
        rw [mul_pow]; exact mul_le_mul hG hK h1 (by positivity)
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    rw [sum_powerset_insert hi]
    nlinarith

theorem ft_poly (w : Finset (Fin n) → ℝ) (T : Finset (Fin n)) : ft (poly univ w) T = w T := by
  unfold ft poly
  simp_rw [sum_mul]
  rw [ex_sum]
  simp_rw [mul_assoc, ex_mul, ex_chi_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']; simp

/-- **Dual hypercontractivity** `𝓔(φ) ≤ ‖φ‖_{4/3}²` with `𝓔(φ) = Σ_S 3^{-|S|} φ̂(S)²`,
stated rpow-free on the left as `𝓔² ≤ (𝔼|φ|^{4/3})³`. -/
theorem bonami_dual (φ : Vertex n → ℝ) :
    (∑ S, (1/3:ℝ)^S.card * ft φ S ^ 2) ^ 2 ≤ (ex fun x => |φ x| ^ (4/3:ℝ)) ^ 3 := by
  set E := ∑ S, (1/3:ℝ)^S.card * ft φ S ^ 2 with hE
  set ψ := poly univ (fun S => (1/3:ℝ)^S.card * ft φ S) with hψ
  have hE0 : 0 ≤ E := sum_nonneg fun S _ => by positivity
  have hEψ : E = ex fun x => φ x * ψ x := by
    rw [← parseval_two]
    refine sum_congr rfl fun S _ => ?_
    rw [hψ, ft_poly]; ring
  have hψ' : ψ = poly univ (fun S => rho ^ S.card * (rho ^ S.card * ft φ S)) := by
    rw [hψ]; congr 1; funext S
    rw [← mul_assoc, ← mul_pow, ← sq, rho_sq]
  have hB : (ex fun x => ψ x ^ 4) ≤ E ^ 2 := by
    rw [hψ']
    refine (hyper_four univ _).trans (le_of_eq ?_)
    rw [powerset_univ, hE]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, rho_sq]
  have hpq : (4/3:ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]; norm_num
  have hH := Real.inner_le_Lp_mul_Lq (univ : Finset (Vertex n)) φ ψ hpq
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2^n := ⟨_, rfl⟩
  have p : 0 < N := hN ▸ two_pow_pos'
  set SA := ∑ x, |φ x| ^ (4/3:ℝ)
  set SB := ∑ x, |ψ x| ^ (4:ℝ)
  have hSA : 0 ≤ SA := sum_nonneg fun _ _ => by positivity
  have hSB : 0 ≤ SB := sum_nonneg fun _ _ => by positivity
  have hsum : ∑ x, φ x * ψ x = N * E := by
    rw [hEψ, ex, hN]; field_simp
  have h4 : (N * E) ^ 4 ≤ SA ^ 3 * SB := by
    rw [← hsum]
    have h0 : 0 ≤ ∑ x, φ x * ψ x := by rw [hsum]; positivity
    have := pow_le_pow_left₀ h0 hH 4
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (SB ^ (1/(4:ℝ))), ← Real.rpow_mul hSA,
      ← Real.rpow_mul hSB]
    norm_num
  have hSB' : SB = N * ex fun x => ψ x ^ 4 := by
    rw [ex, ← hN]; field_simp
    refine sum_congr rfl fun x _ => ?_
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_abs, abs_of_nonneg (by positivity)]
  have hSA' : SA = N * ex fun x => |φ x| ^ (4/3:ℝ) := by
    rw [ex, ← hN]; field_simp; rfl
  set A := ex fun x => |φ x| ^ (4/3:ℝ)
  have hA : 0 ≤ A := by rw [hSA'] at hSA; exact nonneg_of_mul_nonneg_right (by linarith) p
  rw [hSA', hSB'] at h4
  have h5 : E ^ 4 ≤ A ^ 3 * E ^ 2 := by
    have : N^4 * E^4 ≤ N^4 * (A^3 * ex fun x => ψ x ^ 4) := by
      have := h4; ring_nf at this ⊢; linarith
    have := le_of_mul_le_mul_left this (by positivity)
    exact this.trans (mul_le_mul_of_nonneg_left hB (by positivity))
  rcases hE0.eq_or_lt with h | h
  · rw [← h]; have : 0 ≤ A^3 := by positivity
    simpa using this
  · have : E^2 * E^2 ≤ A^3 * E^2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)

end NA
end FangHuang
