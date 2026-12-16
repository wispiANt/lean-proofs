module

public import EK.Structure
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section


open Finset
open scoped ComplexConjugate
noncomputable section
namespace EK.Fourier

variable {ζ : ℂ} {N i j m : ℕ}

/-- Orthogonality on a finite grid larger than both exponents. -/
lemma ortho (h : IsPrimitiveRoot ζ N) (hi : i < N) (hj : j < N) :
    (∑ t ∈ range N, (ζ^t)^i * (conj (ζ^t))^j) = if i = j then (N:ℂ) else 0 := by
  have hu : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj',h.norm'_eq_one (by omega)]
    simp
  let z := ζ^i * (conj ζ)^j
  have e : (∑ t ∈ range N, (ζ^t)^i * (conj (ζ^t))^j) = ∑ t ∈ range N, z^t := by
    apply sum_congr rfl
    intro t _
    simp only [z,mul_pow,map_pow,← pow_mul,mul_comm t]
  rw [e]
  split
  · subst i
    have hz : z = 1 := by unfold z; rw [← mul_pow,hu,one_pow]
    simp [hz]
  next ne =>
    have hn : z ≠ 1 := by
      intro ez
      apply ne
      apply h.pow_inj hi hj
      calc
        ζ^i = ζ^i * (ζ * conj ζ)^j := by simp [hu]
        _ = z * ζ^j := by unfold z; rw [mul_pow]; ring
        _ = ζ^j := by rw [ez,one_mul]
    have hz : z^N = 1 := by
      unfold z
      rw [mul_pow,pow_right_comm ζ i N,pow_right_comm (conj ζ) j N,
        ← map_pow,h.pow_eq_one]
      simp
    exact (mul_eq_zero.mp ((geom_sum_mul z N).trans (sub_eq_zero.mpr hz))).resolve_right
      (sub_ne_zero.mpr hn)

private lemma half_even (j : ℕ) : j = 2*(j/2) ↔ Even j := by
  rw [Nat.even_iff]
  omega

/-- Averaging a power of the real part retains just the central binomial term. -/
lemma moment (h : IsPrimitiveRoot ζ N) (hj : j < N) (w : ℂ) :
    (∑ t ∈ range N, ((ζ^t*w).re)^j) =
      if Even j then (N:ℝ) * ‖w‖^j * j.choose (j/2) / 2^j else 0 := by
  apply Complex.ofReal_injective
  have e (z : ℂ) : ((z.re : ℝ) : ℂ) = (z + conj z)/2 := by
    rw [Complex.add_conj]; push_cast; ring
  push_cast
  simp_rw [e, div_pow, add_pow]
  rw [← sum_div, sum_comm]
  have term (i : ℕ) (hi : i ∈ range (j+1)) :
      (∑ t ∈ range N, (ζ^t*w)^i * (conj (ζ^t*w))^(j-i) * (j.choose i : ℂ)) =
      (if i = j-i then (N:ℂ) else 0) * (w^i*(conj w)^(j-i)*(j.choose i : ℂ)) := by
    rw [← ortho h (show i < N by simp at hi; omega) (show j-i < N by omega), sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul, mul_pow, mul_pow]
    ring
  rw [sum_congr rfl term, sum_eq_single_of_mem (j/2) (by simp; omega)]
  · by_cases he : Even j
    · have eh := (half_even j).mpr he
      rw [ite_eq_left (show j / 2 = j - j/2 by omega),show j-j/2 = j/2 by omega,
        ← mul_pow,Complex.mul_conj',← pow_mul,← eh]
      simp [he]
      ring
    · have eh := mt (half_even j).mp he
      rw [ite_eq_right (show j/2 ≠ j-j/2 by omega)]
      simp [he]
  · intro i hi hne
    simp at hi
    rw [ite_eq_right (show i ≠ j-i by omega), zero_mul]

def poly (m : ℕ) (b R : ℝ) :=
  ∑ j ∈ range (m/2+1), (m.choose (2*j) : ℝ) * b^(m-2*j) *
    R^j * (2*j).choose j / 4^j

lemma poly_mono (m : ℕ) {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : x ≤ y) :
    poly m b x ≤ poly m b y := by
  unfold poly
  apply sum_le_sum
  intro j _
  have : 0 ≤ y := hx.trans hy
  gcongr

lemma mean_poly (h : IsPrimitiveRoot ζ N) (hm : m < N) (w : ℂ) (b : ℝ) :
    (∑ t ∈ range N, ((ζ^t*w).re + b)^m) = N * poly m b (‖w‖^2) := by
  simp_rw [add_pow]
  rw [sum_comm]
  have term (i : ℕ) (hi : i ∈ range (m+1)) :
      (∑ t ∈ range N, (ζ^t*w).re^i * b^(m-i) * m.choose i) =
        if Even i then (N:ℝ) * ‖w‖^i * i.choose (i/2) / 2^i * b^(m-i) * m.choose i else 0 := by
    rw [← sum_mul, ← sum_mul, moment h (by simp at hi; omega)]
    split <;> simp
  rw [sum_congr rfl term, ← sum_filter, poly, mul_sum]
  symm
  refine sum_bij' (fun j _ => 2*j) (fun i _ => i/2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter,mem_range,Nat.even_iff] at *
    omega
  · intro i hi
    simp only [mem_filter,mem_range,Nat.even_iff] at *
    omega
  · intro j _; omega
  · intro i hi; exact ((half_even i).mpr (mem_filter.mp hi).2).symm
  · intro j _
    rw [show 2*j/2 = j by omega, pow_mul, pow_mul]
    norm_num
    ring

end EK.Fourier
