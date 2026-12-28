module

public import FixedProof.ChainScoreVariance
public import FixedProof.ProjectionCovariance
public import FixedProof.NormalizedScores

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- A centred comparison vector annihilates the two side means of
the original first-level direction. -/
theorem normalized_direction_pairing {n m : ℕ} (a : Fin n → ℝ)
    {u : Fin n → ℝ} (hu : Centred m u)
    (hΔ : 0 < lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)) :
    ∑ x, u x * a x =
      (lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)) *
        ∑ x, normalizedScore m a x * u x := by
  let I := inside n m
  let μ := lin a I / (m : ℝ)
  let ν := lin a Iᶜ / (n - m : ℕ)
  have e (x : Fin n) : (ν - μ) * normalizedScore m a x = a x - if x.val < m then μ else ν := by
    change (ν - μ) * ((a x - if x.val < m then μ else ν) / (ν - μ)) = _
    exact mul_div_cancel₀ _ (show ν - μ ≠ 0 from hΔ.ne')
  have means : ∑ x, (if x.val < m then μ else ν) * u x = 0 := by
    rw [split_sides (m := m)]
    have insideE : (∑ x ∈ I, (if x.val < m then μ else ν) * u x) = ∑ x ∈ I, μ * u x :=
      sum_congr rfl fun x hx => by rw [ite_eq_left (mem_inside.mp hx)]
    have outsideE : (∑ x ∈ Iᶜ, (if x.val < m then μ else ν) * u x) = ∑ x ∈ Iᶜ, ν * u x :=
      sum_congr rfl fun x hx => by rw [ite_eq_right (fun h => (mem_compl.mp hx) (mem_inside.mpr h))]
    change (∑ x ∈ I, _) + (∑ x ∈ Iᶜ, _) = _
    rw [insideE, outsideE, ← mul_sum, ← mul_sum]
    change μ * lin u I + ν * lin u Iᶜ = _
    rw [hu.1, hu.2]
    ring
  change _ = (ν - μ) * _
  rw [mul_sum]
  simp only [← mul_assoc, e, sub_mul, sum_sub_distrib, means, sub_zero]
  exact sum_congr rfl fun x _ => mul_comm _ _

set_option maxHeartbeats 800000 in
/-- From the covariance approximation to the squared norm and the
distance in coefficients in Lemma 61. The cutoff moment controls
the normalized score norm through its pairing with itself. -/
theorem cutoff_projection_norm {n m d K : ℕ} (hm : 1 < m) (hN : 1 < n - m)
    (T : Equiv.Perm (Fin n) → ℝ) {c : Fin n → ℝ} (hc : Centred m c)
    {V W ρ α k e τ θ : ℝ} (hρ : 0 < ρ) (hk : ρ ≤ k)
    (he : 0 ≤ e) (hτ : 0 ≤ τ) (hθ : 0 ≤ θ)
    (hV : V = vfac m (start n m d K ∩ inside n m).card)
    (hW : W = vfac (n - m) (start n m d K \ inside n m).card)
    (vi : ρ ≤ V) (vo : ρ ≤ W)
    (nearI : |V - α| ≤ θ) (nearO : |W - α| ≤ θ)
    (near : |k - α| ≤ θ)
    (moment : avg n m (fun σ => (T σ) ^ 2) ≤ τ ^ 2)
    (cov : ∀ u : Fin n → ℝ, Centred m u →
      |avg n m (fun σ => T σ * lin u (chain m d σ K)) - k * ∑ x, c x * u x| ≤
        e * √(normSq u)) :
    √(normSq c) ≤ (τ + e) / ρ ∧
      ρ * √(normSq (fun x => proj m T (start n m d K) x - c x)) ≤
        e + 3 * θ * ((τ + e) / ρ) := by
  let R := √(normSq c)
  have hnorm : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _
  have r0 : 0 ≤ R := Real.sqrt_nonneg _
  have r2 : R ^ 2 = normSq c := Real.sq_sqrt hnorm
  have τR : |avg n m (fun σ => T σ * lin c (chain m d σ K))| ≤ τ * R := by
    have C := Real.sqrt_le_sqrt (avg_mul_sq_le (m := m) T (fun σ => lin c (chain m d σ K)))
    rw [Real.sqrt_sq_eq_abs] at C
    apply C.trans
    apply (Real.sqrt_le_left (mul_nonneg hτ r0)).mpr
    rw [mul_pow, r2]
    exact mul_le_mul moment (chain_score_variance hm hN hc K)
      (avg_nonneg fun _ _ => sq_nonneg _) (sq_nonneg τ)
  have own := cov c hc
  have own' : |avg n m (fun σ => T σ * lin c (chain m d σ K)) - k * R ^ 2| ≤ e * R := by
    rw [r2]
    simpa only [R, normSq, sq] using own
  have b : √(normSq c) ≤ (τ + e) / ρ := by
    change R ≤ _
    apply (le_div_iff₀ hρ).mpr
    rcases eq_or_lt_of_le r0 with h | hp
    · rw [← h, zero_mul]
      positivity
    · have sum : k * R ^ 2 ≤ (τ + e) * R := by
        linarith only [(abs_le.mp τR).2, (abs_le.mp own').1]
      have le := (mul_le_mul_of_nonneg_right hk (sq_nonneg R)).trans sum
      apply le_of_mul_le_mul_right _ hp
      convert le using 1 <;> ring
  refine ⟨b, ?_⟩
  have cov' (u : Fin n → ℝ) (hu : Centred m u) :
      |avg n m (fun σ => T σ * lin u (σ • start n m d K)) - α * ∑ x, c x * u x| ≤
        (e + θ * R) * √(normSq u) := by
    let P := ∑ x, c x * u x
    have cs := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ c u)
    rw [Real.sqrt_sq_eq_abs] at cs
    change |P| ≤ √(normSq c * normSq u) at cs
    rw [Real.sqrt_mul hnorm] at cs
    simp only [← chain_eq]
    change |avg n m (fun σ => T σ * lin u (chain m d σ K)) - α * P| ≤ _
    rw [show α * P = k * P - (k - α) * P by ring, sub_sub_eq_add_sub,
      show avg n m (fun σ => T σ * lin u (chain m d σ K)) + (k - α) * P - k * P =
        (avg n m (fun σ => T σ * lin u (chain m d σ K)) - k * P) + (k - α) * P by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc θ]
    exact add_le_add (cov u hu)
      (mul_le_mul near cs (abs_nonneg _) hθ)
  subst V
  subst W
  have h := projection_from_layer_covariance hm hN (start n m d K) T hc hρ hθ
    (show 0 ≤ e + θ * R by positivity) vi vo nearI nearO cov'
  refine h.trans ?_
  change e + θ * R + 2 * θ * R ≤ _
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 3 * θ by positivity)]

end Last
