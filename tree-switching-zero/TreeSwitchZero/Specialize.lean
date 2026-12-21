module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Scalar denominator removal in Wu–Yang Lemma 4.2. The alternative
representations can differ for each bad prime. No UFD instance is needed. -/

namespace TreeSwitchZero
variable {P K L : Type} [CommRing P] [Field K] [Field L]
  (f : P →+* K) (ev : P →+* L) (t : K)

def Clears (d : P) : Prop := ∃ n, f d * t = f n

lemma remove_prime (hf : Function.Injective f) {p d e : P}
    (hp : Prime p) (he : ¬p ∣ e)
    (hd : Clears f t (p * d)) (alt : Clears f t e) : Clears f t d := by
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := alt
  have eq : a * e = p * (d * b) := by
    apply hf
    rw [map_mul, ← ha, map_mul, map_mul, map_mul, ← hb]
    ring
  obtain ⟨c, hc⟩ := (hp.dvd_or_dvd (show p ∣ a * e from ⟨_, eq⟩)).resolve_right he
  refine ⟨c, mul_left_cancel₀ (show f p ≠ 0 from fun hz => hp.ne_zero (hf (hz.trans (map_zero f).symm))) ?_⟩
  rw [← mul_assoc, ← map_mul, ha, hc, map_mul]

/-- Starting with a denominator factored into exchange factors, eliminate
each factor vanishing at the origin by using an order avoiding that factor. -/
theorem regular_at_zero (hf : Function.Injective f) (ps : List P)
    (start : Clears f t ps.prod)
    (avoid : ∀ p ∈ ps, ev p = 0 → Prime p ∧ ∃ e, ¬p ∣ e ∧ Clears f t e) :
    ∃ d, ev d ≠ 0 ∧ Clears f t d := by
  suffices ∀ q : P, ev q ≠ 0 → Clears f t (ps.prod * q) → ∃ d, ev d ≠ 0 ∧ Clears f t d from
    this 1 (by simp) (by simpa using start)
  clear start
  induction ps with
  | nil =>
    intro q hq hd
    exact ⟨q, hq, by simpa using hd⟩
  | cons p ps ih =>
    intro q hq hd
    rw [List.prod_cons, mul_assoc] at hd
    specialize ih (fun a ha => avoid a (List.mem_cons_of_mem _ ha))
    by_cases hp : ev p = 0
    · obtain ⟨pr, e, he, alt⟩ := avoid p (by simp) hp
      exact ih q hq (remove_prime f t hf pr he hd alt)
    · exact ih (p*q) (by rw [map_mul]; exact mul_ne_zero hp hq)
        (by rwa [mul_left_comm])

/-- The last scalar cancellation in Theorem 2.4 once a polynomial primitive
has been obtained and evaluated. -/
theorem specialize_identity {M : Type} [AddCommGroup M] [Module L M]
    (g d₀ : M →ₗ[L] M) (a b c : M) (δ : L) (hδ : δ ≠ 0)
    (h : δ • a - g b = d₀ c) :
    a - g (δ⁻¹ • b) = d₀ (δ⁻¹ • c) := by
  rw [map_smul, map_smul, ← h, smul_sub, inv_smul_smul₀ hδ]

end TreeSwitchZero
