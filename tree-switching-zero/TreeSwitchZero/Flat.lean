module

public import TreeSwitchZero.Specialize

@[expose] public section


/-! Wu and Yang, arXiv:2612.29378v1, Lemma 4.2. Independent parameters
distinguish all nonempty sets of labels, including parallel labels. -/

namespace TreeSwitchZero.Exchange
open MvPolynomial Finset

variable {A : Type} [DecidableEq A] {K : Type} [Field K]

noncomputable def weight (K : Type) [Field K] (F : Finset A) : MvPolynomial A K :=
  ∑ a ∈ F, X a

lemma point (i : A) (G : Finset A) :
    eval (fun a => if a = i then (1 : K) else 0) (weight K G) =
      if i ∈ G then 1 else 0 := by
  simp [weight]

omit [DecidableEq A] in
lemma origin (F : Finset A) : eval (fun _ => (0 : K)) (weight K F) = 0 := by
  simp [weight]

/-- Subtract the entire weight from one parameter in F. The kernel of
this substitution is the principal ideal of the weight. -/
theorem prime_weight {F : Finset A} (hF : F.Nonempty) : Prime (weight K F) := by
  obtain ⟨i, hi⟩ := hF
  let y := fun a : A => X a - if a = i then weight K F else 0
  have hz : aeval y (weight K F) = 0 := by
    simp [weight, y, sum_sub_distrib, hi]
  have sub (p : MvPolynomial A K) : weight K F ∣ p - aeval y p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add ha hb
    | mul_X a j ha =>
      rw [map_mul, aeval_X]
      have h : weight K F ∣ X j - y j := by
        by_cases hj : j = i <;> simp [y, hj]
      rw [show a * X j - aeval y a * y j =
        (a - aeval y a) * X j + aeval y a * (X j - y j) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right h _)
  have ker (p) : weight K F ∣ p ↔ aeval y p = 0 := by
    constructor
    · rintro ⟨r, rfl⟩
      rw [map_mul, hz, zero_mul]
    · intro h
      simpa [h] using sub p
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := point (K := K) i F
    rw [h, map_zero, ite_eq_left hi] at this
    exact zero_ne_one this
  · intro h
    exact (h.map (aeval y)).ne_zero hz
  · intro a b h
    simpa only [ker, map_mul, mul_eq_zero] using h

/-- A shifted weight can contain the prime for F only when its shift
vanishes and the two sets coincide. -/
theorem weight_dvd {F G : Finset A} (hG : G.Nonempty)
    (k : K) (h : weight K F ∣ weight K G + C k) : k = 0 ∧ G = F := by
  have test (z : A → K) (hz : eval z (weight K F) = 0) :
      eval z (weight K G) + k = 0 := by
    obtain ⟨q, hq⟩ := h
    have := congrArg (eval z) hq
    simpa [hz] using this
  have hk := test _ (origin F)
  rw [origin, zero_add] at hk
  subst k
  refine ⟨rfl, ?_⟩
  have sub : G ⊆ F := by
    intro i hi
    by_contra hnot
    have := test _ ((point (K := K) i F).trans (ite_eq_right hnot))
    rw [point, ite_eq_left hi, add_zero] at this
    exact one_ne_zero this
  refine Subset.antisymm sub ?_
  obtain ⟨i, hi⟩ := hG
  intro j hj
  by_contra hjg
  let z := fun a : A => (if a = i then (1 : K) else 0) - (if a = j then 1 else 0)
  have pair (H : Finset A) : eval z (weight K H) =
      (if i ∈ H then 1 else 0) - (if j ∈ H then 1 else 0) := by
    simp [weight, z, sum_sub_distrib]
  have := test z (by rw [pair, ite_eq_left (sub hi), ite_eq_left hj, sub_self])
  rw [pair, ite_eq_left hi, ite_eq_right hjg, sub_zero, add_zero] at this
  exact one_ne_zero this

end TreeSwitchZero.Exchange
