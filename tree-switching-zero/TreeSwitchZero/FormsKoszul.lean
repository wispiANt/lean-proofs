module

public import TreeSwitchZero.Twisted

@[expose] public section


/-! Wu–Yang (12) in the last two degrees of the projective chart.
A substitution for a subset of the independent coordinates gives both
the kernel of substitution and the relations among the coordinates.
The elementary substitution test only needs to be checked on generators. -/

namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial
noncomputable section
variable {J R : Type} [CommRing R]

def Combination (s : Finset J) (z : J → R) (x : R) : Prop :=
  ∃ u : J → R, x = ∑ j ∈ s, z j * u j

lemma Combination.zero (s : Finset J) (z : J → R) : Combination s z 0 :=
  ⟨0, by simp⟩

lemma Combination.add {s : Finset J} {z : J → R} {x y : R}
    (hx : Combination s z x) (hy : Combination s z y) : Combination s z (x+y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u+v, by simp [mul_add, sum_add_distrib]⟩

lemma Combination.mul {s : Finset J} {z : J → R} {x : R}
    (hx : Combination s z x) (y : R) : Combination s z (x*y) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨fun i => u i * y, by simp [sum_mul, mul_assoc]⟩

structure Coordinates (z : J → R) where
  sub : Finset J → R →+* R
  kill : ∀ s i, i ∈ s → sub s (z i) = 0
  free : ∀ s i, i ∉ s → sub s (z i) ≠ 0
  kernel : ∀ s x, sub s x = 0 → Combination s z x

variable {ι K : Type} [CommRing K]

lemma kernel_on_generators (s : Finset J) (z : J → MvPolynomial ι K)
    (p : MvPolynomial ι K →+* MvPolynomial ι K)
    (hc : ∀ c, p (C c) = C c)
    (hx : ∀ a, Combination s z (X a - p (X a))) (x : MvPolynomial ι K) (h : p x = 0) :
    Combination s z x := by
  suffices hall : ∀ y, Combination s z (y - p y) by simpa [h] using hall x
  intro y
  induction y using MvPolynomial.induction_on with
  | C c => rw [hc, sub_self]; exact .zero _ _
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact ha.add hb
  | mul_X a i ha =>
    rw [map_mul, show a * X i - p a * p (X i) =
      (a - p a) * X i + (X i - p (X i)) * p a by ring]
    exact (ha.mul _).add ((hx i).mul _)

theorem Coordinates.syzygy [IsDomain R] {z : J → R} (c : Coordinates z)
    (s : Finset J) (x : J → R) (h : ∑ i ∈ s, z i * x i = 0) :
    ∃ B : J → J → R, ∀ i ∈ s, x i = ∑ j ∈ s, z j * (B i j - B j i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    have hv := congrArg (c.sub s) h
    rw [map_add, map_sum, map_mul, map_zero, sum_eq_zero (fun j hj => by
      rw [map_mul, c.kill s j hj, zero_mul]), add_zero] at hv
    obtain ⟨u, hu⟩ := c.kernel s (x i) ((mul_eq_zero.mp hv).resolve_left (c.free s i hi))
    obtain ⟨B, hB⟩ := ih (fun j => x j + z i * u j) (by
      rw [hu, mul_sum] at h
      simp only [mul_add, sum_add_distrib, mul_left_comm (z i)] at h ⊢
      exact (add_comm _ _).trans h)
    refine ⟨fun a b => if a = i then u b else if b = i then 0 else B a b, ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · rw [sum_insert hi, sub_self, mul_zero, zero_add, hu]
      exact sum_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    · have hai := ne_of_mem_of_not_mem ha hi
      rw [sum_insert hi]
      have hs : ∑ j ∈ s, z j * ((if a = i then u j else if j = i then 0 else B a j) -
          (if j = i then u a else if a = i then 0 else B j a)) = x a + z i * u a := by
        rw [hB a ha]
        exact sum_congr rfl fun j hj => by simp [hai, ne_of_mem_of_not_mem hj hi]
      rw [hs]
      simp [hai]

end
end TreeSwitchZero.Residue.Forms
