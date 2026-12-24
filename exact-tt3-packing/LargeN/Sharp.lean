module

public import Mathlib

@[expose] public section

/-! Yuster's balanced cyclic construction (math/0304180).
Vertex j has exactly ⌊j/3⌋ earlier vertices in its residue class. -/
open Finset
namespace LargeN
variable {n : ℕ}

/-- Cyclic between residue classes, increasing within each class. -/
def cyclicThirds (i j : Fin n) : Prop :=
  (i.val % 3 = j.val % 3 ∧ i.val < j.val) ∨ (i.val + 1) % 3 = j.val % 3

theorem cyclicThirds_tour (n : ℕ) :
    (∀ i : Fin n, ¬ cyclicThirds i i) ∧
    ∀ i j : Fin n, i ≠ j → (cyclicThirds i j ↔ ¬ cyclicThirds j i) := by
  unfold cyclicThirds
  constructor
  · intro i
    omega
  intro i j h
  omega

private lemma internalPair {T : Finset (Fin n)}
    (ht : ∃ x y z, cyclicThirds x y ∧ cyclicThirds y z ∧ cyclicThirds x z ∧ T = {x,y,z}) :
    ∃ i j : Fin n, i ∈ T ∧ j ∈ T ∧ i.val < j.val ∧ i.val % 3 = j.val % 3 := by
  obtain ⟨x,y,z,a,b,c,rfl⟩ := ht
  rcases a with a|a
  · exact ⟨x,y,by simp,by simp,a.2,a.1⟩
  rcases b with b|b
  · exact ⟨y,z,by simp,by simp,b.2,b.1⟩
  rcases c with c|c
  · exact ⟨x,z,by simp,by simp,c.2,c.1⟩
  omega

private lemma countThirds (n : ℕ) :
    ((∑ j ∈ range n, j / 3 : ℕ) : ℤ) = ⌈(n : ℝ) * (n - 3) / 6⌉ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [sum_range_succ, Int.ceil_eq_iff]
    | n+3 =>
      have prev := ih n (by omega)
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have step : n / 3 + (n+1) / 3 + (n+2) / 3 = n := by omega
      rw [add_assoc, add_assoc, ← add_assoc (n/3), step, Nat.cast_add, prev]
      push_cast
      rw [show ((n : ℝ) + 3) * (↑n + 3 - 3) / 6 =
        (n : ℝ) * (n - 3) / 6 + n by ring, Int.ceil_add_natCast]

/-- Encode a chosen internal arc i < j by (j, ⌊i/3⌋). -/
theorem cyclicThirds_bound (P : Finset (Finset (Fin n)))
    (ht : ∀ T ∈ P, ∃ x y z, cyclicThirds x y ∧ cyclicThirds y z ∧
      cyclicThirds x z ∧ T = {x,y,z})
    (hd : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → #(T ∩ U) ≤ 1) :
    (#P : ℤ) ≤ ⌈(n : ℝ) * (n - 3) / 6⌉ := by
  classical
  choose i j hi hj hlt hmod using fun T : ↥P => internalPair (ht T T.property)
  let A := (range n).sigma fun k => range (k / 3)
  let f : ↥P → ↥A := fun T => ⟨⟨(j T).val, (i T).val / 3⟩, by
    simp only [A, mem_sigma, mem_range]
    have h := hlt T
    have g := hmod T
    exact ⟨(j T).isLt, by omega⟩⟩
  have inj : Function.Injective f := by
    intro T U e
    have a : (j T).val = (j U).val := congrArg (fun s : ↥A => s.val.1) e
    have b : (i T).val / 3 = (i U).val / 3 := congrArg (fun s : ↥A => s.val.2) e
    have hj' : j T = j U := Fin.ext a
    have hi' : i T = i U := by
      have h := hmod T
      have g := hmod U
      omega
    by_contra h
    have small := hd T T.property U U.property (fun he => h (Subtype.ext he))
    have sub : {i T, j T} ⊆ T.val ∩ U.val := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
      exact ⟨⟨hi T, by rw [hi']; exact hi U⟩, hj T, by rw [hj']; exact hj U⟩
    have ne : i T ≠ j T := by have := hlt T; omega
    simpa [ne] using (card_le_card sub).trans small
  have le := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, A, card_sigma, card_range] at le
  rw [← countThirds]
  exact_mod_cast le

end LargeN
