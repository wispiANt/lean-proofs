module

public import Plagne.Main

@[expose] public section


/-! # From Wang's inequality (1.2) in odd order to the full conjecture

`WangIneq G` is Wang's (1.2) (Lev's Conjecture 4.1), in the pointwise form of
`Bajnok.wang_proposition_2_1`: for nonempty `A, B` and every `z ∈ A + B`,
`|A| + |B| ≤ |A +̂ B| + 2 + #{x ∈ A | z - x ∈ B}`. Wang, arXiv:2612.06900v1, Proposition 6.1,
asserts it for every finite abelian group of odd order. It is not formalized here.
-/

open Finset
open scoped Pointwise

namespace Plagne

universe w

/-- Wang's inequality (1.2), pointwise form. -/
def WangIneq (G : Type*) [AddCommGroup G] [DecidableEq G] : Prop :=
  ∀ A B : Finset G, ∀ z ∈ A + B,
    A.card + B.card ≤ (((A ×ˢ B).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2).card + 2 +
      (A.filter fun x => z - x ∈ B).card

lemma two_torsion_trivial {G : Type*} [AddCommGroup G] [Finite G] (ho : Odd (Nat.card G))
    {y : G} (h : y + y = 0) : y = 0 := by
  have h1 : addOrderOf y ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h)
  have h2 : addOrderOf y ∣ Nat.card G := addOrderOf_dvd_natCard y
  have : addOrderOf y = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact h
    · rw [h] at h2; exact absurd (even_iff_two_dvd.mpr h2) (Nat.not_even_iff_odd.mpr ho)
  exact AddMonoid.addOrderOf_eq_one_iff.mp this

theorem P_of_wangIneq {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (ho : Odd (Nat.card G)) (hW : WangIneq G) : P G := by
  intro A hA
  have hm := card_pos.mpr hA
  have hu := u_le_two_mul (Nat.card G) hm
  by_cases hD : A + A ⊆ rs A
  · have := u_le_card_add hA
    have := card_le_card hD
    omega
  obtain ⟨z, hz, hzr⟩ := not_subset.mp hD
  have w := hW A A z hz
  have e : (((A ×ˢ A).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2) = rs A := by
    ext y; rw [mem_rs]; simp [and_assoc]
  rw [e] at w
  have rep : (A.filter fun x => z - x ∈ A).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    have dx : x + x = z := by
      by_contra ne
      exact hzr (mem_rs.mpr ⟨x, hx.1, z - x, hx.2,
        fun e => ne (by nth_rewrite 2 [e]; abel), by abel⟩)
    have dy : y + y = z := by
      by_contra ne
      exact hzr (mem_rs.mpr ⟨y, hy.1, z - y, hy.2,
        fun e => ne (by nth_rewrite 2 [e]; abel), by abel⟩)
    have : x - y = 0 := two_torsion_trivial ho (by
      calc x - y + (x - y) = (x + x) - (y + y) := by abel
        _ = 0 := by rw [dx, dy, sub_self])
    exact sub_eq_zero.mp this
  omega

/-- The full conjecture, conditional on Wang's inequality in groups of odd order. -/
theorem plagne_of_wang_sInf
    (hW : ∀ (H : Type w) [AddCommGroup H] [Finite H] [DecidableEq H], Odd (Nat.card H) →
      WangIneq H)
    (G : Type w) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    sInf {r | ∃ A : Finset G, A.card = m ∧ (A + A).card = r} ≤
      sInf {r | ∃ A : Finset G, A.card = m ∧ (A.offDiag.image fun p => p.1 + p.2).card = r} + 2 :=
  plagne_of_odd (fun H _ _ ho => by classical exact P_of_wangIneq ho (hW H ho)) G m h1 h2

end Plagne
