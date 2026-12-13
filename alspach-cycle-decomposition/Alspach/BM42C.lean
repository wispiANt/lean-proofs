module

public import Alspach.BM42
public import Alspach.BFMOdd

@[expose] public section

/-!
# `C_s × C_3` into two Hamilton cycles when `3 ∤ s` (BM Lemma 2.2, cyclic case)

For `gcd(s, 3) = 1`, the Chinese remainder map `ZMod (s * 3) ≃+* ZMod s × ZMod 3`, followed by
`x ↦ 3⁻¹ x` on the first factor, sends the circulant `⟨{3, s}⟩_{3s}` onto the torus. `Alspach.bfm`
(Bermond-Favaron-Maheo, cyclic) splits the circulant into two Hamilton cycles.

The case `3 ∣ s` (a non-cyclic group) stays a named hypothesis (`BMThm.TorusHamNoncyclic`).
-/

namespace Alspach
namespace BM42C

open Finset BM42

variable {s : ℕ} [NeZero s]

theorem card_torus_le : (torus s).card ≤ s * 3 + s * 3 := by
  unfold torus
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  all_goals
    exact card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_prod, ZMod.card, ZMod.card]))

theorem torusHam_coprime (hs : s % 2 = 1) (hs3 : 3 ≤ s) (hc : s % 3 ≠ 0) : TorusHam s := by
  haveI : NeZero (s * 3) := ⟨by omega⟩
  have hcop : Nat.Coprime s 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
  have hg : Nat.gcd (Nat.gcd 3 s) (s * 3) = 1 := by
    rw [show Nat.gcd 3 s = 1 from Nat.Coprime.symm hcop, Nat.gcd_one_left]
  obtain ⟨H1, H2, hD, l1, l2⟩ := bfm (n := s * 3) (a := 3) (b := s) (by norm_num) (by omega)
    (by omega) (by omega) (by omega) hg
  let φ := ZMod.chineseRemainder hcop
  let w : ZMod s := ((3 : ℕ) : ZMod s)⁻¹
  have hw : ((3 : ℕ) : ZMod s) * w = 1 := ZMod.coe_mul_inv_eq_one 3 (Nat.Coprime.symm hcop)
  let ψ : ZMod (s * 3) → TV s := fun z => (w * (φ z).1, (φ z).2)
  have hψ : Function.Injective ψ := by
    intro z z' h
    have h1 : w * (φ z).1 = w * (φ z').1 := by have := congrArg Prod.fst h; exact this
    have h2 : (φ z).2 = (φ z').2 := by have := congrArg Prod.snd h; exact this
    have h1' : (φ z).1 = (φ z').1 := by
      linear_combination ((3 : ℕ) : ZMod s) * h1 + ((φ z').1 - (φ z).1) * hw
    exact φ.injective (Prod.ext h1' h2)
  have φ3 : φ ((3 : ℕ) : ZMod (s * 3)) = (((3 : ℕ) : ZMod s), 0) := by
    rw [map_natCast]
    exact Prod.ext (Prod.fst_natCast 3) (by rw [Prod.snd_natCast]; exact ZMod.natCast_self 3)
  have φs : φ ((s : ℕ) : ZMod (s * 3)) = (0, ((s : ℕ) : ZMod 3)) := by
    rw [map_natCast]
    exact Prod.ext (by rw [Prod.fst_natCast]; exact ZMod.natCast_self s) (Prod.snd_natCast s)
  have ψ3 : ∀ z, ψ (z + ((3 : ℕ) : ZMod (s * 3))) = ((ψ z).1 + 1, (ψ z).2) := by
    intro z
    show (w * (φ (z + _)).1, (φ (z + _)).2) = (w * (φ z).1 + 1, (φ z).2)
    rw [map_add, φ3]
    refine Prod.ext ?_ ?_
    · show w * ((φ z).1 + ((3 : ℕ) : ZMod s)) = w * (φ z).1 + 1
      linear_combination hw
    · show (φ z).2 + 0 = (φ z).2
      rw [add_zero]
  have ψs : ∀ z, ψ (z + ((s : ℕ) : ZMod (s * 3))) = ((ψ z).1, (ψ z).2 + ((s : ℕ) : ZMod 3)) := by
    intro z
    show (w * (φ (z + _)).1, (φ (z + _)).2) = (w * (φ z).1, (φ z).2 + _)
    rw [map_add, φs]
    refine Prod.ext ?_ rfl
    show w * ((φ z).1 + 0) = w * (φ z).1
    rw [add_zero]
  have hs3' : ((s : ℕ) : ZMod 3) = 1 ∨ ((s : ℕ) : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod s 3]
    rcases (show s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h <;> rw [h]
    · exact Or.inl Nat.cast_one
    · first
      | exact Or.inr Nat.cast_ofNat
      | exact Or.inr rfl
      | (right; decide)
  -- the image of the circulant is the torus
  have hsub : (circulant (s * 3) {3, s}).image (Sym2.map ψ) ⊆ torus s := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨_, z, d, hd, rfl⟩ := mem_circulant.1 he0
    rw [Sym2.map_mk]
    rcases Finset.mem_insert.1 hd with rfl | hd
    · rw [ψ3]; exact hor_mem _ _
    · rw [Finset.mem_singleton.1 hd, ψs]
      rcases hs3' with h | h <;> rw [h]
      · exact ver_mem _ _
      · have := ver_mem (ψ z).1 ((ψ z).2 + 2)
        rwa [show (ψ z).2 + 2 + 1 = (ψ z).2 by
          rw [add_assoc, show (2 : ZMod 3) + 1 = 0 by decide, add_zero], Sym2.eq_swap] at this
  have hcard : (torus s).card ≤ ((circulant (s * 3) {3, s}).image (Sym2.map ψ)).card := by
    rw [card_image_of_injective _ (Sym2.map.injective hψ)]
    rw [card_circulant (n := s * 3) (S := {3, s}) (by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · omega
      · rw [Finset.mem_singleton.1 hd]; omega)]
    rw [Finset.card_pair_eq_two_iff.2 (by omega)]
    have := card_torus_le (s := s)
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hD' := hD.map hψ
  rw [heq] at hD'
  refine ⟨H1.map ψ, H2.map ψ, by rw [List.length_map, l1, mul_comm],
    by rw [List.length_map, l2, mul_comm], ?_⟩
  first
  | exact hD'
  | simpa using hD'

end BM42C
end Alspach
