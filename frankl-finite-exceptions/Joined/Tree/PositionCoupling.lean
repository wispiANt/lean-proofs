module

public import Joined.Tree.PermutationExchange

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Two deterministic position sets of the same size can be coupled by
using one uniform order. The expected change of a shifted test is at
most the one-exchange bound times the number of changed positions. -/
theorem permuted_positions_coupling {m k : ℕ} {A B : Row m}
    (hA : A ∈ slice m k) (hB : B ∈ slice m k)
    (hm : 2 ≤ m) (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ : 0 < ρ) (hd : ρ*m ≤ (m : ℝ)-k)
    (f : Row m → ℝ) (hbound : ∀ X ∈ slice m k, |f X| ≤ 1)
    (hshift : ∀ X ∈ slice m k, ∀ a ∈ X, ∀ b ∉ X, a < b →
      f X ≤ f (rightShift X a b)) :
    (𝔼 π : Equiv.Perm (Fin m), |f (π • A) - f (π • B)|) ≤
      ((A \ B).card : ℝ) * ((2*Real.sqrt 2)/(ρ*Real.sqrt k)) := by
  let c : ℝ := (2*Real.sqrt 2)/(ρ*Real.sqrt k)
  generalize he : (A \ B).card = d
  induction d using Nat.strong_induction_on generalizing A with
  | ind d ih =>
    by_cases hd' : d = 0
    · have hab : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (he.trans hd'))
      have hcard : A.card = B.card := ((mem_powersetCard.mp hA).2).trans (mem_powersetCard.mp hB).2.symm
      have h := eq_of_subset_of_card_le hab hcard.symm.le
      simp [h,hd']
    · obtain ⟨x,hx⟩ : (A \ B).Nonempty := card_pos.mp (he ▸ Nat.pos_of_ne_zero hd')
      have hcard : (A \ B).card = (B \ A).card :=
        card_sdiff_comm (((mem_powersetCard.mp hA).2).trans (mem_powersetCard.mp hB).2.symm)
      obtain ⟨y,hy⟩ : (B \ A).Nonempty := card_pos.mp (hcard ▸ (he ▸ Nat.pos_of_ne_zero hd'))
      have hx' := mem_sdiff.mp hx
      have hy' := mem_sdiff.mp hy
      let T := insert y (A.erase x)
      have hT : T ∈ slice m k := by
        refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
        rw [card_insert_of_notMem (fun h => hy'.2 (erase_subset _ _ h)),card_erase_of_mem hx'.1,
          (mem_powersetCard.mp hA).2]
        omega
      have hE : T \ B = (A \ B).erase x := by
        ext z
        simp only [T, mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨hz,hzb⟩
          exact ⟨(hz.resolve_left fun h => hzb (h ▸ hy'.1)).1,
            (hz.resolve_left fun h => hzb (h ▸ hy'.1)).2,hzb⟩
        · rintro ⟨hn,hza,hzb⟩
          exact ⟨Or.inr ⟨hn,hza⟩,hzb⟩
      have hdT : (T \ B).card = d-1 := by rw [hE,card_erase_of_mem hx,he]
      have hswap := fixed_position_exchange_bound hA hx'.1 hy'.2 hm hk hkm ρ hρ hd f hbound hshift
      have hrest := ih (d-1) (by omega) hT hdT
      change (𝔼 π : Equiv.Perm (Fin m), |f (π • A) - f (π • B)|) ≤ (d : ℝ)*c
      calc
        _ ≤ (𝔼 π : Equiv.Perm (Fin m),
            (|f (π • A) - f (π • T)| + |f (π • T) - f (π • B)|)) := by
          refine expect_le_expect fun π _ => ?_
          convert abs_add_le (f (π • A)-f (π • T)) (f (π • T)-f (π • B)) using 2
          ring
        _ ≤ c + (↑(d-1) : ℝ)*c := by
          rw [expect_add_distrib]
          exact add_le_add hswap hrest
        _ = _ := by
          rw [Nat.cast_sub (by omega),Nat.cast_one]
          ring

end WindowTree
