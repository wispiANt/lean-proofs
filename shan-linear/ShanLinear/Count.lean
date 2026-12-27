module

public import ShanLinear.Overlap
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace ShanLinear
open Finset

/-- The saving per independent host, with denominators cleared. -/
theorem local_saving :
    2^21 * 307^18 < 18^18 * Nat.choose 307 18 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

private theorem extend {a n m : ℕ} (h : a ≤ n.factorial) (hn : n ≤ m) :
    a * n ^ (m - n) ≤ m.factorial :=
  (Nat.mul_le_mul_right _ h).trans (Nat.factorial_mul_pow_sub_le_factorial hn)

private theorem bound_choose (n k a b : ℕ) (hn : n ≤ 2^25)
    (hf : 2^a ≤ Nat.factorial k) (he : 25*k = a+b) : Nat.choose n k ≤ 2^b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := a))
  calc
    2^a * Nat.choose n k ≤ Nat.factorial k * Nat.choose n k := Nat.mul_le_mul_right _ hf
    _ = Nat.descFactorial n k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n^k := Nat.descFactorial_le_pow _ _
    _ ≤ (2^25)^k := Nat.pow_le_pow_left hn _
    _ = 2^a * 2^b := by rw [← Nat.pow_mul, ← Nat.pow_add, he]

/-- Dyadic intervals give a purely integer substitute for the exponential
estimate on the binomial coefficient. -/
theorem candidates : Nat.choose 29028692 5272 ≤ 2^79080 := by
  have h₀ : 1 ≤ Nat.factorial 256 := Nat.factorial_pos _
  have h₁ := extend h₀ (by decide : 256 ≤ 512)
  have h₂ := extend h₁ (by decide : 512 ≤ 1024)
  have h₃ := extend h₂ (by decide : 1024 ≤ 2048)
  have h₄ := extend h₃ (by decide : 2048 ≤ 4096)
  have h₅ := extend h₄ (by decide : 4096 ≤ 5272)
  have hf : 2^52720 ≤ Nat.factorial 5272 := le_trans (by decide +kernel) h₅
  exact bound_choose 29028692 5272 52720 79080 (by decide) hf (by decide)

variable {Ω A : Type}

private theorem cross_bound {a b c k l : ℕ} (ge : b ≤ a)
    (hu : a * 2^k ≤ c * b) (sc : c ≤ 2^l) (lt : l < k) (pos : 0 < b) : False := by
  apply Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) pos)
  rw [Nat.mul_comm (2^k)]
  exact (Nat.mul_le_mul_right _ ge).trans (hu.trans (Nat.mul_le_mul_right b sc))

private theorem scaled_union [DecidableEq Ω] (bad : A → Finset Ω)
    (S : Finset A) (k n : ℕ) (h : ∀ a ∈ S, (bad a).card * k ≤ n) :
    (S.biUnion bad).card * k ≤ S.card * n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h₁ := h a (mem_insert_self a S)
    have h₂ := ih (fun b hb => h b (mem_insert_of_mem hb))
    rw [biUnion_insert, card_insert_of_notMem ha, Nat.succ_mul]
    apply (Nat.mul_le_mul_right k (card_union_le _ _)).trans
    rw [Nat.add_mul, Nat.add_comm _ n]
    exact Nat.add_le_add h₁ h₂

/-- Apply the union bound over all 5272-element subsets of the vertex type.
The common denominator is the number of placements. -/
theorem avoid [Fintype Ω] [Nonempty Ω] {V : Type} [Fintype V]
    (nv : Fintype.card V = 29028692) (bad : Finset V → Finset Ω)
    (k : ℕ) (hk : 79080 < k)
    (h : ∀ T, T.card = 5272 → (bad T).card * 2^k ≤ Fintype.card Ω) :
    ∃ w : Ω, ∀ T, T.card = 5272 → w ∉ bad T := by
  classical
  let S := powersetCard 5272 (univ : Finset V)
  have sc : S.card ≤ 2^79080 := by
    unfold S
    rw [card_powersetCard, card_univ, nv]
    exact candidates
  have hu := scaled_union bad S (2^k) (Fintype.card Ω)
    (fun T ht => h T (mem_powersetCard.mp ht).2)
  have lt : (S.biUnion bad).card < (univ : Finset Ω).card := by
    rw [card_univ]
    by_contra! ge
    exact cross_bound ge hu sc hk Fintype.card_pos
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨w, fun T ht hwT => hw (mem_biUnion.mpr
    ⟨T, mem_powersetCard.mpr ⟨subset_univ _, ht⟩, hwT⟩)⟩

end ShanLinear
