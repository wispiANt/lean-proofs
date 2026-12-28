module

public import Joined.Tree.BlockNesting

@[expose] public section

open Finset Window

namespace WindowTree

/-- At a non-root merge, every pair of admissible child offsets fits
in the same two orders. The in-part upper offsets and out-part lower
offsets are covered by the common clip width. -/
theorem greedy_room_of_group_size (r a b K g L M m N : ℕ)
    (hab : 5*(a+b) ≤ 3*r) (hLM : L ≤ M)
    (hMK : 8*M ≤ K) (hMg : 8*M ≤ g) (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (z w : ℤ) (hz : z ∈ Icc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L)) :
    let s := (((a*K : ℕ) : ℤ)+z).toNat
    let u := (((a*g : ℕ) : ℤ)-z).toNat
    0 ≤ ((a*K : ℕ) : ℤ)+z ∧ 0 ≤ ((a*g : ℕ) : ℤ)-z ∧
    0 ≤ ((b*K : ℕ) : ℤ)+w ∧ 0 ≤ ((b*g : ℕ) : ℤ)-w ∧
    (s : ℤ)+(b*K : ℕ)+w ≤ m ∧ (u : ℤ)+(b*g : ℕ)-w ≤ N := by
  intro s u
  have hz' := mem_Icc.mp hz
  have hw' := mem_Icc.mp hw
  have hLM' : (L : ℤ) ≤ M := by exact_mod_cast hLM
  have hMK' : (8 : ℤ)*M ≤ K := by exact_mod_cast hMK
  have hMg' : (8 : ℤ)*M ≤ g := by exact_mod_cast hMg
  have hab' : 5*((a : ℤ)+b) ≤ 3*r := by exact_mod_cast hab
  have hI' : (r : ℤ)*K ≤ m := by exact_mod_cast hI
  have hO' : 4*((r : ℤ)*g) ≤ 5*N := by exact_mod_cast hO
  have hM₀ : (0 : ℤ) ≤ M := by positivity
  have hK₀ : (0 : ℤ) ≤ K := by positivity
  have hg₀ : (0 : ℤ) ≤ g := by positivity
  have hA : (0 : ℤ) ≤ a := by positivity
  have hB : (0 : ℤ) ≤ b := by positivity
  have hAB : (0 : ℤ) ≤ (a : ℤ)+b := by positivity
  have hr : (0 : ℤ) ≤ r := by positivity
  have hK : (M : ℤ) ≤ K := by omega
  have hg : (L : ℤ) ≤ g := by omega
  have haI : 0 ≤ ((a*K : ℕ) : ℤ)+z := by
    push_cast
    nlinarith only [hz'.1,mul_le_mul_of_nonneg_left hK hA]
  have haO : 0 ≤ ((a*g : ℕ) : ℤ)-z := by
    push_cast
    nlinarith only [hz'.2,mul_le_mul_of_nonneg_left hg hA]
  have hbI : 0 ≤ ((b*K : ℕ) : ℤ)+w := by
    push_cast
    nlinarith only [hw'.1,mul_le_mul_of_nonneg_left hK hB]
  have hbO : 0 ≤ ((b*g : ℕ) : ℤ)-w := by
    push_cast
    nlinarith only [hw'.2,mul_le_mul_of_nonneg_left hg hB]
  refine ⟨haI,haO,hbI,hbO,?_⟩
  have hin : (s : ℤ) = ((a*K : ℕ) : ℤ)+z := Int.toNat_of_nonneg haI
  have hout : (u : ℤ) = ((a*g : ℕ) : ℤ)-z := Int.toNat_of_nonneg haO
  constructor
  · rw [hin]; push_cast
    nlinarith only [hz'.2,hw'.2,hI',mul_le_mul_of_nonneg_left hLM' hAB,
      mul_le_mul_of_nonneg_left hMK' hAB,mul_le_mul_of_nonneg_right hab' hK₀,
      mul_nonneg hr hK₀]
  · rw [hout]; push_cast
    nlinarith only [hz'.1,hw'.1,hO',mul_le_mul_of_nonneg_left hMg' hAB,
      mul_le_mul_of_nonneg_right hab' hg₀,mul_nonneg hr hg₀]

end WindowTree
