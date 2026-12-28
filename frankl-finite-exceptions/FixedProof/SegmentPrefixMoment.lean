module

public import FixedProof.OrderedPrefixMoment
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

private theorem forward_image {N a k : ℕ} (ha : a < N) (hk : a + k ≤ N) :
    letI : NeZero N := ⟨by omega⟩
    (iv N 0 k).image (Equiv.addRight (⟨a, ha⟩ : Fin N)) = iv N a (a + k : ℕ) := by
  letI : NeZero N := ⟨by omega⟩
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have i_lt : i.val < k := by have := (mem_iv.mp hi).2; omega
    have il := Fin.val_add_eq_of_add_lt (a := i) (b := ⟨a, ha⟩) (by change i.val + a < N; omega)
    rw [mem_iv]
    change (a : ℤ) ≤ ((i + ⟨a, ha⟩ : Fin N).val : ℤ) ∧
      ((i + ⟨a, ha⟩ : Fin N).val : ℤ) < ((a + k : ℕ) : ℤ)
    rw [il]
    dsimp
    omega
  · intro hj
    obtain ⟨jl, jh⟩ := mem_iv.mp hj
    let i : Fin N := ⟨j.val - a, by have := j.isLt; omega⟩
    have e : i.val + a = j.val := by dsimp [i]; omega
    have il := Fin.val_add_eq_of_add_lt (a := i) (b := ⟨a, ha⟩) (by change i.val + a < N; rw [e]; exact j.isLt)
    refine mem_image.mpr ⟨i, mem_iv.mpr ⟨by positivity, ?_⟩, Fin.ext ?_⟩
    · dsimp [i]; omega
    · simp [il, e]

/-- The prefix maximum estimate for a segment beginning at any fixed
position on a side, including segments far from its first position. -/
theorem order_max_forward_segment_sq {α : Type*} [DecidableEq α] {I : Finset α}
    {c : α → ℝ} (hc : ∑ x ∈ I, c x = 0) {a i : ℕ}
    (ha : a < I.card) (hfit : a + i ≤ I.card)
    {q : ℝ} (hq : 0 < q) (hi : (i : ℝ) ≤ (1 - q) * I.card) (hI : 1 < I.card) :
    (𝔼 w : Od I, runMax (fun j (z : Od I) =>
      |∑ x ∈ z.im (iv I.card a ((a + j : ℕ) : ℤ)), c x|) i w ^ (2 : ℕ)) ≤
      (2 / q) ^ 2 * ((i : ℝ) / I.card * ∑ x ∈ I, c x ^ 2) := by
  letI : NeZero I.card := ⟨by omega⟩
  let ρ : Equiv.Perm (Fin I.card) := Equiv.addRight ⟨a, ha⟩
  have law (j : ℕ) (hj : j ≤ i) (z : Od I) :
      Od.im (ρ.trans z) (iv I.card 0 j) = z.im (iv I.card a ((a + j : ℕ) : ℤ)) := by
    unfold Od.im
    rw [← forward_image ha (by omega)]
    rw [image_image]
    rfl
  refine le_trans ?_ (order_prefix_max_sq hc ρ hq hi hI)
  refine expect_le_expect fun w _ => ?_
  apply pow_le_pow_left₀
  · unfold runMax
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j => |∑ x ∈ w.im (iv I.card a ((a + j : ℕ) : ℤ)), c x|)
      (mem_range.mpr (show 0 < i + 1 by omega)))
  · unfold runMax
    apply Finset.sup'_le
    intro j hj
    have hji : j ≤ i := by have := mem_range.mp hj; omega
    change |∑ x ∈ w.im (iv I.card a ((a + j : ℕ) : ℤ)), c x| ≤ _
    rw [← law j hji w]
    exact Finset.le_sup' (fun k : ℕ => |∑ x ∈ Od.im (ρ.trans w) (iv I.card 0 k), c x|) hj

end Last
