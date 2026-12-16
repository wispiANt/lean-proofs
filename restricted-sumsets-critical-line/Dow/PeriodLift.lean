module

public import Dow.Period

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow

variable {p L : ℕ} [Fact p.Prime]

theorem loss_int_mul (H : Finset (ZMod p)) (x : ZMod p) (z : ℤ) :
    loss H ((z : ZMod p)*x) ≤ z.natAbs * loss H x := by
  have hn (n : ℕ) : loss H ((n : ZMod p)*x) ≤ n*loss H x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
      exact (loss_add H _ _).trans (Nat.add_le_add_right ih _)
  obtain ⟨n,rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using hn n
  · simpa [loss_neg] using hn n

theorem residue_lift (H : Finset (ZMod p)) (t : ZMod p) (w : ℕ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ≤ L)
    (h : ∀ i ∈ S, ∀ j ∈ S, loss H ((i:ZMod p)*t - (j:ZMod p)*t) ≤ w)
    (n : ℕ) :
    let R := S.image (fun i : ℕ => (i:ZMod L))
    ∀ x ∈ n • (R-R), ∃ z : ℤ, (z : ZMod L) = x ∧ z.natAbs ≤ n*L ∧
      loss H ((z:ZMod p)*t) ≤ n*w := by
  intro R
  induction n with
  | zero =>
    intro x hx
    simp at hx
    exact ⟨0, by simp [hx]⟩
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,hl,hc⟩ := ih a ha
    refine ⟨z + (i - (j:ℤ)), by simp [hz], ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hl
        (by have := hS i hi; have := hS j hj; omega))
    · rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_mul, sub_mul,
        Nat.succ_mul]
      exact (loss_add H _ _).trans (Nat.add_le_add hc (h i hi j hj))
end Dow
