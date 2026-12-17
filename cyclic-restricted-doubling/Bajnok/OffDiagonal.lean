module

public import Bajnok.Reduction

@[expose] public section

namespace Bajnok.Wang
open Finset
variable {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} {x y : ZMod n}
local notation "G" => ZMod n

/-- In Wang's proof, (2.4) forces any unique representation to be diagonal. -/
lemma off_diagonal (hx : x ∈ A) (hy : y ∈ B)
    (uniq : ∀ a ∈ A, ∀ b ∈ B, a+b = x+y → a=x ∧ b=y)
    (bad : (wedge A B).card + 4 ≤ A.card+B.card) : x = y := by
  obtain ⟨χ⟩ := exists_char (n := n)
  obtain ⟨u,un,uz⟩ := weights A χ.f χ.inj χ.nz (2-A.card)
  obtain ⟨v,vn,vz⟩ := weights B χ.f χ.inj χ.nz 0
  have inj : Function.Injective (freqs (wedge A B) χ.f) := by
    intro i j e
    exact (wedge A B).equivFin.symm.injective (Subtype.ext (χ.inj e))
  have zero : ∀ i, F (wave A χ.f u) (wave B χ.f v) 1 i = 0 := by
    apply vanish inj (fun _ => χ.nz _) (spectrum u v χ.nz χ.f χ.add 1) (2-A.card)
    intro i l h
    exact zeros (a := A.card) (b := B.card)
      (fun j e r => uz j e (by omega)) (fun j e r => vz j e (by omega)) (by omega) l (by omega)
  let w (a b : G) := u a*v b*(χ.f b-χ.f a)
  have each (i : ℕ) :
      (∑ a ∈ A, ∑ b ∈ B, w a b * χ.f (a+b-(x+y))^i) = 0 := by
    have h := zero i
    rw [expand u v χ.nz] at h
    simp only [sub_self,zpow_zero,mul_one,zpow_natCast] at h
    rw [← zero_mul (χ.f (-(x+y))^i),← h,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [sum_mul]
    apply sum_congr rfl
    intro b _
    rw [sub_eq_add_neg,χ.add,χ.add a b,mul_pow,← mul_assoc]
  have aux (a b : G) (ne : a+b ≠ x+y) :
      (∑ i ∈ range n, w a b * χ.f (a+b-(x+y))^i) = 0 := by
    have h : χ.f (a+b-(x+y)) ≠ 1 :=
      fun e => ne (sub_eq_zero.mp (χ.inj (e.trans χ.zero.symm)))
    rw [← mul_sum]
    have z : (∑ i ∈ range n, χ.f (a+b-(x+y))^i) = 0 := by
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
      rw [geom_sum_mul,χ.root,sub_self]
    rw [z,mul_zero]
  have h := sum_eq_zero (s := range n) (fun i _ => each i)
  rw [sum_comm,sum_eq_single_of_mem x hx] at h
  · rw [sum_comm,sum_eq_single_of_mem y hy] at h
    · simp only [sub_self,χ.zero,one_pow,mul_one,sum_const,card_range,nsmul_eq_mul] at h
      have ne : (n : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have z := (mul_eq_zero.mp h).resolve_left ne
      exact (χ.inj (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
        (mul_ne_zero (un x hx) (vn y hy))))).symm
    · exact fun b hb ne => aux _ _ (fun e => ne (uniq _ hx _ hb e).2)
  · intro a ha ne
    rw [sum_comm]
    exact sum_eq_zero fun b hb => aux _ _ (fun e => ne (uniq _ ha _ hb e).1)

end Bajnok.Wang
