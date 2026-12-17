module
public import Biclique.Charges
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {r s n d D k : ℕ} {X Y : Family B}

theorem two_sums (w : B → ℕ) (H U : Finset B) (dis : Disjoint H U) :
    (∑ v ∈ H, w v) + (∑ v ∈ U, w v) ≤ ∑ v, w v := by
  rw [← sum_union dis]
  exact sum_le_sum_of_subset (subset_univ _)

/-- w counts touches, z counts nondense touches, a counts dense rows,
m counts selected cells in dense rows. T is disjoint from H and from
the dense boards, but need not be disjoint from U. -/
theorem account (hs : 1 ≤ s)
    (H U T : Finset B) (w z a m : B → ℕ)
    (sep : Disjoint H U) (sep' : Disjoint H T)
    (cost : (∑ v, z v) + (∑ v, m v) ≤ 2*k)
    (loss : ∀ v, w v ≤ z v + a v)
    (heavy : ∀ v ∈ H, 500*s*k ≤ 500*s*s*w v + k)
    (active : ∀ v ∈ U, k ≤ 5*r*s*w v)
    (many : ∀ v ∈ T, k ≤ 4*r*s*z v)
    (capH : H.card ≤ 3*s) (capA : (∑ v, a v) ≤ 3*r)
    (dense : ∀ v, a v*k ≤ r*m v + 5*r^2*a v) :
    ∃ L P, Ledger r s k H.card U.card (∑ v, a v) T.card L P ∧
      2*(∑ v ∈ H, w v) ≤ L + 6*r := by
  let L := 2*(∑ v ∈ H, z v) + ∑ v ∈ U, z v
  let P := 2*(∑ v, m v) + ∑ v ∈ T, z v
  have bound (S : Finset B) : (∑ v ∈ S, w v) ≤ (∑ v ∈ S, z v) + ∑ v ∈ S, a v := by
    rw [← sum_add_distrib]; exact sum_le_sum fun v _ => loss v
  have b := bound H
  have c := bound U
  have e := two_sums a H U sep
  have l : 2*(∑ v ∈ H, w v) + (∑ v ∈ U, w v) ≤ L + 6*r := by unfold L; omega
  refine ⟨L,P,⟨?_,?_,?_⟩,by omega⟩
  · have p := two_sums z H U sep
    have q := two_sums z H T sep'
    unfold L P; omega
  · have h := sum_le_sum heavy
    have u := sum_le_sum active
    simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at h u
    have ab : 100*H.card*k ≤ 100*s*(∑ v ∈ H, w v) + k := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 5*s by omega)
      linarith only [h,Nat.mul_le_mul_right k capH,Nat.zero_le (s*k)]
    linarith only [Nat.mul_le_mul_left r ab,u,Nat.mul_le_mul_left (50*r*s) l]
  · have t := sum_le_sum many
    have g := sum_le_sum (s := univ) (fun v _ => dense v)
    simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← sum_mul] at t g
    unfold P
    linarith only [t,Nat.mul_le_mul_left (8*s) g,Nat.mul_le_mul_left (40*s*r^2) capA]
end Biclique
