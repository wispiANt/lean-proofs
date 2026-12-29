module

public import Myers.FourMoments
public import Myers.Moments

@[expose] public section

namespace Myers.Three
open Finset Sampling

theorem choose4 (q : ℕ) :
    24*(q.choose 4 : ℤ) = (q : ℤ)*(q-1)*(q-2)*(q-3) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.choose_succ_succ]; push_cast
    linarith [choose_three_int q]

theorem rounding {n m : ℕ} (hn : 37 ≤ n) (hr : n%3 ≠ 0) (hm : m < F 3 n) :
    648*(m:ℤ) ≤ (n:ℤ)^4 - 18*n^3 + 111*n^2 - 262*n - 480 := by
  have hh : (m:ℤ)+1 ≤ F 3 n := by omega
  let q := n/3
  have h0 := choose4 q
  have h1 := choose4 (q+1)
  push_cast at h1
  rcases show n%3 = 1 ∨ n%3 = 2 by omega with he|he
  · have en : (n:ℤ) = 3*q+1 := by unfold q; omega
    simp [F, he] at hh
    rw [en]
    linarith
  · have en : (n:ℤ) = 3*q+2 := by unfold q; omega
    simp [F, he] at hh
    rw [en]
    have : (37:ℤ) ≤ n := by omega
    linarith

def triangleCap (q r : ℕ) := (q-3)*q^2+2*q*(r+3)+(r+3).choose 2

theorem triangle_rounding {n τ β : ℕ} (hn : 37 ≤ n) (hr : n%3 ≠ 0)
    (h : τ ≤ β + triangleCap (n/3) (n%3)) :
    54*(τ:ℤ)-54*β ≤ 2*(n:ℤ)^3 - 24*n^2 + 186*n + 160 := by
  let q := n/3
  have hq : 12 ≤ (q:ℤ) := by unfold q; omega
  rcases show n%3 = 1 ∨ n%3 = 2 by omega with he|he
  · have en : (n:ℤ) = 3*q+1 := by unfold q; omega
    rw [triangleCap, he, show (1+3 : ℕ).choose 2 = 6 by decide] at h
    rw [show n/3 = q by rfl] at h
    zify [show 3 ≤ q by omega] at h
    rw [en]
    linarith
  · have en : (n:ℤ) = 3*q+2 := by unfold q; omega
    rw [triangleCap, he, show (2+3 : ℕ).choose 2 = 10 by decide] at h
    rw [show n/3 = q by rfl] at h
    zify [show 3 ≤ q by omega] at h
    rw [en]
    nlinarith

theorem gap {n : ℕ} {p e : ℤ} (hr : n%3 ≠ 0) (he : p = n + 2*e)
    (hp : 3*p < (n:ℤ)^2) : 3*p+4 ≤ (n:ℤ)^2 := by
  have h : (n:ℤ)^2 - 3*p ≡ 4 [ZMOD 6] := by
    rw [he]
    have hm : (n:ℤ) ≡ (n:ℤ)%6 [ZMOD 6] := (Int.mod_modEq _ _).symm
    have h0 : 2*e*3 ≡ 0 [ZMOD 6] := by rw [Int.modEq_zero_iff_dvd]; exact ⟨e, by ring⟩
    rw [show 3*((n:ℤ)+2*e) = 3*n+2*e*3 by ring]
    refine ((hm.pow 2).sub (((Int.ModEq.refl 3).mul hm).add h0)).trans ?_
    have : (n:ℤ)%6 = 1 ∨ (n:ℤ)%6 = 2 ∨ (n:ℤ)%6 = 4 ∨ (n:ℤ)%6 = 5 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  unfold Int.ModEq at h
  omega

theorem range_lower {n m : ℕ} {p s r e : ℤ} (hn : 37 ≤ n) (hr : n%3 ≠ 0)
    (hm : m < F 3 n) (he : p = n + 2*e) (hl : s + 11*p = 24*m + 6*r + 6*n)
    (ha : 4*(n:ℤ)^4 ≤ 27*s+9*p*n^2) (hb : 7*(n:ℤ)^4 ≤ 27*s+27*p*n^2-27*r*n) :
    (n:ℤ)^2 ≤ 3*p := by
  by_contra! hp
  have h := gap hr he hp
  have hn' : (37:ℤ) ≤ n := by omega
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (n:ℤ)-6 by omega)
  have h2 : 4*(n:ℤ)^4+18*n^3 ≤ 27*s+9*p*n^2+108*p*n-162*r := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < n by omega)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ 3*(n:ℤ)^2+36*n-99 by nlinarith)
  linarith [rounding hn hr hm]

end Myers.Three
