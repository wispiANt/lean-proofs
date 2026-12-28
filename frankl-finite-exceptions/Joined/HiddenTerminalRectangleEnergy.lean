module

public import Joined.HiddenLevelDecomposition
public import Joined.HiddenProductGrowthEnergy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Two-part growth energy, with the inside and outside advances
charged against their respective unobserved margins. -/
theorem hidden_terminal_rectangle_energy {n m d e k l N M : ℕ}
    (mode : HiddenFieldMode) (hd : d ≤ n) (he : e ≤ m)
    (hN : k+N ≤ n) (hM : l+M ≤ m) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hRoomI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ d) (k+N+d ≤ n) mode)
    (hRoomO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l+M ≤ e) (l+M+e ≤ m) mode)
    (hMarginI : ∀ i < N, HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+i+2 ≤ d ∧ δ ≤ ((d-(k+i) : ℕ) : ℝ))
      (k+i+d+2 ≤ n ∧ δ ≤ ((n-(k+i)-d : ℕ) : ℝ)) mode)
    (hMarginO : ∀ i < M, HiddenFieldMode.rec (motive := fun _ => Prop)
      (l+i+2 ≤ e ∧ ε ≤ ((e-(l+i) : ℕ) : ℝ))
      (l+i+e+2 ≤ m ∧ ε ≤ ((m-(l+i)-e : ℕ) : ℝ)) mode)
    (g : Row n → Row m → ℝ) :
    let F (X : Row n) (Y : Row m) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    let E := 𝔼 A ∈ slice n d, 𝔼 B ∈ slice m e, (g A B)^2
    (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m),
      (F (orderedPrefix p (k+N)) (orderedPrefix q (l+M))-
        F (orderedPrefix p k) (orderedPrefix q l))^2) ≤
      2*((N : ℝ)/δ+(M : ℝ)/ε)*E := by
  intro F E
  let a (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :=
    F (orderedPrefix p (k+N)) (orderedPrefix q (l+M))-F (orderedPrefix p k) (orderedPrefix q (l+M))
  let b (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :=
    F (orderedPrefix p k) (orderedPrefix q (l+M))-F (orderedPrefix p k) (orderedPrefix q l)
  have hI : (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m), (a p q)^2) ≤ ((N : ℝ)/δ)*E := by
    rw [expect_comm]
    exact (hidden_product_growth_inside mode hd hN hM δ hδ hRoomI hRoomO hMarginI g).trans_eq (by ring)
  have hStart : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ d) (k+d ≤ n) mode := by
    cases mode <;> simp only [HiddenFieldMode.rec] at hRoomI ⊢ <;> omega
  have hO : (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m), (b p q)^2) ≤ ((M : ℝ)/ε)*E := by
    have hSwap (U : Row n) (V : Row m) :
        F U V = 𝔼 B ∈ hiddenPartRows mode e V, 𝔼 A ∈ hiddenPartRows mode d U, g A B :=
      expect_comm _ _ _
    simp only [b,hSwap]
    have H := hidden_product_growth_inside mode he hM (show k ≤ n by omega)
      ε hε hRoomO hStart hMarginO (fun B A => g A B)
    rw [expect_comm (slice m e) (slice n d)] at H
    exact H.trans_eq (by ring)
  have hPoint (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :
      (F (orderedPrefix p (k+N)) (orderedPrefix q (l+M))-
        F (orderedPrefix p k) (orderedPrefix q l))^2 ≤ 2*(a p q)^2+2*(b p q)^2 := by
    have hSum : a p q+b p q =
      F (orderedPrefix p (k+N)) (orderedPrefix q (l+M))-F (orderedPrefix p k) (orderedPrefix q l) := by
      dsimp only [a,b]
      ring
    rw [← hSum]
    nlinarith only [sq_nonneg (a p q-b p q)]
  refine (expect_le_expect fun p _ => expect_le_expect fun q _ => hPoint p q).trans ?_
  simp only [expect_add_distrib,← mul_expect]
  linarith only [mul_le_mul_of_nonneg_left hI (show (0 : ℝ) ≤ 2 by norm_num),
    mul_le_mul_of_nonneg_left hO (show (0 : ℝ) ≤ 2 by norm_num)]

end WindowRanks
