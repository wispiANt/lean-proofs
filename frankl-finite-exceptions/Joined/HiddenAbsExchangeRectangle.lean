module

public import Joined.PrefixRectangleDomination

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Uniform rectangular control of the absolute exchange sum of an actual
hidden product field. Each observation is a pair of ordered prefixes. -/
theorem hidden_product_exchange_abs_rectangle {n m d e : ℕ} (mode : HiddenFieldMode)
    (k l N M : ℕ) (hI : k+N ≤ n) (hO : l+M ≤ m)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop) (k+N ≤ d) (k+N+d ≤ n) mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop) (l+M ≤ e) (l+M+e ≤ m) mode)
    (g : Row n → Row m → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)),
      let Y := orderedPrefix q (l+M)
      let F (X : Row n) := 𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B' ∈ hiddenPartRows mode e Y, g A B'
      |hiddenExchangeSum F (orderedPrefix p (k+N))| ≤ B) :
    let F (Y : Row m) (X : Row n) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B' ∈ hiddenPartRows mode e Y, g A B'
    (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m),
      ((range (N+1)).sup' nonempty_range_add_one (fun i =>
        (range (M+1)).sup' nonempty_range_add_one (fun j =>
          |hiddenExchangeSum (F (orderedPrefix q (l+j))) (orderedPrefix p (k+i))|)))^2) ≤
    16*(𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m),
      (hiddenExchangeSum (F (orderedPrefix q (l+M))) (orderedPrefix p (k+N)))^2) := by
  classical
  intro F
  let h i := finiteOrderHistory (n := n) (k+i)
  let t j := finiteOrderHistory (n := m) (l+j)
  let w (_ : Equiv.Perm (Fin n)) := (1 : ℝ)
  let v (_ : Equiv.Perm (Fin m)) := (1 : ℝ)
  let G (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :=
    |hiddenExchangeSum (F (orderedPrefix q (l+M))) (orderedPrefix p (k+N))|
  let C (i j : ℕ) (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :=
    finiteHistoryAverage w (fun p' => finiteHistoryAverage v (G p') (t j) q) (h i) p
  have hG (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) : G p q ∈ Set.Icc 0 B :=
    ⟨abs_nonneg _,hBound p q⟩
  have hh (i j : ℕ) (hij : i ≤ j) (p p' : Equiv.Perm (Fin n)) (hp : h j p = h j p') :
      h i p = h i p' := finite_order_history_nested (Nat.add_le_add_left hij _) hp
  have ht (i j : ℕ) (hij : i ≤ j) (q q' : Equiv.Perm (Fin m)) (hq : t j q = t j q') :
      t i q = t i q' := finite_order_history_nested (Nat.add_le_add_left hij _) hq
  have hDoob := finite_history_rectangle_sup N M w v h t G B hB (fun _ => zero_le_one)
    (fun _ => zero_le_one) hG hh ht
  let actual i j (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :=
    |hiddenExchangeSum (F (orderedPrefix q (l+j))) (orderedPrefix p (k+i))|
  let A (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :=
    (range (N+1)).sup' nonempty_range_add_one (fun i =>
      (range (M+1)).sup' nonempty_range_add_one (fun j => actual i j p q))
  let D (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :=
    (range (N+1)).sup' nonempty_range_add_one (fun i =>
      (range (M+1)).sup' nonempty_range_add_one (fun j => C i j p q))
  have hAD (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) : A p q ≤ D p q := by
    apply sup'_le
    intro i hi
    apply sup'_le
    intro j hj
    have hN : i ≤ N := by have := mem_range.mp hi; omega
    have hM : j ≤ M := by have := mem_range.mp hj; omega
    have hC : actual i j p q ≤ C i j p q :=
      hidden_product_exchange_history_abs mode (Nat.add_le_add_left hN _)
        (Nat.add_le_add_left hM _) hI hO hFitI hFitO p q g
    exact hC.trans ((le_sup' (fun j => C i j p q) hj).trans
      (le_sup' (fun i => (range (M+1)).sup' nonempty_range_add_one
        (fun j => C i j p q)) hi))
  have hA₀ (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) : 0 ≤ A p q := by
    have H : 0 ≤ actual 0 0 p q  := abs_nonneg _
    exact H.trans ((le_sup' (fun j => actual 0 j p q) (by simp)).trans
      (le_sup' (fun i => (range (M+1)).sup' nonempty_range_add_one
        (fun j => actual i j p q)) (by simp)))
  change (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m), (A p q)^2) ≤
    16*(𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m), (hiddenExchangeSum (F (orderedPrefix q (l+M))) (orderedPrefix p (k+N)))^2)
  refine (expect_le_expect (fun p _ => expect_le_expect (fun q _ =>
    pow_le_pow_left₀ (hA₀ p q) (hAD p q) 2))).trans ?_
  change (∑ p, ∑ q, w p*v q*(D p q)^2) ≤ 16*(∑ p, ∑ q, w p*v q*(G p q)^2) at hDoob
  simp only [w,v,one_mul] at hDoob
  simp only [G,sq_abs] at hDoob
  simp only [expect_eq_sum_div_card,← sum_div,div_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hDoob (by positivity)

end WindowRanks
