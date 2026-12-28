module

public import Joined.FiniteHistoryLinearity
public import Joined.HiddenProductHistory
public import Joined.SignedHistoryRectangle

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem uniform_history_measurable_average {Ω H : Type*} [Fintype Ω]
    (h : Ω → H) (F : Ω → ℝ) (x : Ω)
    (hF : ∀ y, h y = h x → F y = F x) :
    finiteHistoryAverage (fun _ => 1) F h x = F x := by
  classical
  rw [finite_history_unweighted_expect]
  have hS : (univ.filter (fun y => h y = h x)).Nonempty := ⟨x,by simp⟩
  exact (expect_congr rfl (fun y hy => hF y (mem_filter.mp hy).2)).trans (expect_const hS _)

/-- The maximum absolute variation of a hidden field over a
rectangle is controlled by the L² difference of its terminal and
smallest observations. The bound applies to signed fields. -/
theorem hidden_field_rectangle_stability {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (k l N M : ℕ)
    (hI : k+N ≤ b.m) (hO : l+M ≤ b.N)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ F.insideSize ∧ l+M ≤ F.outsideSize)
      (k+N+F.insideSize ≤ b.m ∧ l+M+F.outsideSize ≤ b.N) F.mode)
    (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)),
      |F.value b (rankPairRow b hm (orderedPrefix p (k+N),orderedPrefix q (l+M)))-
        F.value b (rankPairRow b hm (orderedPrefix p k,orderedPrefix q l))| ≤ B) :
    let A i j (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :=
      F.value b (rankPairRow b hm (orderedPrefix p (k+i),orderedPrefix q (l+j)))
    (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
      ((range (N+1)).sup' nonempty_range_add_one fun i =>
        (range (M+1)).sup' nonempty_range_add_one fun j => |A i j p q-A 0 0 p q|)^2) ≤
     16*(𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N), (A N M p q-A 0 0 p q)^2) := by
  classical
  intro A
  let w (_ : Equiv.Perm (Fin b.m)) := (1 : ℝ)
  let v (_ : Equiv.Perm (Fin b.N)) := (1 : ℝ)
  let h i := finiteOrderHistory (n := b.m) (k+i)
  let u j := finiteOrderHistory (n := b.N) (l+j)
  let G p q := A N M p q-A 0 0 p q
  let C i j p q := finiteHistoryAverage w (fun p' => finiteHistoryAverage v (G p') (u j) q) (h i) p
  have hh (i j : ℕ) (hij : i ≤ j) (p p' : Equiv.Perm (Fin b.m)) (he : h j p = h j p') :
      h i p = h i p' := finite_order_history_nested (Nat.add_le_add_left hij _) he
  have hu (i j : ℕ) (hij : i ≤ j) (q q' : Equiv.Perm (Fin b.N)) (he : u j q = u j q') :
      u i q = u i q' := finite_order_history_nested (Nat.add_le_add_left hij _) he
  have hC (i j : ℕ) (hi : i ≤ N) (hj : j ≤ M)
      (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :
      C i j p q = A i j p q-A 0 0 p q := by
    have hBaseO (p' : Equiv.Perm (Fin b.m)) :
        finiteHistoryAverage v (A 0 0 p') (u j) q = A 0 0 p' q := by
      apply uniform_history_measurable_average
      intro q' hq'
      have he := prefix_eq_of_history_eq (hu 0 j (Nat.zero_le _) q' q hq')
      simp only [A,he]
    have hBaseI : finiteHistoryAverage w (fun p' => A 0 0 p' q) (h i) p = A 0 0 p q := by
      apply uniform_history_measurable_average
      intro p' hp'
      have he := prefix_eq_of_history_eq (hh 0 i (Nat.zero_le _) p' p hp')
      simp only [A,he]
    unfold C G
    simp only [finite_history_average_sub,hBaseO,hBaseI]
    exact congrArg₂ (· - ·)
      (hidden_field_order_history_mean b hm F (by omega : k+i ≤ k+N)
        (by omega : l+j ≤ l+M) hI hO hFit p q) rfl
  have hG (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) : |G p q| ≤ B := by
    simpa only [G,A,Nat.add_zero] using hBound p q
  have H := finite_signed_history_rectangle_sup N M w v h u G B hB
    (fun _ => zero_le_one) (fun _ => zero_le_one) hG hh hu
  have hSup (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :
      ((range (N+1)).sup' nonempty_range_add_one fun i =>
        (range (M+1)).sup' nonempty_range_add_one fun j => |C i j p q|) =
      ((range (N+1)).sup' nonempty_range_add_one fun i =>
        (range (M+1)).sup' nonempty_range_add_one fun j => |A i j p q-A 0 0 p q|) := by
    apply sup'_congr nonempty_range_add_one rfl
    intro i hi
    apply sup'_congr nonempty_range_add_one rfl
    intro j hj
    exact congrArg abs (hC i j (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) p q)
  change (∑ p, ∑ q, w p*v q*((range (N+1)).sup' nonempty_range_add_one fun i =>
    (range (M+1)).sup' nonempty_range_add_one fun j => |C i j p q|)^2) ≤ _ at H
  simp only [w,v,one_mul,hSup,G] at H
  simp only [expect_eq_sum_div_card,← sum_div,div_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right H (by positivity)

end WindowRanks
