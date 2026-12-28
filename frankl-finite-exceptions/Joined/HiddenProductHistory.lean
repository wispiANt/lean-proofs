module

public import Joined.FiniteHistoryRectangle
public import Joined.HiddenPartTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem finite_history_expect_comm {Ω H Y : Type*} [Fintype Ω]
    (w : Ω → ℝ) (h : Ω → H) (x : Ω) (S : Finset Y) (f : Ω → Y → ℝ) :
    finiteHistoryAverage w (fun z => 𝔼 y ∈ S, f z y) h x =
      𝔼 y ∈ S, finiteHistoryAverage w (fun z => f z y) h x := by
  classical
  unfold finiteHistoryAverage
  dsimp only
  simp only [expect_eq_sum_div_card,← mul_div_assoc,mul_sum,← sum_div,div_div]
  rw [sum_comm,← mul_sum,mul_comm ((S.card : ℝ))]

/-- The actual two-part hidden field at an observation is the product of
the independent conditional expectations of its terminal field, given
the two ordered prefix histories. -/
theorem hidden_field_order_history_mean {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) {k l k' l' : ℕ}
    (hkl : k ≤ l) (hkl' : k' ≤ l') (hl : l ≤ b.m) (hl' : l' ≤ b.N)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ F.insideSize ∧ l' ≤ F.outsideSize)
      (l+F.insideSize ≤ b.m ∧ l'+F.outsideSize ≤ b.N) F.mode)
    (e : Equiv.Perm (Fin b.m)) (f : Equiv.Perm (Fin b.N)) :
    finiteHistoryAverage (fun _ => 1) (fun e' =>
      finiteHistoryAverage (fun _ => 1) (fun f' =>
        F.value b (rankPairRow b hm (orderedPrefix e' l,orderedPrefix f' l')))
      (finiteOrderHistory k') f) (finiteOrderHistory k) e =
    F.value b (rankPairRow b hm (orderedPrefix e k,orderedPrefix f k')) := by
  classical
  have hI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ F.insideSize) (l+F.insideSize ≤ b.m) F.mode := by
    cases he : F.mode <;> simp only [he] at hFit <;> exact hFit.1
  have hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l' ≤ F.outsideSize) (l'+F.outsideSize ≤ b.N) F.mode := by
    cases he : F.mode <;> simp only [he] at hFit <;> exact hFit.2
  simp only [hidden_field_value_coordinates]
  have hOutside (e' : Equiv.Perm (Fin b.m)) :
      finiteHistoryAverage (fun _ => 1) (fun f' =>
        𝔼 A ∈ hiddenPartRows F.mode F.insideSize (orderedPrefix e' l),
        𝔼 B ∈ hiddenPartRows F.mode F.outsideSize (orderedPrefix f' l'),
          F.test (rankPairRow b hm (A,B))) (finiteOrderHistory k') f =
      𝔼 A ∈ hiddenPartRows F.mode F.insideSize (orderedPrefix e' l),
      𝔼 B ∈ hiddenPartRows F.mode F.outsideSize (orderedPrefix f k'),
        F.test (rankPairRow b hm (A,B)) := by
    rw [finite_history_expect_comm]
    exact expect_congr rfl fun A _ => hidden_part_order_history_mean F.mode hkl' hl' hO _ f
  simp only [hOutside]
  exact hidden_part_order_history_mean F.mode hkl hl hI _ e

end WindowRanks
