module

public import Joined.HiddenFieldCoordinates
public import Joined.HiddenProductRelabelHistory
public import Joined.LinearRectangleComparison
public import Joined.UniformSignedRectangleConditional

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem finite_uniform_history_const {Ω H : Type*} [Fintype Ω]
    (h : Ω → H) (x : Ω) (u : ℝ) :
    finiteHistoryAverage (fun _ => 1) (fun _ => u) h x = u := by
  classical
  rw [finite_history_unweighted_expect]
  exact expect_const ⟨x,by simp⟩ _

private theorem finite_uniform_history_add {Ω H : Type*} [Fintype Ω]
    (h : Ω → H) (x : Ω) (F G : Ω → ℝ) :
    finiteHistoryAverage (fun _ => 1) (fun y => F y+G y) h x =
      finiteHistoryAverage (fun _ => 1) F h x+finiteHistoryAverage (fun _ => 1) G h x := by
  classical
  simp only [finiteHistoryAverage,one_mul,sum_add_distrib,add_div]

set_option maxHeartbeats 750000 in
/-- The terminal nonlinear noise is inherited by the entire observed
box by conditional expectation. Its uniform square maximum costs
the same factor sixteen as a single signed rectangle. -/
theorem rounding_noise_history_transfer {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a)
    (k l N M : ℕ) (hK : k+N < b.m) (hL : l+M < b.N)
    (hFitI : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ (F j).insideSize) (k+N+(F j).insideSize ≤ b.m) (F j).mode)
    (hFitO : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (l+M ≤ (F j).outsideSize) (l+M+(F j).outsideSize ≤ b.N) (F j).mode)
    (σ : Equiv.Perm (Fin b.m)) (τ : Equiv.Perm (Fin b.N))
    (c : Fin b.m → ℝ) (d : Fin b.N → ℝ) :
    let field (U : Row b.m) (V : Row b.N) := ∑ j, (F j).value b (rankPairRow b hm (U,V))
    let linI (U : Row b.m) := score (fun x => c (σ x)-c x) U
    let linO (V : Row b.N) := score (fun x => d (τ x)-d x) V
    let A (i j : ℕ) (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :=
      let U := orderedPrefix p (k+i)
      let V := orderedPrefix q (l+j)
      field (U.map σ.toEmbedding) (V.map τ.toEmbedding)-field U V-
        (((b.m-b.K : ℕ) : ℝ)/((b.m-(k+i) : ℕ) : ℝ)*linI U+
          ((b.N-b.g : ℕ) : ℝ)/((b.N-(l+j) : ℕ) : ℝ)*linO V)
    (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
      ((range (N+1)).sup' nonempty_range_add_one fun i =>
        (range (M+1)).sup' nonempty_range_add_one fun j => |A i j p q|)^2) ≤
      16*(𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N), (A N M p q)^2) := by
  classical
  intro field linI linO A
  let h i := finiteOrderHistory (n := b.m) (k+i)
  let g j := finiteOrderHistory (n := b.N) (l+j)
  have hH (i j : ℕ) (hij : i ≤ j) (p p' : Equiv.Perm (Fin b.m)) (he : h j p = h j p') :
      h i p = h i p' := finite_order_history_nested (Nat.add_le_add_left hij _) he
  have hG (i j : ℕ) (hij : i ≤ j) (q q' : Equiv.Perm (Fin b.N)) (he : g j q = g j q') :
      g i q = g i q' := finite_order_history_nested (Nat.add_le_add_left hij _) he
  apply uniform_signed_rectangle_conditional N M h g (A N M) A _ hH hG
  intro i hi j hj p q
  let U (i : ℕ) (p : Equiv.Perm (Fin b.m)) := orderedPrefix p (k+i)
  let V (j : ℕ) (q : Equiv.Perm (Fin b.N)) := orderedPrefix q (l+j)
  let B (f : J) (U : Row b.m) (V : Row b.N) :=
    (F f).value b (rankPairRow b hm (U.map σ.toEmbedding,V.map τ.toEmbedding))-
      (F f).value b (rankPairRow b hm (U,V))
  have hField (f : J) :
      finiteHistoryAverage (fun _ => 1) (fun p' => finiteHistoryAverage (fun _ => 1)
        (fun q' => B f (U N p') (V M q')) (g j) q) (h i) p = B f (U i p) (V j q) := by
    simp only [B,hidden_field_value_coordinates]
    exact hidden_product_relabel_history_change (F f).mode (Nat.add_le_add_left hi _)
      (Nat.add_le_add_left hj _) hK.le hL.le (hFitI f) (hFitO f) σ τ p q
      (fun U V => (F f).test (rankPairRow b hm (U,V)))
  let α i : ℝ := ((b.m-b.K : ℕ) : ℝ)/((b.m-(k+i) : ℕ) : ℝ)
  let β j : ℝ := ((b.N-b.g : ℕ) : ℝ)/((b.N-(l+j) : ℕ) : ℝ)
  have hc : (∑ x : Fin b.m, (c (σ x)-c x)) = 0 := by rw [sum_sub_distrib,Equiv.sum_comp,sub_self]
  have hd : (∑ x : Fin b.N, (d (τ x)-d x)) = 0 := by rw [sum_sub_distrib,Equiv.sum_comp,sub_self]
  have hLinI : finiteHistoryAverage (fun _ => 1) (fun p' => α N*linI (U N p')) (h i) p =
      α i*linI (U i p) :=
    centered_terminal_linear_prefix (k := b.K) (Nat.add_le_add_left hi _) hK _ hc p
  have hLinO : finiteHistoryAverage (fun _ => 1) (fun q' => β M*linO (V M q')) (g j) q =
      β j*linO (V j q) :=
    centered_terminal_linear_prefix (k := b.g) (Nat.add_le_add_left hj _) hL _ hd q
  have hA (i j : ℕ) (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :
      A i j p q = (∑ f, B f (U i p) (V j q))-(α i*linI (U i p)+β j*linO (V j q)) := by
    simp only [A,field,B,U,V,α,β,sum_sub_distrib]
  change A i j p q = finiteHistoryAverage (fun _ => 1) (fun z =>
    finiteHistoryAverage (fun _ => 1) (fun y => A N M z y) (g j) q) (h i) p
  simp only [hA,finite_history_average_sub,finite_uniform_history_add,finite_history_average_sum,
    finite_uniform_history_const,hField,hLinI,hLinO]

end WindowRanks
