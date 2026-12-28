module

public import Joined.FiniteCubicNorm
public import Joined.HiddenFieldCentering
public import Joined.HiddenProductUniformDrift
public import Joined.RankFieldMarginal

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A hidden field's cubic moment on independent uniform observed
prefixes cannot exceed the cubic moment of its centered hidden test. -/
theorem hidden_field_cubic_inheritance {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (k l : ℕ) (hk : k ≤ b.m) (hl : l ≤ b.N)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ F.insideSize) (k+F.insideSize ≤ b.m) F.mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ F.outsideSize) (l+F.outsideSize ≤ b.N) F.mode)
    (hObs : ∀ U ∈ slice b.m k, ∀ V ∈ slice b.N l,
      (F.conditionalRows b (rankPairRow b hm (U,V))).Nonempty) :
    (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
      |F.value b (rankPairRow b hm (orderedPrefix p k,orderedPrefix q l))-F.center|^3) ≤
      𝔼 A ∈ F.rows b, |F.test A-F.center|^3 := by
  classical
  let G (X : Row a.n) := F.test X-F.center
  let H (U : Row b.m) (V : Row b.N) := |F.value b (rankPairRow b hm (U,V))-F.center|^3
  have hOne (U : Row b.m) (hU : U ∈ slice b.m k) (V : Row b.N) (hV : V ∈ slice b.N l) :
      H U V ≤ 𝔼 X ∈ F.conditionalRows b (rankPairRow b hm (U,V)), |G X|^3 := by
    let S := F.conditionalRows b (rankPairRow b hm (U,V))
    have hH : F.value b (rankPairRow b hm (U,V))-F.center = 𝔼 X ∈ S, G X := by
      unfold HiddenField.value Window.expectation
      rw [← expect_eq_sum_div_card]
      change (𝔼 X ∈ S, F.test X)-F.center = _
      rw [expect_sub_distrib,expect_const (hObs U hU V hV)]
    unfold H
    rw [hH]
    exact finite_cubic_expectation_contraction S G
  have hLaw (U : Row b.m) (V : Row b.N) :
      (𝔼 X ∈ F.conditionalRows b (rankPairRow b hm (U,V)), |G X|^3) =
        𝔼 A ∈ hiddenPartRows F.mode F.insideSize U,
        𝔼 B ∈ hiddenPartRows F.mode F.outsideSize V, |G (rankPairRow b hm (A,B))|^3 := by
    have H := expect_equiv (rankPairEquiv b hm)
      (fun Y => (hidden_field_conditioning_coordinates b hm F (U,V) Y).symm)
      (fun Y _ => rfl) (f := fun Y => |G (rankPairRow b hm Y)|^3) (g := fun X => |G X|^3)
    rw [expect_product] at H
    exact H.symm
  have hPrefix :
      (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
        H (orderedPrefix p k) (orderedPrefix q l)) =
      𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l, H U V := by
    simp_rw [uniform_order_prefix hl]
    exact uniform_order_prefix hk (fun U => 𝔼 V ∈ slice b.N l, H U V)
  change (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
    H (orderedPrefix p k) (orderedPrefix q l)) ≤ _
  rw [hPrefix]
  refine (expect_le_expect fun U hU => expect_le_expect fun V hV =>
    (hOne U hU V hV).trans_eq (hLaw U V)).trans_eq ?_
  simp_rw [expect_comm (slice b.N l),hidden_part_uniform_marginal F.mode hO]
  rw [hidden_part_uniform_marginal F.mode hI,hidden_rows_product_expectation b hm]

end WindowRanks
