module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic
public import Joined.MatchingLabelKernel
public import Joined.MatchingProductDirichlet

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Interpolate the one-part perturbation in the actual label
probability law for a product of two uniform slices. -/
theorem matching_slice_dirichlet_law {n m k l : ℕ} (hn : 2 ≤ n)
    (F : Row n → Row m → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (𝔼 π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), matchingLabelWeight p π σ*
      (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k,
        (F (U.val.map σ.toEmbedding) V.val-F U.val V.val)^2)) ≤
      2*p/(n : ℝ)*
        Real.sqrt (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k, (F U.val V.val)^2)*
        Real.sqrt (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k,
          (hiddenExchangeSum (fun X => F X V.val) U.val)^2) := by
  classical
  refine le_trans (le_of_eq ?_) (matching_product_dirichlet hn F p hp)
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro π _
  rw [show ∀ G : Equiv.Perm (Fin n) → ℝ,
      (∑ σ, matchingLabelWeight p π σ*G σ) =
        ((matchingNoiseOutcomes p ((consecutiveMatching n π).map (fun e => Equiv.swap e.val.1 e.val.2))).map
          (fun x => x.2*G x.1)).sum from fun G => by
      simpa only [Algebra.algebraMap_self,RingHom.id_apply] using matching_label_weight_expectation p π G]
  let L := (consecutiveMatching n π).map (fun e => Equiv.swap e.val.1 e.val.2)
  have hOne (U : SlicePoint n k) (V : SlicePoint m l) :
      matchingNoiseSquaredChange p
          ((consecutiveMatching n π).map (fun e => relabelSlice (n := n) (k := k)
            (Equiv.swap e.val.1 e.val.2))) (fun X => F X.val V.val) U =
        ((matchingNoiseOutcomes p L).map (fun x =>
          x.2*(F (U.val.map x.1.toEmbedding) V.val-F U.val V.val)^2)).sum := by
    rw [← matching_noise_outcomes_squared]
    change _ = _
    rw [show ((consecutiveMatching n π).map (fun e => relabelSlice (n := n) (k := k)
      (Equiv.swap e.val.1 e.val.2))) = L.map (relabelSlice (n := n) (k := k)) by simp [L]]
    rw [matching_noise_slice_outcomes,List.map_map]
    rfl
  simp only [hOne]
  induction matchingNoiseOutcomes p L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,expect_add_distrib,← mul_expect,ih]

/-- The product noise law on the two slices admits separate
Dirichlet bounds with the two population sizes. -/
theorem matching_joint_slice_dirichlet_law {n m k l : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (F : Row n → Row m → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let E := Real.sqrt (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k, (F U.val V.val)^2)
    let I := Real.sqrt (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k,
      (hiddenExchangeSum (fun X => F X V.val) U.val)^2)
    let J := Real.sqrt (𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l,
      (hiddenExchangeSum (fun X => F U.val X) V.val)^2)
    (𝔼 π : Equiv.Perm (Fin n), 𝔼 ρ : Equiv.Perm (Fin m),
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin m),
        matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*
          (𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l,
            (F (U.val.map σ.toEmbedding) (V.val.map τ.toEmbedding)-F U.val V.val)^2)) ≤
      2*(2*p/(n : ℝ)*E*I)+2*(2*p/(m : ℝ)*E*J) := by
  classical
  intro E I J
  let A (σ : Equiv.Perm (Fin n)) :=
    𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k, (F (U.val.map σ.toEmbedding) V.val-F U.val V.val)^2
  let B (τ : Equiv.Perm (Fin m)) :=
    𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l, (F U.val (V.val.map τ.toEmbedding)-F U.val V.val)^2
  let C (π : Equiv.Perm (Fin n)) := ∑ σ, matchingLabelWeight p π σ*A σ
  let D (ρ : Equiv.Perm (Fin m)) := ∑ τ, matchingLabelWeight p ρ τ*B τ
  have hPt (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)) :
      (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin m),
        matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*
          (𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l,
            (F (U.val.map σ.toEmbedding) (V.val.map τ.toEmbedding)-F U.val V.val)^2))
        ≤ 2*C π+2*D ρ := by
    have hTriangle (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
        (𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l,
          (F (U.val.map σ.toEmbedding) (V.val.map τ.toEmbedding)-F U.val V.val)^2)
        ≤ 2*A σ+2*B τ := by
      have hRe (U : SlicePoint n k) :
          (𝔼 V : SlicePoint m l,
            (F (U.val.map σ.toEmbedding) (V.val.map τ.toEmbedding)-F U.val (V.val.map τ.toEmbedding))^2) =
          𝔼 V : SlicePoint m l, (F (U.val.map σ.toEmbedding) V.val-F U.val V.val)^2 :=
        expect_equiv (relabelSlice (n := m) (k := l) τ) (fun _ => by simp) (fun _ _ => rfl)
      let G (U : SlicePoint n k) (V : SlicePoint m l) :=
        2*(F (U.val.map σ.toEmbedding) (V.val.map τ.toEmbedding)-
          F U.val (V.val.map τ.toEmbedding))^2+
          2*(F U.val (V.val.map τ.toEmbedding)-F U.val V.val)^2
      refine (expect_le_expect (g := fun U => 𝔼 V, G U V) (fun U _ => expect_le_expect
        (fun V _ => ?_))).trans_eq ?_
      · unfold G
        nlinarith only [sq_nonneg (F (U.val.map σ.toEmbedding) (V.val.map τ.toEmbedding)-
          2*F U.val (V.val.map τ.toEmbedding)+F U.val V.val)]
      · simp only [expect_add_distrib,← mul_expect,hRe,A,B,G]
        rw [expect_comm (f := fun (U : SlicePoint n k) (V : SlicePoint m l) =>
          (F (U.val.map σ.toEmbedding) V.val-F U.val V.val)^2)]
    have hW := matching_label_weight_probability p hp π
    have hV := matching_label_weight_probability p hp ρ
    refine (sum_le_sum fun σ _ => sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (hTriangle σ τ) (mul_nonneg (hW.1 σ) (hV.1 τ))).trans_eq ?_
    have hTerm (σ : Equiv.Perm (Fin n)) :
        (∑ τ, matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(2*A σ+2*B τ)) =
          2*(matchingLabelWeight p π σ*A σ)+2*D ρ*matchingLabelWeight p π σ := by
      have hExpand (τ : Equiv.Perm (Fin m)) :
          matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(2*A σ+2*B τ) =
            2*(matchingLabelWeight p π σ*A σ)*matchingLabelWeight p ρ τ+
            (2*(matchingLabelWeight p ρ τ*B τ))*matchingLabelWeight p π σ := by ring
      simp only [hExpand,sum_add_distrib,← sum_mul,← mul_sum,hV.2,mul_one,D]
    simp only [hTerm,sum_add_distrib,← mul_sum,hW.2,mul_one,C]
  refine (expect_le_expect (fun π _ => expect_le_expect (fun ρ _ => hPt π ρ))).trans ?_
  simp only [expect_add_distrib,← mul_expect,expect_const univ_nonempty]
  have hi := matching_slice_dirichlet_law (k := k) (l := l) hn F p hp
  have hj := matching_slice_dirichlet_law (k := l) (l := k) hm (fun V U => F U V) p hp
  have hE : (𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l, (F U.val V.val)^2) =
      𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k, (F U.val V.val)^2 := expect_comm _ _ _
  change (𝔼 π, C π) ≤ 2*p/(n : ℝ)*E*I at hi
  change (𝔼 ρ, D ρ) ≤ 2*p/(m : ℝ)*
    Real.sqrt (𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l, (F U.val V.val)^2)*J at hj
  rw [hE] at hj
  exact add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num)) (mul_le_mul_of_nonneg_left hj (by norm_num))

end WindowRanks
