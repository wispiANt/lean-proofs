module

public import Joined.FrozenOrderDisintegration
public import Joined.MatchingSliceLower
public import Joined.SliceSwapNorm

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

def boolEmbeddingPair {n : ℕ} : (Bool ↪ Fin n) ≃ DistinctLabelPair n where
  toFun f := ⟨(f false,f true),fun h => Bool.noConfusion (f.injective h)⟩
  invFun p := ⟨fun b => if b then p.val.2 else p.val.1, fun b c h => by
    cases b <;> cases c <;> simp_all
    · exact (p.property h).elim
    · exact (p.property h.symm).elim⟩
  left_inv f := by apply Function.Embedding.ext; intro b; cases b <;> rfl
  right_inv p := rfl

/-- Every labelled edge of a uniform relabelling has the uniform
ordered distinct-pair law. -/
theorem permuted_distinct_pair_expect {n : ℕ} (x y : Fin n) (hxy : x ≠ y)
    (q : Fin n → Fin n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), q (π x) (π y)) =
      𝔼 p : DistinctLabelPair n, q p.val.1 p.val.2 := by
  classical
  let f : Bool ↪ Fin n := ⟨fun b => if b then y else x,fun b c h => by
    cases b <;> cases c <;> simp_all⟩
  have h₀ : (𝔼 π : Equiv.Perm (Fin n), q (π x) (π y)) =
      𝔼 g : Bool ↪ Fin n, q (g false) (g true) :=
    WindowSlices.permutation_expect_embedding f (fun g => q (g false) (g true))
  rw [h₀]
  exact expect_equiv boolEmbeddingPair (by simp) (fun _ _ => rfl)

/-- A uniformly relabelled fixed matching has the uniform ordered pair
marginal for every edge. The expected active weight on the uniform slice
therefore bounds the ordered-pair average at the sparse straddling rate. -/
theorem matching_random_active_mean_lower {n k : ℕ} {I : Type*} [Fintype I]
    (hk : 2 ≤ k) (hn : k ≤ n) (hSparse : (k : ℝ)/n ≤ 1/2)
    (label : I × Bool ↪ Fin n) (q : Fin n → Fin n → ℝ) (hq : ∀ x y, 0 ≤ q x y) :
    ((k : ℝ)/n)*(Fintype.card I : ℝ)*
      (𝔼 p : DistinctLabelPair n, q p.val.1 p.val.2) ≤
    𝔼 π : Equiv.Perm (Fin n), 𝔼 X ∈ slice n k, ∑ i : I,
      (if (π (label (i,false)) ∈ X ∧ π (label (i,true)) ∉ X) ∨
          (π (label (i,false)) ∉ X ∧ π (label (i,true)) ∈ X) then
        q (π (label (i,false))) (π (label (i,true))) else 0) := by
  classical
  let p := (k : ℝ)/n
  let Q := 𝔼 x : DistinctLabelPair n, q x.val.1 x.val.2
  let z (π : Equiv.Perm (Fin n)) (i : I) := q (π (label (i,false))) (π (label (i,true)))
  have hLaw (i : I) : (𝔼 π, z π i) = Q := by
    let f : Bool ↪ Fin n := ⟨fun b => label (i,b),fun _ _ h => (Prod.mk.inj (label.injective h)).2⟩
    have h₀ : (𝔼 π, z π i) = 𝔼 g : Bool ↪ Fin n, q (g false) (g true) :=
      WindowSlices.permutation_expect_embedding f (fun g => q (g false) (g true))
    rw [h₀]
    exact expect_equiv boolEmbeddingPair (by simp) (fun _ _ => rfl)
  have hActive (π : Equiv.Perm (Fin n)) (i : I) :
      p*z π i ≤ 𝔼 X ∈ slice n k,
        if (π (label (i,false)) ∈ X ∧ π (label (i,true)) ∉ X) ∨
            (π (label (i,false)) ∉ X ∧ π (label (i,true)) ∈ X) then z π i else 0 := by
    have hne : π (label (i,false)) ≠ π (label (i,true)) := by
      intro h
      exact Bool.noConfusion (Prod.mk.inj (label.injective (π.injective h))).2
    have H := matching_slice_single_active_lower hk hn hSparse _ _ hne
    simp_rw [show ∀ (P : Prop) [Decidable P],
      (if P then z π i else 0) = (if P then (1 : ℝ) else 0)*z π i from fun P _ => by
        split_ifs <;> simp,← expect_mul]
    exact mul_le_mul_of_nonneg_right H (hq _ _)
  simp_rw [expect_sum_comm]
  calc
    _ = ∑ i : I, 𝔼 π, p*z π i := by
      simp_rw [← mul_expect,hLaw,sum_const,nsmul_eq_mul,card_univ]
      ring
    _ ≤ _ := sum_le_sum fun i _ => expect_le_expect fun π _ => hActive π i

end WindowRanks
