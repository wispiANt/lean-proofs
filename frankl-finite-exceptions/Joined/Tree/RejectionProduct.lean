module

public import Joined.Tree.RejectionLinks

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A bounded rejection indicator on a product slice has small pairing
with a normalized linear score on the first part. The required
single-label link bounds average over both parts. -/
theorem product_rejection_linear_correlation
    (I : Finset α) (J : Finset β) (k l : ℕ) (hk : 0 < k)
    (hkI : k < I.card) (hlJ : l ≤ J.card)
    (d : Finset α → Finset β → ℝ) (hUnit : ∀ U V, d U V ∈ Set.Icc (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmass : smean I k (fun U => smean J l (d U)) ≤ δ)
    (hlinks : ∀ i ∈ I,
      smean I k (fun U => smean J l (fun V => if i ∈ U then d U V else 0)) ≤ ((k : ℝ)/I.card)*δ)
    (c : α → ℝ) (hc : ∑ i ∈ I, c i = 0)
    (hV : (k : ℝ)/I.card * ∑ i ∈ I, c i^2 ≤ 1) :
    |smean I k (fun U => smean J l (fun V => d U V*(∑ i ∈ U, c i)))| ≤
      Real.sqrt 20 * δ^(5/8 : ℝ) := by
  let q U := smean J l (d U)
  have hq (U : Finset α) : q U ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨smean_nonneg (fun V _ _ => (hUnit U V).1),?_⟩
    exact (smean_mono (g := fun _ => 1) (fun V _ _ => (hUnit U V).2)).trans_eq (smean_const hlJ _)
  have hlink (i : α) (hi : i ∈ I) : smean I k (fun U => if i ∈ U then q U else 0) ≤ ((k : ℝ)/I.card)*δ := by
    refine (smean_congr (g := fun U => smean J l (fun V => if i ∈ U then d U V else 0))
      (fun U _ _ => ?_)).le.trans (hlinks i hi)
    by_cases h : i ∈ U
    · simp [q,h]
    · simp only [h,ite_false,smean_const hlJ]
  simp_rw [smean, ← expect_mul]
  exact fractional_rejection_linear_correlation hk hkI q hq δ hδ hδ1 hmass hlink c hc hV

end WindowTree
