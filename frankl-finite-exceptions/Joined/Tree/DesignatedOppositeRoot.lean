module

public import Joined.Tree.DesignatedCapStatistics
public import Joined.Tree.DesignatedRepairDominance
public import Joined.Tree.DesignatedRootCutoffs
public import Joined.Tree.OppositeOrder

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 850000 in
/-- Every rank reached by a designated completed prefix above the
bottom has a repair certificate on its two free intervals. -/
theorem designated_capped_prefix_pass {m N n r b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (R : Row n) (hR : Disjoint (univ.map A.inside ∪ univ.map A.outside) R)
    (hb : 5*b ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g) (hRsize : 4*R.card ≤ b*A.g)
    (π : OrderPair m N) (cap : AdjacentRankCap) (coin : Bool) (z : ℤ)
    (hz : A.lo b < z) (hc : z ≤ designatedCappedBlock A R b cap coin π 0 0) :
    0 ≤ ((b*A.K : ℕ) : ℤ)+z ∧ 0 ≤ ((b*A.g-R.card : ℕ) : ℤ)-z ∧
      A.test b (designatedCompletedPool A R b π z) := by
  have hhi : z ≤ A.hi b := hc.trans (designated_capped_block_bounds A R b cap coin π 0 0).2
  obtain ⟨hfit,_,_⟩ := designated_capped_block_room (r := r) (a := b) (b := 0) A R ∅
    (by simpa using hb) hLM hMK hMg hI hO hrg hRsize (by simp)
  have hroom := hfit z (mem_Icc.mpr ⟨hz.le,hhi⟩)
  have ht := (designated_capped_block_survival A R b cap coin π 0 0 z (mem_Ioc.mpr ⟨hz,hhi⟩) hd hsep hR hD
    (fun t ht => hfit t (mem_Icc.mpr ⟨(mem_Ioc.mp ht).1.le,(mem_Ioc.mp ht).2⟩))).mp hc
  refine ⟨hroom.1,hroom.2.2.1,?_⟩
  simpa only [designatedCompletedPool,chainPool,orderPrefix,orderInterval,embedParts,← map_map,
    zero_add,Nat.zero_le,true_and] using ht.2

set_option maxHeartbeats 1000000 in
/-- The capped top groups obey the designated root bound when read
from opposite orders. The coverage counts both copies of the fixed
outside recipient set and the actual free order lengths. -/
theorem designated_opposite_root_cutoff {a : Parameters} {m N b₁ b₂ z₀ : ℕ}
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family) (hs : Shifted A.family)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (holes repeats : Row a.n) (hR : Disjoint (univ.map A.inside ∪ univ.map A.outside) repeats)
    (hcover : (univ : Row a.n) \ holes ⊆ (univ.map A.inside ∪ univ.map A.outside) ∪ repeats)
    (hwidth : m ≤ a.r*A.K+z₀) (hg : N+z₀+2*repeats.card ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hr : b₁+b₂ = a.r) (hrow : A.K+A.g = a.d)
    (hbudget : holes.card+A.J*b₁/A.q+A.J*b₂/A.q < a.t)
    (hsize₁ : 5*b₁ ≤ 3*a.r) (hsize₂ : 5*b₂ ≤ 3*a.r)
    (hR₁ : 4*repeats.card ≤ b₁*A.g) (hR₂ : 4*repeats.card ≤ b₂*A.g)
    (hr₁ : b₁ ≤ 4*b₂) (hr₂ : b₂ ≤ 4*b₁) (hML : 4*A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N) (hrg : 8 ≤ a.r*A.g)
    (cap₁ cap₂ : AdjacentRankCap) (c₁ c₂ : Bool) (π : OrderPair m N) :
    let π' : OrderPair m N := (π.1*Fin.revPerm,π.2*Fin.revPerm)
    designatedCappedBlock A repeats b₁ cap₁ c₁ π 0 0 +
      designatedCappedBlock A repeats b₂ cap₂ c₂ π' 0 0 < (z₀ : ℤ) := by
  intro π'
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  let x := designatedCappedBlock A repeats b₁ cap₁ c₁ π 0 0
  let y := designatedCappedBlock A repeats b₂ cap₂ c₂ π' 0 0
  change x+y < (z₀ : ℤ)
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hLM : A.L ≤ A.M := by omega
  have hclip (b : ℕ) : A.lo b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
  obtain ⟨hxLo,hxHi⟩ := designated_capped_block_bounds A repeats b₁ cap₁ c₁ π 0 0
  obtain ⟨hyLo,hyHi⟩ := designated_capped_block_bounds A repeats b₂ cap₂ c₂ π' 0 0
  refine designated_root_cutoffs (K := A.K) (g := A.g) (upper := A.K+A.L) hD σ τ holes repeats (by rwa [hσ,hτ]) hwidth hg (by omega) (by omega)
    (by omega) hr hbudget (A.lo b₁) (A.lo b₂) x y hxLo hyLo ?_ ?_ ?_ ?_ ?_
  · have hz : (2 : ℤ) ≤ z₀ := by exact_mod_cast hz₀
    linarith only [hclip b₁,hclip b₂,hz]
  · intro h
    rw [h]
    dsimp only [CompletedOrderData.lo,CompletedOrderData.hi] at hyHi ⊢
    have h' : (b₂ : ℤ) ≤ 4*b₁ := by exact_mod_cast hr₂
    have hM : (4 : ℤ)*A.L ≤ A.M := by exact_mod_cast hML
    nlinarith only [hyHi,mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg A.L),
      mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg b₁)]
  · intro h
    rw [h]
    dsimp only [CompletedOrderData.lo,CompletedOrderData.hi] at hxHi ⊢
    have h' : (b₁ : ℤ) ≤ 4*b₂ := by exact_mod_cast hr₁
    have hM : (4 : ℤ)*A.L ≤ A.M := by exact_mod_cast hML
    nlinarith only [hxHi,mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg A.L),
      mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg b₂)]
  · intro z hz hz'
    obtain ⟨hi,ho,ht⟩ := designated_capped_prefix_pass A hs hd hsep repeats hR hsize₁ hLM hMK hMg hI hO hrg hR₁ π cap₁ c₁ z hz hz'
    exact ⟨hi,ho,by simpa only [CompletedOrderData.test,designatedCompletedPool,chainPool,hrow,← hσ,σ,τ] using ht⟩
  · intro z hz hz'
    obtain ⟨hi,ho,ht⟩ := designated_capped_prefix_pass A hs hd hsep repeats hR hsize₂ hLM hMK hMg hI hO hrg hR₂ π' cap₂ c₂ z hz hz'
    refine ⟨hi,ho,?_⟩
    rw [orderSuffix_eq_reversed_prefix,orderSuffix_eq_reversed_prefix,hσ]
    have hσ' : π'.1.toEmbedding.trans A.inside = Fin.revPerm.toEmbedding.trans σ := Function.Embedding.ext fun _ => rfl
    have hτ' : π'.2.toEmbedding.trans A.outside = Fin.revPerm.toEmbedding.trans τ := Function.Embedding.ext fun _ => rfl
    simpa only [CompletedOrderData.test,designatedCompletedPool,chainPool,hrow,hσ',hτ'] using ht

set_option maxHeartbeats 850000 in
/-- Averaging the simultaneous opposite-order cutoff bound gives the
root condition for the signed means with independently selected caps. -/
theorem designated_opposite_root_mean {a : Parameters} {m N b₁ b₂ z₀ : ℕ}
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family) (hs : Shifted A.family)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (holes repeats : Row a.n) (hR : Disjoint (univ.map A.inside ∪ univ.map A.outside) repeats)
    (hcover : (univ : Row a.n) \ holes ⊆ (univ.map A.inside ∪ univ.map A.outside) ∪ repeats)
    (hwidth : m ≤ a.r*A.K+z₀) (hg : N+z₀+2*repeats.card ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hr : b₁+b₂ = a.r) (hrow : A.K+A.g = a.d)
    (hbudget : holes.card+A.J*b₁/A.q+A.J*b₂/A.q < a.t)
    (hsize₁ : 5*b₁ ≤ 3*a.r) (hsize₂ : 5*b₂ ≤ 3*a.r)
    (hR₁ : 4*repeats.card ≤ b₁*A.g) (hR₂ : 4*repeats.card ≤ b₂*A.g)
    (hr₁ : b₁ ≤ 4*b₂) (hr₂ : b₂ ≤ 4*b₁) (hML : 4*A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N) (hrg : 8 ≤ a.r*A.g)
    (cap₁ cap₂ : AdjacentRankCap) :
    designatedSignedMean A repeats b₁ cap₁+designatedSignedMean A repeats b₂ cap₂ ≤ (z₀ : ℝ)-1 := by
  let L (c : Bool) (π : OrderPair m N) := designatedCappedBlock A repeats b₁ cap₁ c π 0 0
  let R (c : Bool) (π : OrderPair m N) := designatedCappedBlock A repeats b₂ cap₂ c π 0 0
  let w := capCoinWeight cap₁.weight
  let v := capCoinWeight cap₂.weight
  have hw := cap_coin_normalized cap₁.weight cap₁.normalized
  have hv := cap_coin_normalized cap₂.weight cap₂.normalized
  have h (c d : Bool) : (𝔼 π, (L c π : ℝ))+(𝔼 π, (R d π : ℝ)) ≤ ((z₀ : ℕ) : ℝ)-1 := by
    rw [← Int.cast_natCast]
    exact opposite_root_mean (L c) (R d) (z₀ : ℤ)
      (designated_opposite_root_cutoff A hD hs hd hsep holes repeats hR hcover hwidth hg hz₀ hr hrow hbudget
        hsize₁ hsize₂ hR₁ hR₂ hr₁ hr₂ hML hMK hMg hI hO hrg cap₁ cap₂ c d)
  rw [← (designated_cap_signed_statistics A repeats b₁ cap₁ 1).1,
    ← (designated_cap_signed_statistics A repeats b₂ cap₂ 1).1]
  change (∑ c, w c*(𝔼 π, (L c π : ℝ)))+(∑ d, v d*(𝔼 π, (R d π : ℝ))) ≤ _
  have hw' : ∑ c, w c = 1 := hw.2
  have hv' : ∑ d, v d = 1 := hv.2
  have hL (c : Bool) : (∑ d, (w c*v d)*(𝔼 π, (L c π : ℝ))) = w c*(𝔼 π, (L c π : ℝ)) := by
    calc
      _ = (w c*(𝔼 π, (L c π : ℝ)))*(∑ d, v d) := by
        rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
      _ = _ := by rw [hv',mul_one]
  have hright : (∑ c, ∑ d, (w c*v d)*(𝔼 π, (R d π : ℝ))) = ∑ d, v d*(𝔼 π, (R d π : ℝ)) := by
    simp only [mul_assoc,← mul_sum,← sum_mul,hw',one_mul]
  calc
    _ = ∑ c, ∑ d, (w c*v d)*((𝔼 π, (L c π : ℝ))+(𝔼 π, (R d π : ℝ))) := by
      simp only [mul_add,sum_add_distrib,hL,hright]
    _ ≤ ∑ c, ∑ d, (w c*v d)*(((z₀ : ℕ) : ℝ)-1) := sum_le_sum fun c _ =>
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h c d) (mul_nonneg (hw.1 c) (hv.1 d))
    _ = _ := by simp only [mul_assoc,← mul_sum,← sum_mul,hw',hv',one_mul]

end WindowTree
