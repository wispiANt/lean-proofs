module

public import Joined.LastTools.Moments
public import Joined.PairDefinitions
public import Joined.SmoothParts

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_slice_coordinates {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (hk : k ≤ S.card) (c : α → ℝ) (a : ℝ) :
    let b (x : α) := a * (c x - labelAverage S c)
    let n := (S.card : ℝ)
    ∃ d : Fin S.card → ℝ, Centered d ∧
      (∑ i, |d i|^3) = ∑ x ∈ S, |b x|^3 ∧
      sliceVariance k (score d) = k * (n-k) / (n*(n-1)) * ∑ x ∈ S, b x ^ 2 ∧
      ∀ f : ℝ → ℝ, (𝔼 X ∈ S.powersetCard k, f (a * ∑ x ∈ X, c x)) =
        𝔼 X ∈ slice S.card k, f (a*k*labelAverage S c + score d X) := by
  intro b n
  let e : Fin S.card ↪ α := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : univ.map e = S := by
    unfold e
    rw [← map_map,univ_map_equiv_to_embedding,univ_eq_attach,attach_map_val]
  have hs (g : α → ℝ) : (∑ i, g (e i)) = ∑ x ∈ S, g x := by
    exact (sum_map univ e g).symm.trans (congrArg (fun T => ∑ x ∈ T, g x) he)
  let d (i : Fin S.card) := b (e i)
  have hc : ∑ i, d i = 0 := by
    unfold d
    rw [hs]
    unfold b labelAverage
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    by_cases hz : S.card = 0
    · simp [card_eq_zero.mp hz]
    · rw [mul_div_cancel₀ _ (by exact_mod_cast hz),sub_self,mul_zero]
  refine ⟨d,hc,hs (fun x => |b x|^3),?_,?_⟩
  · have hk' : k ≤ (univ : Finset (Fin S.card)).card := by simpa using hk
    have h₁ : expectation (slice S.card k) (score d) = 0 := by
      simpa only [smean,expect_eq_sum_div_card,hc,mul_zero,expectation,slice,score] using
        smean_linear hk' d
    unfold sliceVariance
    rw [h₁]
    have h₂ := smean_sq hk' hc
    rw [card_univ,Fintype.card_fin,show (∑ i, d i ^ 2) = _ from hs (fun x => b x ^ 2)] at h₂
    simpa only [smean,expect_eq_sum_div_card,expectation,slice,score,sub_zero,n] using h₂
  · intro f
    have hmap : S.powersetCard k = (slice S.card k).map (Finset.mapEmbedding e).toEmbedding := by
      rw [slice,← powersetCard_map,he]
    rw [hmap,expect_eq_sum_div_card,card_map,sum_map,expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun X hX => ?_
    change f (a * ∑ x ∈ X.map e, c x) = _
    rw [sum_map]
    unfold score d b
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hX).2]
    congr 1
    ring

end Window.Pairs
