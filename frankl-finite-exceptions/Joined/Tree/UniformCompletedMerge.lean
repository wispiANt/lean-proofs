module

public import Joined.Tree.ChainSampling
public import Joined.Tree.CompletedMerge

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The local mean comparison on the actual ordered pool. The
probability charged by repair is the failure probability on the
product slice at offset −bL. The mean estimate for the greedy cutoffs
is the (24.2) input. -/
theorem uniform_completed_merge {m N n b K g L M J q : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n)
    (hLM : L < M) (hb : 0 < b) (hLK : L ≤ K)
    (hI : b*(K-L) ≤ m) (hO : b*(g+L) ≤ N)
    (greedy : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℤ)
    (meanL meanR sL sR C : ℝ) :
    let lo : ℤ := -(b : ℤ)*M
    let mid : ℤ := -(b : ℤ)*L
    let hi : ℤ := (b : ℤ)*L
    let test := upperRankRepair D (univ.map σ) b (K+g) (K+L) (J*b/q)
    let pool := fun (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) z =>
      chainPool (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) (b*K) (b*g) z
    let p := 𝔼 U ∈ productSlice m N (b*(K-L)) (b*(g+L)),
      if ¬test (embedParts σ τ U) then (1 : ℝ) else 0
    (∀ π, greedy π ∈ Set.Icc lo hi) →
    (∀ π, test (pool π (greedy π)) ∨ greedy π ≤ mid) →
    |(𝔼 π, (greedy π : ℝ)) - meanL - meanR| ≤ C*sL*sR/((b : ℝ)*K) →
    ∃ cap : ℕ, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let X := fun π => encodeCutoff lo (lastPassing lo hi (fun z => test (pool π z)))
      let mean := (1-θ)*(𝔼 π, ((min (X π) (cap+1) : ℕ) : ℝ)) +
        θ*(𝔼 π, ((min (X π) (cap+2) : ℕ) : ℝ)) + (lo : ℝ)-1
      meanL + meanR ≤ mean + C*sL*sR/((b : ℝ)*K) + (2*b*M)*p := by
  classical
  intro lo mid hi test pool p hclip hcert hmean
  have hL : lo < mid := by
    dsimp [lo,mid]
    have hL : (L : ℤ) < M := by exact_mod_cast hLM
    have hB : (0 : ℤ) < b := by exact_mod_cast hb
    nlinarith only [mul_pos hB (sub_pos.mpr hL)]
  have hH : mid ≤ hi := by dsimp [mid,hi]; nlinarith only [show (0 : ℤ) ≤ (b : ℤ)*L by positivity]
  let S := (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))
  have hS : S.Nonempty := ⟨(1,1),mem_univ _⟩
  let μ (_ : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) : ℝ := 1/S.card
  have havg (f : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ) :
      (∑ π ∈ S, μ π*f π) = 𝔼 π, f π := by
    rw [expect_eq_sum_div_card]
    change (∑ π ∈ S, (1/(S.card : ℝ))*f π) = (∑ π ∈ S, f π)/S.card
    rw [← mul_sum, one_div_mul_eq_div]
  have hn : (∑ π ∈ S, μ π) = 1 := by
    have hh := havg (fun _ => 1)
    change (∑ π ∈ S, μ π * 1) = (𝔼 π ∈ S, (1 : ℝ)) at hh
    simpa only [mul_one,expect_const hS] using hh
  have hclip' : ((encodeCutoff lo hi-1 : ℕ) : ℝ) ≤ (2*b*M) := by
    unfold encodeCutoff
    simp only [Nat.add_sub_cancel]
    have h : 0 ≤ hi-lo := sub_nonneg.mpr (hL.le.trans hH)
    have he : (((hi-lo).toNat : ℕ) : ℤ) = hi-lo := Int.toNat_of_nonneg h
    have hLM' : (L : ℤ) ≤ M := by exact_mod_cast hLM.le
    have hc : hi-lo ≤ (2 : ℤ)*b*M := by
      dsimp [hi,lo]
      nlinarith only [mul_le_mul_of_nonneg_left hLM' (show (0 : ℤ) ≤ b by positivity)]
    have hh := he.trans_le hc
    exact_mod_cast hh
  have hiFix : ((b*K : ℕ) : ℤ)+mid = ((b*(K-L) : ℕ) : ℤ) := by
    dsimp [mid]
    push_cast [Int.ofNat_sub hLK]
    ring
  have hoFix : ((b*g : ℕ) : ℤ)-mid = ((b*(g+L) : ℕ) : ℤ) := by
    dsimp [mid]
    ring
  have hprob : (∑ π ∈ S.filter (fun π => ¬test (pool π mid)), μ π) = p := by
    have law := uniform_group_chain_pool (K := b*K) (g := b*g) (z := mid)
      (by rw [hiFix]; exact_mod_cast hI) (by rw [hoFix]; exact_mod_cast hO)
      σ τ (fun U => if ¬test U then (1 : ℝ) else 0)
    rw [hiFix,hoFix,Int.toNat_natCast,Int.toNat_natCast] at law
    change (𝔼 π, if ¬test (pool π mid) then (1 : ℝ) else 0) = p at law
    rw [← law, ← havg, sum_filter]
    exact sum_congr rfl (fun π _ => by split_ifs <;> simp)
  have hp0 : 0 ≤ p := by rw [← hprob]; exact sum_nonneg fun π _ => by dsimp [μ]; positivity
  obtain ⟨cap,θ,hθ,hh⟩ := signed_completed_merge_mean S μ lo mid hi hL hH pool test greedy
    (fun _ _ => by dsimp [μ]; positivity) hn (fun π _ => hclip π) (fun π _ => hcert π)
    meanL meanR sL sR C K b (by rw [havg]; exact hmean)
  refine ⟨cap,θ,hθ,?_⟩
  dsimp only at hh ⊢
  rw [havg,havg,hprob] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hclip' hp0))


/-- Private cap coins at the child nodes keep the uniform pool law
at the bad-pool offset. The repair charge ignores the private
randomness because the failing pool depends only on the order. -/
theorem completed_pool_failure_private {Ω : Type*} {m N n K g : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hn : ∑ x ∈ S, w x = 1)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (z : ℤ)
    (hI : (K : ℤ)+z ≤ m) (hO : (g : ℤ)-z ≤ N)
    (fail : Row n → Prop) [DecidablePred fail] :
    let P := (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))
    let weight := fun (xπ : Ω × (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) =>
      w xπ.1 / (P.card : ℝ)
    let pool := fun (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) =>
      chainPool (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) K g z
    (∑ xπ ∈ (S ×ˢ P).filter (fun xπ => fail (pool xπ.2)), weight xπ) =
      𝔼 U ∈ productSlice m N ((K : ℤ)+z).toNat ((g : ℤ)-z).toNat,
        if fail (embedParts σ τ U) then (1 : ℝ) else 0 := by
  intro P weight pool
  have hlaw := uniform_group_chain_pool hI hO σ τ (fun U => if fail U then (1 : ℝ) else 0)
  rw [← hlaw, expect_eq_sum_div_card, sum_filter, sum_product]
  change (∑ x ∈ S, ∑ π ∈ P, if fail (pool π) then w x / (P.card : ℝ) else 0) =
    (∑ π ∈ P, if fail (pool π) then (1 : ℝ) else 0)/P.card
  rw [sum_comm]
  have he (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :
      (∑ x ∈ S, if fail (pool π) then w x/(P.card : ℝ) else 0) =
        (if fail (pool π) then (1 : ℝ) else 0)/P.card := by
    by_cases h : fail (pool π)
    · simp only [h,ite_true,← sum_div,hn]
    · simp [h]
  rw [sum_congr rfl (fun π _ => he π), sum_div]

end WindowTree
