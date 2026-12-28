module

public import Joined.Tree.FirstGroupEstimate
public import Joined.Tree.TreeMean

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

/-- Below completion the test is a partition into clipped rows. -/
noncomputable def CompletedOrderData.clippedCutoff (A : CompletedOrderData m N n) (b : ℕ)
    (π : OrderPair m N) : ℤ :=
  lastPassing (A.lo b) (A.hi b) (fun z =>
    clippedPartition A.family (univ.map A.inside) b (A.K+A.g) (A.K-A.M) (A.K+A.L)
      (A.pool b π z))

/-- The prefix cutoff of an incomplete group dominates the realized
greedy sum of its two clipped children. -/
theorem clipped_group_greedy_dominated {r a b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hL : A.L ≤ A.M) (hrows : 5*(a+b) ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (π : OrderPair m N) :
    A.initialGreedy a b π ≤ A.clippedCutoff (a+b) π := by
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
  have hs' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hσ,hτ]
  have hclip (k : ℕ) : A.lo k ≤ A.hi k :=
    (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg A.M)).trans
      (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  obtain ⟨hb,hp⟩ := clipped_greedy_partition (a := a) (b := b) (D := A.family)
    hD σ τ hd' hs' hL hrows hMK hMg hI hO (A.hi a) (A.hi b) (hclip a) (hclip b)
  let z := A.initialGreedy a b π
  have hb' : z ∈ Icc (A.lo (a+b)) (A.hi (a+b)) := by
    simp only [hσ] at hb
    exact hb
  have hp' : clippedPartition A.family (univ.map A.inside) (a+b) (A.K+A.g)
      (A.K-A.M) (A.K+A.L) (A.pool (a+b) π z) := by
    simp only [hσ] at hp
    exact hp
  change z ≤ A.clippedCutoff (a+b) π
  unfold CompletedOrderData.clippedCutoff lastPassing
  classical
  apply le_max'
  rcases eq_or_lt_of_le (mem_Icc.mp hb').1 with he | he
  · exact mem_insert.mpr (Or.inl he.symm)
  · exact mem_insert_of_mem (@mem_filter ℤ _ (fun w => Classical.propDecidable
      (clippedPartition A.family (univ.map A.inside) (a+b) (A.K+A.g) (A.K-A.M) (A.K+A.L)
        (A.pool (a+b) π w))) _ _ |>.mpr ⟨mem_Ioc.mpr ⟨he,(mem_Icc.mp hb').2⟩,hp'⟩)

/-- A child merger loses at most its permitted local mean error
before the completion cap is used. -/
theorem clipped_group_step_mean {r a b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hL : A.L ≤ A.M) (hrows : 5*(a+b) ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (E : ℝ)
    (hmean : (𝔼 π, (A.clippedCutoff a π : ℝ))+(𝔼 π, (A.clippedCutoff b π : ℝ)) ≤
      (𝔼 π, (A.initialGreedy a b π : ℝ))+E) :
    (𝔼 π, (A.clippedCutoff a π : ℝ))+(𝔼 π, (A.clippedCutoff b π : ℝ)) ≤
      (𝔼 π, (A.clippedCutoff (a+b) π : ℝ))+E := by
  apply hmean.trans
  exact add_le_add (expect_le_expect (fun π _ => Int.cast_le.mpr
    (clipped_group_greedy_dominated A hD hd hsep hL hrows hMK hMg hI hO π))) le_rfl

end WindowTree

namespace WindowTree

/-- The first half of the list of paired leaves, with a possible
single row placed last. It uses an even number of rows. -/
def pairedGroupLeft (b : ℕ) : ℕ := 2*((b+1)/4)

/-- The before-completion bisection preserves the exact number of pairs. -/
theorem paired_group_split (b : ℕ) (hb : 3 ≤ b) :
    let l := pairedGroupLeft b
    let r := b-l
    l+r = b ∧ 0 < l ∧ 0 < r ∧ l ≤ 4*r ∧ r ≤ 4*l ∧ l/2+r/2 = b/2 := by
  dsimp [pairedGroupLeft]
  omega

/-- Induct inside a completed group before taking its final cap.
The merging errors are bounded by b² times a per-row error. The
paired leaves retain exactly one gain per pair. -/
theorem clipped_group_mean_from_pairs {m N n r B : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hL : A.L ≤ A.M) (hrows : 5*B ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (μ gain e : ℝ) (he : 0 ≤ e)
    (hone : μ = 𝔼 π, (A.clippedCutoff 1 π : ℝ))
    (hpair : 2*μ+gain ≤ (𝔼 π, (A.clippedCutoff 2 π : ℝ))+2*e)
    (hmerge : ∀ a b, 0 < a → 0 < b → a+b ≤ B → a ≤ 4*b → b ≤ 4*a →
      (𝔼 π, (A.clippedCutoff a π : ℝ))+(𝔼 π, (A.clippedCutoff b π : ℝ)) ≤
        (𝔼 π, (A.initialGreedy a b π : ℝ))+((a+b : ℕ) : ℝ)*e) :
    ∀ b, 0 < b → b ≤ B →
      μ*b+gain*((b/2 : ℕ) : ℝ) ≤ (𝔼 π, (A.clippedCutoff b π : ℝ))+(b : ℝ)^2*e := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hkB
    by_cases hk' : 3 ≤ k
    · let l := pairedGroupLeft k
      let s := k-l
      obtain ⟨hs,hl,hr',hlr,hrl,hp⟩ := paired_group_split k hk'
      obtain ⟨hl',hr''⟩ : l < k ∧ s < k := by omega
      have hℓ := ih l hl' hl (hl'.le.trans hkB)
      have h𝓇 := ih s hr'' hr' (hr''.le.trans hkB)
      have h := clipped_group_step_mean A hD hd hsep hL
        (show 5*(l+s) ≤ 3*r by rw [hs]; omega) hMK hMg hI hO
        (((l+s : ℕ) : ℝ)*e) (hmerge l s hl hr' (hs.symm ▸ hkB) hlr hrl)
      rw [hs] at h
      have he' : ((l : ℝ)^2+(s : ℝ)^2+k)*e ≤ (k : ℝ)^2*e := by
        have hls : (l : ℝ)+(s : ℝ) = k := by exact_mod_cast hs
        have hL' : (1 : ℝ) ≤ l := by exact_mod_cast hl
        have hR' : (1 : ℝ) ≤ s := by exact_mod_cast hr'
        apply mul_le_mul_of_nonneg_right _ he
        nlinarith only [hls,mul_nonneg (sub_nonneg.mpr hL') (sub_nonneg.mpr hR'),hL',hR']
      have hpair' : (((l/2 : ℕ) : ℝ))+((s/2 : ℕ) : ℝ) = ((k/2 : ℕ) : ℝ) := by exact_mod_cast hp
      have hk' : (l : ℝ)+(s : ℝ) = k := by exact_mod_cast hs
      nlinarith only [hℓ,h𝓇,h,he',congrArg (gain * ·) hpair',congrArg (μ * ·) hk']
    · interval_cases k
      · norm_num at hone ⊢
        linarith only [hone,he]
      · norm_num at hpair ⊢
        linarith only [hpair,he]

/-- The first completed cap inherits the within-group pair gain and
charges just its own bad-pool loss on top of the clipping errors. -/
theorem first_group_mean_with_pair_gain {m N n r B k : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hL : A.L < A.M) (hrows : 5*B ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (μ gain e c h : ℝ) (he : 0 ≤ e)
    (hc : 0 ≤ c) (hh : 2 ≤ h) (hk : 3 ≤ k) (hkB : k ≤ B)
    (hclip : (2*(k : ℤ)-1)*A.L ≤ A.M)
    (hone : μ = 𝔼 π, (A.clippedCutoff 1 π : ℝ))
    (hpair : 2*μ+gain ≤ (𝔼 π, (A.clippedCutoff 2 π : ℝ))+2*e)
    (hmerge : ∀ a b, 0 < a → 0 < b → a+b ≤ B → a ≤ 4*b → b ≤ 4*a →
      (𝔼 π, (A.clippedCutoff a π : ℝ))+(𝔼 π, (A.clippedCutoff b π : ℝ)) ≤
        (𝔼 π, (A.initialGreedy a b π : ℝ))+((a+b : ℕ) : ℝ)*e) :
    ∃ cap : AdjacentRankCap,
      μ*k+gain*((k/2 : ℕ) : ℝ) ≤ A.signedMean k cap+(k : ℝ)^2*e+2*k*A.M*A.failure k ∧
      A.risk k cap c h ≤ (1+c)*((k : ℝ)*(A.M+A.L))^2 := by
  let l := pairedGroupLeft k
  let s := k-l
  obtain ⟨hs,hl,hr,hlr,hrl,hp⟩ := paired_group_split k hk
  have hmean := clipped_group_mean_from_pairs A hD hd hsep hL.le hrows hMK hMg hI hO
    μ gain e he hone hpair hmerge
  have h₁ : l ≤ B := by omega
  have h₂ : s ≤ B := by omega
  have h₃ : l+s ≤ B := hs.symm ▸ hkB
  have hℓ := hmean l hl h₁
  have h𝓇 := hmean s hr h₂
  have hmerge' := hmerge l s hl hr h₃ hlr hrl
  obtain ⟨cap,hm,hR⟩ := first_completed_group_cap A hD hd hsep (by omega : 0 < l+s) hL
    (show 5*(l+s) ≤ 3*r by omega) hMK hMg
    (by rwa [hs]) hI hO c h hc hh
  rw [hs] at hm hR hmerge'
  have hls : (l : ℝ)+(s : ℝ) = k := by exact_mod_cast hs
  have hp' : ((l/2 : ℕ) : ℝ)+((s/2 : ℕ) : ℝ) = ((k/2 : ℕ) : ℝ) := by exact_mod_cast hp
  have he' : ((l : ℝ)^2+(s : ℝ)^2+k)*e ≤ (k : ℝ)^2*e := by
    have hL' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hR' : (1 : ℝ) ≤ s := by exact_mod_cast hr
    apply mul_le_mul_of_nonneg_right _ he
    nlinarith only [hls,mul_nonneg (sub_nonneg.mpr hL') (sub_nonneg.mpr hR'),hL',hR']
  rw [hls] at hm
  exact ⟨cap,by nlinarith only [hℓ,h𝓇,hm,hmerge',he',congrArg (gain * ·) hp',congrArg (μ * ·) hls],hR⟩

end WindowTree
