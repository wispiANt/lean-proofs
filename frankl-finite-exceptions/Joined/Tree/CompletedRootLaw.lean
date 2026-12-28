module

public import Joined.Tree.DeletedRoot
public import Joined.Tree.RandomizedRoot

@[expose] public section

open Finset Window

namespace WindowTree

/-- For any completed non-root group, both lengths remain feasible
throughout the signed clip. -/
theorem completed_prefix_sizes {m N n r b : ℕ} (A : CompletedOrderData m N n)
    (hb : 5*b ≤ 3*r) (hLM : A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (z : ℤ) (hz : z ∈ Icc (A.lo b) (A.hi b)) :
    0 ≤ (b : ℤ)*A.K+z ∧ (b : ℤ)*A.K+z ≤ m ∧
      0 ≤ (b : ℤ)*A.g-z ∧ (b : ℤ)*A.g-z ≤ N := by
  have h := greedy_room_of_group_size r b 0 A.K A.g A.L A.M m N
    (by simpa using hb) hLM hMK hMg hI hO z 0 hz (by simp)
  dsimp only at h
  obtain ⟨hi,ho,_,_,hi',ho'⟩ := h
  simp only [Nat.zero_mul,Nat.cast_zero,add_zero,sub_zero] at hi' ho'
  rw [Int.toNat_of_nonneg hi] at hi'
  rw [Int.toNat_of_nonneg ho] at ho'
  push_cast at hi ho hi' ho'
  exact ⟨hi,hi',ho,ho'⟩

/-- On the actual completed prefixes every rank above the artificial
bottom and below the randomized cap passes the repair test. -/
theorem completed_capped_survival {m N n r b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hb : 5*b ≤ 3*r) (hLM : A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (π : OrderPair m N) (cap : AdjacentRankCap) (coin : Bool) (z : ℤ)
    (hz : A.lo b < z)
    (hc : z ≤ min (A.cutoff b π) (A.lo b+cap.cutoff+(if coin then 1 else 0))) :
    z ≤ A.hi b ∧ A.test b (A.pool b π z) := by
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  have hσ := permuted_order_labels A.inside π.1
  have hτ := permuted_order_labels A.outside π.2
  have hclip : A.lo b ≤ A.hi b := by
    apply le_trans (b := (0 : ℤ))
    · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    · exact mul_nonneg (by positivity) (by positivity)
  have hhi := hc.trans ((min_le_left ..).trans ((lastPassing_bounds hclip
    (fun t => A.test b (A.pool b π t))).2))
  have hn : ∀ s t, A.lo b < s → s ≤ t → t ≤ A.hi b →
      A.test b (A.pool b π t) → A.test b (A.pool b π s) := by
    have h := completed_chainBlock_nesting (rows := b) (d := A.K+A.g)
      (upper := A.K+A.L) (budget := A.J*b/A.q) σ τ
      (by simpa only [σ,τ,hσ,hτ] using hd)
      (by simpa only [σ,τ,hσ,hτ] using hsep)
      hD 0 0 (b*A.K) (b*A.g) (A.lo b) (A.hi b) (fun u hu => by
        have h' := completed_prefix_sizes A hb hLM hMK hMg hI hO u
          (mem_Icc.mpr ⟨(mem_Ioc.mp hu).1.le,(mem_Ioc.mp hu).2⟩)
        simpa using h')
    simpa only [chainBlock_zero,σ,τ,hσ,CompletedOrderData.test,CompletedOrderData.pool] using h
  exact ⟨hhi,(lastPassing_survival (fun t => A.test b (A.pool b π t))
    (mem_Ioc.mpr ⟨hz,hhi⟩) hn).mp (hc.trans (min_le_left ..))⟩

/-- The top two completed groups obey the root bound with their
actual signed randomized caps, including after deleting inside labels. -/
theorem completed_randomized_root_deleted {a : Parameters} {m N b₁ b₂ deleted z₀ : ℕ}
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family)
    (hs : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hparts : (univ \ ((univ.map A.inside) ∪ (univ.map A.outside))).card = deleted)
    (hwidth : m+deleted = a.t+a.r*A.K) (hg : N+z₀ ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hzt : z₀+deleted ≤ a.t) (hr : b₁+b₂ = a.r)
    (hbudget : A.J*b₁/A.q+A.J*b₂/A.q < z₀) (hrow : A.K+A.g = a.d)
    (hsize₁ : 5*b₁ ≤ 3*a.r) (hsize₂ : 5*b₂ ≤ 3*a.r)
    (hr₁ : b₁ ≤ 4*b₂) (hr₂ : b₂ ≤ 4*b₁) (hML : 4*A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N)
    (cap₁ cap₂ : AdjacentRankCap) :
    A.signedMean b₁ cap₁+A.signedMean b₂ cap₂ ≤ (z₀ : ℝ)-1 := by
  rw [← Int.cast_natCast]
  apply completed_node_randomized_root_mean A b₁ b₂ cap₁ cap₂ (z₀ : ℤ)
  · intro c d π
    let π' : OrderPair m N := (π.1*Fin.revPerm,π.2*Fin.revPerm)
    let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    let x := min (A.cutoff b₁ π) (A.lo b₁+cap₁.cutoff+(if c then 1 else 0))
    let y := min (A.cutoff b₂ π') (A.lo b₂+cap₂.cutoff+(if d then 1 else 0))
    have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
    have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
    have hLM : A.L ≤ A.M := by omega
    have hclip (b : ℕ) : A.lo b ≤ 0 ∧ 0 ≤ A.hi b :=
      ⟨mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity),mul_nonneg (by positivity) (by positivity)⟩
    have hcap (b : ℕ) (cap : AdjacentRankCap) (coin : Bool) :
        A.lo b ≤ A.lo b+cap.cutoff+(if coin then 1 else 0) := by split <;> omega
    have hx := lastPassing_bounds ((hclip b₁).1.trans (hclip b₁).2) (fun z => A.test b₁ (A.pool b₁ π z))
    have hy := lastPassing_bounds ((hclip b₂).1.trans (hclip b₂).2) (fun z => A.test b₂ (A.pool b₂ π' z))
    have hxLo : A.lo b₁ ≤ x := le_min hx.1 (hcap b₁ cap₁ c)
    have hyLo : A.lo b₂ ≤ y := le_min hy.1 (hcap b₂ cap₂ d)
    have hxHi : x ≤ A.hi b₁ := (min_le_left ..).trans hx.2
    have hyHi : y ≤ A.hi b₂ := (min_le_left ..).trans hy.2
    change x+y < (z₀ : ℤ)
    refine completed_root_cutoffs_deleted hD (K := A.K) (g := A.g) (upper := A.K+A.L)
      σ τ (by rwa [hσ,hτ]) hwidth hg (by omega) hzt hr hbudget _ _ x y hxLo hyLo
      (by have h1 := (hclip b₁).1; have h2 := (hclip b₂).1; omega) ?_ ?_ ?_ ?_
    · intro h
      rw [h]
      have h' : (b₂ : ℤ) ≤ 4*b₁ := by exact_mod_cast hr₂
      have hM : (4 : ℤ)*A.L ≤ A.M := by exact_mod_cast hML
      dsimp [CompletedOrderData.lo,CompletedOrderData.hi] at *
      nlinarith only [hyHi,mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg A.L),
        mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg b₁)]
    · intro h
      rw [h]
      have h' : (b₁ : ℤ) ≤ 4*b₂ := by exact_mod_cast hr₁
      have hM : (4 : ℤ)*A.L ≤ A.M := by exact_mod_cast hML
      dsimp [CompletedOrderData.lo,CompletedOrderData.hi] at *
      nlinarith only [hxHi,mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg A.L),
        mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg b₂)]
    · intro z hz hz'
      obtain ⟨hhi,ht⟩ := completed_capped_survival A hs hd hsep hsize₁ hLM hMK hMg hI hO π cap₁ c z hz hz'
      have ht' := completed_prefix_sizes A hsize₁ hLM hMK hMg hI hO z (mem_Icc.mpr ⟨hz.le,hhi⟩)
      refine ⟨ht'.1,ht'.2.2.1,?_⟩
      simpa only [CompletedOrderData.test,CompletedOrderData.pool,chainPool,Nat.cast_mul,hrow,← hσ,σ,τ] using ht
    · intro z hz hz'
      obtain ⟨hhi,ht⟩ := completed_capped_survival A hs hd hsep hsize₂ hLM hMK hMg hI hO π' cap₂ d z hz hz'
      have ht' := completed_prefix_sizes A hsize₂ hLM hMK hMg hI hO z (mem_Icc.mpr ⟨hz.le,hhi⟩)
      refine ⟨ht'.1,ht'.2.2.1,?_⟩
      rw [orderSuffix_eq_reversed_prefix,orderSuffix_eq_reversed_prefix,hσ]
      have hi : π'.1.toEmbedding.trans A.inside = Fin.revPerm.toEmbedding.trans σ :=
        Function.Embedding.ext fun _ => rfl
      have ho : π'.2.toEmbedding.trans A.outside = Fin.revPerm.toEmbedding.trans τ :=
        Function.Embedding.ext fun _ => rfl
      simpa only [CompletedOrderData.test,CompletedOrderData.pool,chainPool,Nat.cast_mul,hrow,hi,ho] using ht

end WindowTree
