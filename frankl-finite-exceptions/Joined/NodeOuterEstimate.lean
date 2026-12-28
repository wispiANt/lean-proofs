module

public import Joined.NodeOuterCharge
public import Joined.NodeOuterHit
public import Joined.NodeUniformEstimates

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_estimate :
    ∃ k₀ : ℕ, ∀ {m N n k l b q J : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P C T : ℝ) (D : Family n)
    (hC : 0 < C) (hc : ∀ x, |c x| ≤ C)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hb : q ≤ b) (hq : 20 ≤ q)
    (hk : 0 < k) (hl : 0 < l) (hm : b*k ≤ m) (hn : b*l ≤ N)
    (hQ : ((b*k:ℕ):ℝ)/m*(∑ x, c (σ x)^2) + ((b*l:ℕ):ℝ)/N*(∑ x, c (τ x)^2) ≤ T/4)
    (lo hi u v t : ℝ) (ht : 0 < t)
    (hlo : lo+2*C*J ≤ u) (hhi : v+2*C*J ≤ hi) (hu : -ε*P ≤ u)
    (hmin : u+t ≤ δ*P/(5*q)) (hmax : 2*δ*P ≤ v-t) (i : ℤ)
    (hk₀ : k₀ ≤ m) (hl₀ : k₀ ≤ N) (hcost : (b:ℝ)*(2*T/((b:ℝ)*t^2)) ≤ 1/4)
    (hcent : ∑ x, c (σ x) = 0) (hcent' : ∑ x, c (τ x) = 0)
    (hoff : (k:ℝ) = K + (i:ℝ)) (hi' : P ≤ |(i:ℝ)|) (hP : 0 ≤ P)
    (hlow : h₀-5*P ≤ lo) (hhigh : hi ≤ h₀+5*P)
    (hsmall : h₀-P/8 ≤ u+t) (hlarge : v-t ≤ h₀+P/8)
    (s w U : ℝ) (hs : |s*(i:ℝ)| * (2*C) ≤ 1) (hs' : 0 ≤ s) (hw : w*C ≤ 1) (hw' : 0 ≤ w),
    let H := nodeStrip σ τ I c K k l h₀ lo hi D
    let d := density (productSlice m N k l) (· ∈ H)
    let S := productSlice m N (b*k) (b*l)
    let p := 𝔼 Y ∈ S, nodePoolIndicator I c K g L M q J h₀ δ ε P D b i (embedParts σ τ Y)
    let a := ((b*k-k:ℕ):ℝ)/(m-(k:ℝ))
    let f := ((b*l-l:ℕ):ℝ)/(N-(l:ℝ))
    let V := a*(∑ x, c (σ x)^2) + f*(∑ x, c (τ x)^2)
    |f-a| * U ≤ P →
    p ≤ 4*((b:ℝ)^2*(2*d^(5/4:ℝ))) + 2*b*(d*Real.exp ((s*i)^2*V - s*(b*(i:ℝ)^2/2)) +
      2*Real.exp (w^2*((l:ℝ)/N*(∑ x, c (τ x)^2)) - w*U)) + Real.exp (-T/(2*C^2)) := by
  classical
  obtain ⟨k₀,hdbl⟩ := node_double_rejection
  refine ⟨k₀,?_⟩
  intro m N n k l b q J σ τ I hin hout c K g L M h₀ δ ε P C T D hC hc hsize hkl hb hq
    hk hl hm hn hQ lo hi u v t ht hlo hhi hu hmin hmax i hk₀ hl₀ hcost hcent hcent' hoff
    hi' hP hlow hhigh hsmall hlarge s w U hs hs' hw hw' H d S p a f V hf
  let E := S.filter fun U => nodePoolEvent I c K g L M q J h₀ δ ε P D b i (embedParts σ τ U)
  have hp : p = density S (· ∈ E) := by
    rw [density,filter_mem_eq_inter,inter_eq_right.mpr (show E ⊆ S from filter_subset _ _)]
    exact expect_indicator_eq S (fun U => nodePoolEvent I c K g L M q J h₀ δ ε P D b i (embedParts σ τ U))
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr (U : RowPair m N) (hU : U ∈ E) :
      nodeResidual I c K b h₀ (embedParts σ τ U)/(b:ℝ) ∈ Set.Icc (u+t) (v-t) := by
    obtain ⟨_,_,_,_,h₁,h₂⟩ := (mem_filter.mp hU).2
    simp only [Nat.cast_ofNat] at h₁ h₂
    constructor
    · apply hmin.trans
      rw [le_div_iff₀ hb']
      exact le_trans (le_of_eq (by ring)) h₁
    · apply le_trans _ hmax
      rw [div_le_iff₀ hb']
      exact h₂.trans_eq (by ring)
  obtain ⟨G,hG,he,hbound,hgood⟩ := node_pool_truncate σ τ I hin hout c K h₀ u v t C T
    ht hC hc hk hl (by omega) hm hn hQ E hr
  have hfail (U : RowPair m N) (hU : U ∈ G) := (mem_filter.mp (he hU)).2.2.2.2.1
  have hmk : 5*k ≤ m := (Nat.mul_le_mul_right k (by omega : 5 ≤ b)).trans hm
  have hnl : 5*l ≤ N := (Nat.mul_le_mul_right l (by omega : 5 ≤ b)).trans hn
  let dbl (Y : RowPair m N) := 𝔼 X ∈ poolPartitions b k Y.1 ×ˢ poolPartitions b l Y.2,
    if 2 ≤ (univ.filter fun i => packedRow X i ∈ H).card then (1:ℝ) else 0
  have hhit (Y : RowPair m N) (hy : Y ∈ G) (hd : dbl Y ≤ 1/4) :
      1/(2*(b:ℝ)) ≤ density (Y.1.powersetCard k ×ˢ Y.2.powersetCard l) (· ∈ H) :=
    (node_small_hit σ τ I hin hout c K g L M q J h₀ δ ε P C D hsize hkl (by omega) hb
      hC.le hc lo hi u v hlo hhi hu Y (hG hy) (hfail Y hy)
      ((mul_le_mul_of_nonneg_left (hgood Y hy) hb'.le).trans hcost) hd).trans (node_outer_hit H Y)
  have hrow (X : RowPair m N) (hx : X ∈ H) :
      |(∑ x ∈ X.1, c (σ x))+(∑ x ∈ X.2, c (τ x))-(i:ℝ)| ≤ 5*P := by
    obtain ⟨hX,_,hlow',hhigh'⟩ := mem_filter.mp hx
    unfold nodeResidual at hlow' hhigh'
    rw [(node_embedded_counts σ τ I hin hout X hX).2,node_embedded_sum σ τ I hin hout c X,
      Nat.cast_one] at hlow' hhigh'
    rw [abs_le]
    constructor <;> linarith only [hlow',hhigh',hoff,hlow,hhigh]
  have hpool (Y : RowPair m N) (hy : Y ∈ G) :
      |(∑ x ∈ Y.1, c (σ x))+(∑ x ∈ Y.2, c (τ x))-b*(i:ℝ)| ≤ b*P/8 := by
    obtain ⟨h₁,h₂⟩ := hr Y (he hy)
    have h₃ := (le_div_iff₀ hb').mp (hsmall.trans h₁)
    have h₄ := (div_le_iff₀ hb').mp (h₂.trans hlarge)
    unfold nodeResidual at h₃ h₄
    rw [(node_embedded_counts σ τ I hin hout Y (hG hy)).2,node_embedded_sum σ τ I hin hout c Y,
      Nat.cast_mul,hoff] at h₃ h₄
    rw [abs_le]
    constructor <;> linarith only [h₃,h₄]
  have h := node_outer_charge (by omega : 20 ≤ b) (by omega : k < m) (by omega : l < N)
    hm hn (fun x => c (σ x)) (fun x => c (τ x)) C P U i s w hcent hcent' (fun _ => hc _)
    (fun _ => hc _) hs hs' hP hi' hw hw' hC.le G H dbl
    (fun _ => expect_nonneg fun _ _ => by split <;> norm_num) hrow hpool hhit hf
  rw [hp]
  exact hbound.trans (add_le_add (h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hdbl hk₀ hl₀ hmk hnl hm hn H) (by norm_num)) le_rfl)) le_rfl)

end Window.Pairs
