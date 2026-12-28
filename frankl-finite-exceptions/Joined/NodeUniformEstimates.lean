module

public import Joined.NodeLargePool
public import Joined.NodePoolCost
public import Joined.NodePoolTruncate
public import Joined.NodeSmallPool

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_uniform_estimates (q J : ℕ) (hq : 8 ≤ q) (hJ : 0 < J) :
    ∃ (κ C₁ c₁ : ℝ) (k₀ : ℕ), 0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧
    ∀ {m N n k l b : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P C T : ℝ) (D : Family n)
    (hscore : NodeScore I c) (hD : Shifted D)
    (hC : 0 < C) (hc : ∀ x, |c x| ≤ C) (hs : 2*C ≤ ε*P/2)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hb : q ≤ b)
    (hk : 0 < k) (hl : 0 < l) (hm : b*k ≤ m) (hn : b*l ≤ N)
    (hQ : ((b*k:ℕ):ℝ)/m*(∑ x, c (σ x)^2) + ((b*l:ℕ):ℝ)/N*(∑ x, c (τ x)^2) ≤ T/4)
    (lo hi u v t : ℝ) (ht : 0 < t)
    (hlo : lo+2*C*J ≤ u) (hhi : v+2*C*J ≤ hi) (hu : 0 ≤ u)
    (hmin : u+t ≤ δ*P/(5*q)) (hmax : 2*δ*P ≤ v-t) (i : ℤ),
    let H := nodeStrip σ τ I c K k l h₀ lo hi D
    let d := density (productSlice m N k l) (· ∈ H)
    let S := productSlice m N (b*k) (b*l)
    let p := 𝔼 U ∈ S, nodePoolIndicator I c K g L M q J h₀ δ ε P D b i (embedParts σ τ U)
    let tail := Real.exp (-T/(2*C^2))
    (2*T/((b:ℝ)*t^2) ≤ κ → d^(κ/2) ≤ 1/2 → p ≤ d^(κ*b/2) + tail) ∧
    (k₀ ≤ k → k₀ ≤ l → (b:ℝ)*(2*T/((b:ℝ)*t^2)) ≤ 1/4 → d ≤ 1/(4*b) →
      p ≤ 4*((b:ℝ)^2*(2*d^(5/4:ℝ))) + 16*(b:ℝ)^2*(C₁*d^(1+c₁)/b + d/(b:ℝ)^(J+1)) + tail) := by
  classical
  obtain ⟨κ,hκ,large⟩ := node_large_pool q (by omega)
  obtain ⟨C₁,c₁,k₀,hC₁,hc₁,small⟩ := node_small_pool J hJ
  refine ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁,?_⟩
  intro m N n k l b σ τ I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hsize hkl hb hk hl hm hn hQ lo hi u v t ht hlo hhi hu hmin hmax i H d S p tail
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
  have h₀' : 0 ≤ 2*C*J := by positivity
  rw [hp]
  constructor
  · intro hcost hd
    apply hbound.trans
    refine add_le_add ?_ le_rfl
    exact large σ τ I hin hout c K g L M J h₀ δ ε P C D hsize hkl hJ hb hC.le hc hs
      hσ hτ hscore hD hk hl (by omega) hm hn lo hi u v (by linarith) (by linarith)
      (by linarith) G hG hfail (fun U hU => (hgood U hU).trans hcost) hd
  · intro hk' hl' hcost hd
    have hmk : 5*k ≤ m := (Nat.mul_le_mul_right k (by omega : 5 ≤ b)).trans hm
    have hnl : 5*l ≤ N := (Nat.mul_le_mul_right l (by omega : 5 ≤ b)).trans hn
    have h := small hk' hl' hmk hnl hm hn σ τ I hin hout c K g L M q h₀ δ ε P C D hsize
      hkl (by omega) hb hC.le hc lo hi u v hlo hhi (by linarith) G ∅ hfail
      (fun U hU _ => (mul_le_mul_of_nonneg_left (hgood U hU) hb'.le).trans hcost) hd
    have hz : density S (· ∈ (∅ : Finset (RowPair m N))) = 0 := by simp [density]
    rw [show density (productSlice m N (b*k) (b*l)) (· ∈ (∅ : Finset (RowPair m N))) = 0 from hz,
      zero_add] at h
    exact hbound.trans (add_le_add h le_rfl)

end Window.Pairs
