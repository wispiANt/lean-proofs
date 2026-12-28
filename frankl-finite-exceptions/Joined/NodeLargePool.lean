module

public import Joined.NodeMissingDensity
public import Joined.NodeSinglePass
public import Joined.Tree.PoolEntropy

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_large_pool (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {m N n k l b : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K g L M J : ℕ) (h₀ δ ε P C : ℝ) (D : Family n)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hJ : 1 ≤ J) (hq' : q ≤ b)
    (hC : 0 ≤ C) (hc : ∀ x, |c x| ≤ C) (hs : 2*C ≤ ε*P/2)
    (hσ : StrictMono σ) (hτ : StrictMono τ) (hscore : NodeScore I c) (hD : Shifted D)
    (hk : 0 < k) (hl : 0 < l) (hb : 8 ≤ b) (hm : b*k ≤ m) (hn : b*l ≤ N)
    (lo hi u v : ℝ) (hlo : lo ≤ u) (hhi : v ≤ hi) (hu : -ε*P/2 ≤ u)
    (E : Finset (RowPair m N)) (hE : E ⊆ productSlice m N (b*k) (b*l))
    (hfail : ∀ U ∈ E, ¬ nodePass I c K g L M q J h₀ δ ε P D b (embedParts σ τ U))
    (htyp : ∀ U ∈ E, density (U.1.powersetCard k ×ˢ U.2.powersetCard l)
      (· ∈ nodeAtypical σ τ I c K k l h₀ u v) ≤ κ),
    let d := density (productSlice m N k l) (· ∈ nodeStrip σ τ I c K k l h₀ lo hi D)
    d^(κ/2) ≤ 1/2 → density (productSlice m N (b*k) (b*l)) (· ∈ E) ≤ d^(κ*b/2) := by
  obtain ⟨κ,hκ,hrepair⟩ := node_dense_repair q hq
  refine ⟨κ/2,by positivity,?_⟩
  intro m N n k l b σ τ I hin hout c K g L M J h₀ δ ε P C D hsize hkl hJ hq' hC hc hs
    hσ hτ hscore hD hk hl hb hm hn lo hi u v hlo hhi hu E hE hfail htyp d hsmall
  refine pool_event_entropy hk hl (by omega) hm hn E (nodeStrip σ τ I c K k l h₀ lo hi D)
    hE (filter_subset _ _) (κ/2) (by positivity) ?_ hsmall
  intro U hU
  by_contra! hmiss
  apply hfail U hU
  apply node_single_pass σ τ I hin hout c K g L M J h₀ δ ε P C D hsize hkl hJ hq' hC hc hs U
  apply hrepair hk hl hb _ U (hE hU) (acceptedProductSlice_shifted σ τ _
    (node_safe_shifted I c K h₀ ε P D hscore hD) (hout.symm.mono_left hin) hσ hτ)
  exact (node_missing_density σ τ I c K h₀ ε P lo hi u v D hlo hhi hu U).trans
    (by linarith only [htyp U hU,hmiss])

end Window.Pairs
