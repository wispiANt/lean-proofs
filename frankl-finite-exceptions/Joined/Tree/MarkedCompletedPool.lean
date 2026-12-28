module

public import Joined.Tree.EmbeddedBadPool
public import Joined.Tree.ProductSlotLikelihood

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 750000 in
/-- At the repair rank of a completed group, the augmented pool is
read at fixed positions in both fully labeled parts. Under uniform
labels its failure obeys §25.1. Under independent weighted marks it
has the exact exponential likelihood correction of §25.3(b). -/
theorem marked_completed_pool_failure (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n k l b upper j i j' i' : ℕ},
        k₀ ≤ k → k₀ ≤ l → k+k ≤ m → l+l ≤ N →
        q ≤ b → b*k ≤ m → b*l ≤ N → k ≤ upper →
        ∀ (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n),
        Shifted D → Disjoint (univ.map σ) (univ.map τ) → StrictMono σ → StrictMono τ →
        ∀ (M P : Row m) (M' P' : Row N),
        M ∈ slice m (j+i) → P ∈ slice m (b*k) → (M∩P).card = i →
        M' ∈ slice N (j'+i') → P' ∈ slice N (b*l) → (M'∩P').card = i' →
        ∀ (w : Fin m → ℝ) (u : Fin N → ℝ), (∀ x, 0 < w x) → (∀ x, 0 < u x) →
        ∀ X Y : ℝ,
        (let Q (T : Row m) := Real.exp (logCellLikelihood univ w j i T)
         (𝔼 T ∈ slice m (b*k), (Q T/smean univ (b*k) Q-1)^2) ≤ Real.exp X-1) →
        (let Q (T : Row N) := Real.exp (logCellLikelihood univ u j' i' T)
         (𝔼 T ∈ slice N (b*l), (Q T/smean univ (b*l) Q-1)^2) ≤ Real.exp Y-1) →
        let δ := density (productSlice m N k l) (· ∉ acceptedProductSlice σ τ D k l)
        let bad (T : RowPair m N) := ¬upperRankRepair D (univ.map σ) b (k+l) upper (J*b/q)
          (embedParts σ τ T)
        let p := 𝔼 T ∈ productSlice m N (b*k) (b*l), if bad T then (1 : ℝ) else 0
        let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
        let V (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • M', u x
        let pTilt := (𝔼 π, 𝔼 ρ, W π*V ρ*(if bad (π • P,ρ • P') then (1 : ℝ) else 0))/
          ((𝔼 π, W π)*(𝔼 ρ, V ρ))
        (p ≤ 16*(δ/(b : ℝ)^(J-1))+C*b*δ^(1+c)+18*(b : ℝ)^2*δ^2) ∧
        (δ ≤ δ₀ → p ≤ δ^(κ*b)) ∧
        pTilt ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,hbase⟩ := bad_completed_group J q hJ hq
  refine ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,?_⟩
  intro m N n k l b upper j i j' i' hk hl hkm hlN hqb hbI hbO hupper σ τ D hD hd hσ hτ
    M P M' P' hM hP hMP hM' hP' hMP' w u hw hu X Y hX hY δ bad p W V pTilt
  have hu₀ := hbase hk hl hkm hlN hqb hbI hbO hupper σ τ D hD hd hσ hτ
  refine ⟨hu₀.1,hu₀.2,?_⟩
  exact actual_product_slot_event_bound M P M' P' hM hP hMP hM' hP' hMP' w u hw hu bad X Y hX hY

end WindowTree
