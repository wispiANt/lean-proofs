module

public import Joined.Tree.EmbeddedBadPool
public import Joined.Tree.UniformCompletedMerge

@[expose] public section

open Finset Window

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {Ω : Type*}

/-- For every actual completed-group chain, the failure charged by the
repair at its offset (-bL) satisfies both bad-pool bounds. The private
variables can be any finite normalized experiment. -/
theorem actual_completed_pool_failure (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n K g b L : ℕ}, L ≤ K → k₀ ≤ K-L → k₀ ≤ g+L →
        (K-L)+(K-L) ≤ m → (g+L)+(g+L) ≤ N →
        q ≤ b → b*(K-L) ≤ m → b*(g+L) ≤ N →
        ∀ (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n),
        Shifted D → Disjoint (univ.map σ) (univ.map τ) → StrictMono σ → StrictMono τ →
        ∀ (S : Finset Ω) (w : Ω → ℝ), (∑ x ∈ S, w x) = 1 →
        let δ := density (productSlice m N (K-L) (g+L))
          (· ∉ acceptedProductSlice σ τ D (K-L) (g+L))
        let P := (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))
        let mid := -(b : ℤ)*L
        let fail (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
          ¬upperRankRepair D (univ.map σ) b (K+g) (K+L) (J*b/q)
            (chainPool (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) (b*K) (b*g) mid)
        let p := ∑ xπ ∈ (S ×ˢ P).filter (fun xπ => fail xπ.2), w xπ.1/(P.card : ℝ)
        p ≤ 16*(δ/(b : ℝ)^(J-1))+C*b*δ^(1+c)+18*(b : ℝ)^2*δ^2 ∧
          (δ ≤ δ₀ → p ≤ δ^(κ*b)) := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,hbad⟩ := bad_completed_group J q hJ hq
  refine ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,?_⟩
  intro m N n K g b L hLK hK hg hm hN qb hIb hOb σ τ D hD hd hσ hτ S w hn δ P mid fail p
  have hiFix : ((b*K : ℕ) : ℤ)+mid = ((b*(K-L) : ℕ) : ℤ) := by
    dsimp [mid]
    push_cast [Int.ofNat_sub hLK]
    ring
  have hoFix : ((b*g : ℕ) : ℤ)-mid = ((b*(g+L) : ℕ) : ℤ) := by
    dsimp [mid]
    ring
  let E (X : Row n) :=
    ¬upperRankRepair D (univ.map σ) b (K+g) (K+L) (J*b/q) X
  have hI := show ((b*K : ℕ) : ℤ)+mid ≤ m by rw [hiFix]; exact_mod_cast hIb
  have hO := show ((b*g : ℕ) : ℤ)-mid ≤ N by rw [hoFix]; exact_mod_cast hOb
  have h := completed_pool_failure_private S w hn σ τ mid hI hO E
  dsimp only at h
  rw [hiFix,hoFix,Int.toNat_natCast,Int.toNat_natCast] at h
  change p = _ at h
  rw [h]
  have hb := hbad hK hg hm hN qb hIb hOb (by omega : K-L ≤ K+L) σ τ D hD hd hσ hτ
  dsimp only at hb
  rwa [show K-L+(g+L) = K+g by omega] at hb

end WindowTree
