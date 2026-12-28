module

public import FixedProof.Compose.TestOrders
public import FixedProof.Scores.DriftF

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last
set_option maxHeartbeats 1000000

variable {r n t u d m K L : ℕ}

/-- The rank-zero replacement in Lemma 43(b) for the modified test. The ambient
family supplies the geometric parameters of the clip, while its acceptance
rule is supplied by the rank-dependent test. -/
theorem Test.layerMeans_rank_zero {h η : ℝ} {F : Finset (Finset (Fin n))}
    (c₀ : Cut r n t u d m K h η F) (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {p₁ : ℝ} {R : ℤ}
    (hn : Num r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (hA : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r))
    {S C₀ : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C₀)
    (h2 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 2) ≤ C₀ * S ^ 2)
    (h5 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 5) ≤ C₀ * S ^ 5)
    {c : Fin n → ℝ} (hc : Centred m c)
    {G G' : ℝ → ℝ} {G₁ G₂ : ℝ} (h1 : 0 ≤ G₁) (h3 : 0 ≤ G₂) (g1 : ∀ x, |G' x| ≤ G₁)
    (g2 : ∀ x y, |G y - G x - G' x * (y - x)| ≤ G₂ * (y - x) ^ 2) :
    |MM (IU n m) (OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L (gd c G) -
      avg n m (fun σ => (f.cut σ : ℝ) * G (lin c (chain m d σ K)))| ≤
      40 * r * (2 * C₀ + 16) * (S ^ 2 / m) * (2 * G₁ * √(normSq c) + 8 * G₂ * normSq c) := by
  classical
  have hT : ∀ σ ∈ sides n m, -(((r - 1) * L : ℕ) : ℤ) ≤ f.cut σ ∧ f.cut σ ≤ L :=
    fun σ _ => by rw [← f.rowCut_zero]; exact ⟨f.rowCut_ge 0 σ, f.rowCut_le 0 σ⟩
  have hI (σ) (hs : σ ∈ sides n m) j (hj : j ∈ Ioc (-((((r - 1) * L : ℕ) : ℤ))) (L : ℤ)) :
      (if j ≤ f.cut σ then (1 : ℝ) else 0) = ii (f.acc j (chain m d σ (rank K j))) :=
    if_congr (f.cut_iff_acc s hn ⟨σ, hs⟩ hj) rfl rfl
  have bound := Sc.lemma43b_first c₀ s.LB hA (T := f.cut) hT
    (f := fun j X => ii (f.acc j X))
    (fun j X => by unfold ii; split <;> norm_num)
    (fun j X => by unfold ii; split <;> norm_num)
    hI hS hC h2 h5 hc h1 h3 (G := G) g1 g2
  rw [f.layerMeans_eq s hn c G]
  exact bound

end Last
