module

public import Joined.NodeRepairFloor
public import Joined.NodeRootExclusion
public import Joined.NodeRootResidual

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_root_surge {n a b t z : ℕ} (I F H X Y : Row n) (c : Fin n → ℝ)
    (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hadm : ∀ T : Fin (a+b) → Row n, (∀ i, T i ∈ D) →
      t ≤ (univ.filter fun x => ∀ i, x ∉ T i).card)
    (hzero : ∑ i, c i = 0) (hd : Disjoint X Y) (hmiss : univ \ (X ∪ Y ∪ F) = H)
    (hcount : ((X ∪ F) ∩ I).card + ((Y ∪ F) ∩ I).card = (a+b)*K+z)
    (ht : H.card+z = t) (hz : J*(a+b)/q < z)
    (ha : q ≤ a) (hb : q ≤ b) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hP : 0 ≤ P) (he : 0 ≤ ε) (hδ : 0 ≤ δ) (hs : ε*P+h₀ ≤ δ*P/10)
    (hx : a*(K-M) < ((X ∪ F) ∩ I).card) (hy : b*(K-M) < ((Y ∪ F) ∩ I).card)
    (hp : nodePass I c K g L M q J h₀ δ ε P D a (X ∪ F))
    (hp' : nodePass I c K g L M q J h₀ δ ε P D b (Y ∪ F)) :
    ((a+b:ℕ):ℝ)*δ*P/10 ≤ (∑ x ∈ F, c x) - ∑ y ∈ H, c y := by
  have h := node_root_residual I F H X Y c h₀ hzero hd hmiss hcount
  simp only [nodePass,not_le.mpr hx,not_le.mpr hy,not_lt.mpr ha,not_lt.mpr hb,ite_false,
    false_or] at hp hp'
  have hmiss' : (univ \ (X ∪ F ∪ (Y ∪ F))).card + J*(a+b)/q < t := by
    rw [show X ∪ F ∪ (Y ∪ F) = X ∪ Y ∪ F by ext;simp,hmiss];omega
  have h₁ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (a+b) : (0:ℝ) ≤ ↑(a+b:ℕ))
  have h₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hba : (b:ℝ) ≤ 4*a)
    (mul_nonneg hδ hP)
  have h₃ := mul_le_mul_of_nonneg_right (by exact_mod_cast hab : (a:ℝ) ≤ 4*b)
    (mul_nonneg hδ hP)
  have h₄ : 0 ≤ (a:ℝ)*ε*P := by positivity
  have h₅ : 0 ≤ (b:ℝ)*ε*P := by positivity
  have hz' : (0:ℝ) ≤ z := by positivity
  push_cast at h h₁ ⊢
  rcases hp with hX|hX <;> rcases hp' with hY|hY
  · linarith [show 0 ≤ (a:ℝ)*δ*P by positivity,show 0 ≤ (b:ℝ)*δ*P by positivity]
  · linarith [node_repair_floor I c K g L h₀ ε P D _ hY]
  · linarith [node_repair_floor I c K g L h₀ ε P D _ hX]
  · exact (node_root_exclusion I c K g L J q h₀ ε P D _ _ hadm hmiss' hX hY).elim

end Window.Pairs
