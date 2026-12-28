module

public import Joined.NodeBiasMgf
public import Joined.NodeDesignMoment
public import Joined.NodeDesignSquare
public import Joined.NodeUniformExp

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_bias {a b m N n s : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (A M : Row m) (label : Fin s ↪ Fin N) (T : Row N) (ha : Aᶜ.card = a) (hb : (univ.map label)ᶜ.card = b)
    (hM : M ⊆ A) (hT : T ⊆ univ.map label) (w : Fin m → ℝ) (v : Fin N → ℝ)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin b ↪ Fin n)
    (hord : ∀ π ρ, StrictMono (σ π) ∧ StrictMono (τ ρ) ∧
      univ.map (σ π) = (π • Aᶜ).map φ ∧ univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ)
    (I : Row n) (hin : univ.map φ ⊆ I) (hout : Disjoint (univ.map ψ) I)
    (Q : Row N) (hq : Q ⊆ univ.map label) (K g k l j u : ℕ) (i : ℤ)
    (hk : k ≤ a) (hl : l ≤ b) (hi : (k:ℤ) = K+i) (hi' : (l:ℤ) = (↑(g-Q.card:ℕ):ℤ)-i)
    (hj : T.card = j+u) (hu : (T ∩ Q).card = u) (X Y : ℝ)
    (hx : NodeTiltBound k M.card 0 w X) (hy : NodeTiltBound (l+Q.card) j u v Y)
    (c : Fin n → ℝ) (t C Z : ℝ) (hm : k ≤ m) (hn : l+Q.card ≤ N)
    (h₁ : ∑ x, c (φ x) = 0) (h₂ : ∑ x, c (ψ x) = 0) (hc : ∀ x, |c x| ≤ C)
    (hz : ((k:ℝ)/m)*(∑ x, c (φ x)^2)+(((l+Q.card:ℕ):ℝ)/N)*(∑ x, c (ψ x)^2) ≤ Z) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let R (ρ : Equiv.Perm (Fin N)) := (ρ • Q).map ψ
    (∑ x, nodeDesignMass F G x * Real.exp (t*nodeBias (σ x.1) (τ x.2) (R x.2) c K g i)) ≤
      Real.exp (X+Y) + Real.exp ((2*t)^2*Z*Real.exp (|2*t| * C)) := by
  intro F G R
  obtain ⟨σ',τ',h',hr⟩ := node_design_square φ ψ A M (univ.map label) T ha hb hM hT w v hw hv
  have eσ : σ' = σ := by
    funext π
    exact node_order_unique _ _ (h' π 1).1 (hord π 1).1
      ((h' π 1).2.2.1.trans (hord π 1).2.2.1.symm)
  have eτ : τ' = τ := by
    funext ρ
    exact node_order_unique _ _ (h' 1 ρ).2.1 (hord 1 ρ).2.1
      ((h' 1 ρ).2.2.2.1.trans (hord 1 ρ).2.2.2.symm)
  subst σ' τ'
  have hp := (node_design_mass F G (fun _ => prod_pos fun _ _ => hw _)
    (fun _ => prod_pos fun _ _ => hv _)).1
  have hs := hr Q hq k l j u hk hl hj hu X Y hx hy (fun Z => Real.exp (t*∑ x ∈ Z, c x))
  refine le_trans ?_ (hs.trans (add_le_add le_rfl (node_uniform_exp φ ψ I hin hout c t C Z
    hm hn h₁ h₂ hc hz)))
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
  have hi₀ : univ.map (σ x.1) ⊆ I := (hord _ x.2).2.2.1.le.trans
    ((map_subset_map.mpr (subset_univ _)).trans hin)
  have ho₀ : Disjoint (univ.map (τ x.2)) I := by
    rw [(hord x.1 _).2.2.2]; exact hout.mono_left (map_subset_map.mpr (subset_univ _))
  have hf : Disjoint (R x.2) I := hout.mono_left (map_subset_map.mpr (subset_univ _))
  exact node_bias_mgf _ _ _ _ _ _ (ho₀.symm.mono_left hi₀)
    (disjoint_union_left.mpr ⟨hf.symm.mono_left hi₀,(h' x.1 x.2).2.2.2.2 Q hq⟩) hk hl hi
    (by simpa only [R,card_map,card_smul_finset] using hi')

end Window.Pairs
