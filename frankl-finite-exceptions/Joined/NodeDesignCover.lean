module

public import Joined.NodeDesignTransfer

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_cover {m N a b n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (hφ : univ.map φ = I) (hψ : univ.map ψ = Iᶜ)
    (A : Row m) (D : Row N) (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin N))
    (σ : Fin a ↪ Fin n) (τ : Fin b ↪ Fin n)
    (hσ : univ.map σ = (π • Aᶜ).map φ) (hτ : univ.map τ = (ρ • Dᶜ).map ψ) :
    let F := (ρ • D).map ψ
    let H := (π • A).map φ
    univ.map σ ⊆ I ∧ Disjoint (univ.map τ ∪ F) I ∧
    Disjoint (univ.map σ ∪ univ.map τ) F ∧
    univ \ (univ.map σ ∪ univ.map τ ∪ F) = H := by
  intro F H
  have aux {k : ℕ} (e : Fin k ↪ Fin n) (p : Equiv.Perm (Fin k)) (S : Row k) :
      (p • Sᶜ).map e = univ.map e \ (p • S).map e := by
    rw [show Sᶜ = univ \ S by ext;simp,smul_finset_sdiff,smul_finset_univ,Finset.map_sdiff]
  rw [aux,hφ] at hσ
  rw [aux,hψ] at hτ
  have hF : F ⊆ Iᶜ := hψ ▸ map_subset_map.mpr (subset_univ _)
  have hH : H ⊆ I := hφ ▸ map_subset_map.mpr (subset_univ _)
  change univ.map σ = I \ H at hσ
  change univ.map τ = Iᶜ \ F at hτ
  rw [hσ,hτ]
  have hh : Iᶜ \ F ∪ F = Iᶜ := sdiff_union_of_subset hF
  refine ⟨sdiff_subset,by rw [hh];exact disjoint_left.mpr fun x hx => mem_compl.mp hx,?_,?_⟩
  · refine disjoint_union_left.mpr ⟨?_,sdiff_disjoint⟩
    exact disjoint_left.mpr fun x hx hx' => mem_compl.mp (hF hx') (mem_sdiff.mp hx).1
  · rw [union_assoc,hh]
    ext x
    simp only [mem_sdiff,mem_univ,mem_union,mem_compl,true_and]
    have h : x ∈ H → x ∈ I := fun hx => hH hx
    tauto

end Window.Pairs
