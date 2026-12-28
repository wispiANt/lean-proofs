module

public import Joined.NodeBlockCounts

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_rank_continuity {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hfree : Disjoint (univ.map τ) F) (b K g : ℕ) (h₀ C : ℝ)
    (c : Fin n → ℝ) (hc : ∀ x, |c x| ≤ C) (hf : F.card ≤ b*g) (z w : ℤ) (hzw : z ≤ w)
    (hfit : ∀ i ∈ Icc z w, 0 ≤ ((b*K:ℕ):ℤ)+i ∧ (0:ℤ)+((b*K:ℕ):ℤ)+i ≤ m ∧
      0 ≤ ((b*g-F.card:ℕ):ℤ)-i ∧ (0:ℤ)+((b*g-F.card:ℕ):ℤ)-i ≤ N) :
    let U (i : ℤ) := chainBlock σ τ 0 0 (b*K) (b*g-F.card) i ∪ F
    |nodeResidual I c K b h₀ (U w) - nodeResidual I c K b h₀ (U z)| ≤
      (2*C+1)*((w:ℝ)-z) := by
  intro U
  let R (i : ℤ) := nodeResidual I c K b h₀ (U i)
  have hd : Disjoint (univ.map σ) (univ.map τ) := (disjoint_union_left.mp hout).1.symm.mono_left hin
  have hcard (i : ℤ) (hi : i ∈ Icc z w) : ((U i ∩ I).card:ℝ) = ((b*K:ℕ):ℝ)+i := by
    exact_mod_cast (node_block_counts σ τ I F hin hout hfree b K g 0 0 i hf (hfit i hi)).2
  let B (i : ℤ) := |R w-R i| ≤ (2*C+1)*((w:ℝ)-i)
  have step (i : ℤ) (hi : z < i) (hw : i ≤ w) (h : B i) : B (i-1) := by
    have h₁ := mem_Icc.mpr (show z ≤ i-1 ∧ i-1 ≤ w by omega)
    have h₂ := mem_Icc.mpr ⟨hi.le,hw⟩
    have ha := hfit (i-1) h₁
    have hb := hfit i h₂
    obtain ⟨x,hx,y,hy,hx',hy',he⟩ := chainBlock_adjacent_exchange σ τ hd 0 0 (b*K)
      (b*g-F.card) i ha.1 hb.2.1 hb.2.2.1 ha.2.2.2
    have hxF : x ∉ F := disjoint_left.mp (disjoint_union_left.mp hout).2.symm (hin hx)
    have hyF : y ∉ F := disjoint_left.mp hfree hy
    have hxU : x ∈ U i := mem_union_left _ hx'
    have hyU : y ∉ U i := by simp [U,hy',hyF]
    have hs : ∑ t ∈ U (i-1), c t = c y + (∑ t ∈ U i, c t) - c x := by
      rw [show U (i-1) = insert y ((U i).erase x) by
        simp only [U,he,rightShift,erase_union_distrib,erase_eq_of_notMem hxF,insert_union],
        sum_insert (fun h => hyU (mem_of_mem_erase h)),sum_erase_eq_sub hxU]
      ring
    have hdif : |R i-R (i-1)| ≤ 2*C+1 := by
      unfold R nodeResidual
      rw [hs,hcard _ h₁,hcard _ h₂,Int.cast_sub,Int.cast_one]
      exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hc x)).1,(abs_le.mp (hc x)).2,
        (abs_le.mp (hc y)).1,(abs_le.mp (hc y)).2])
    unfold B at *
    rw [Int.cast_sub,Int.cast_one]
    linarith only [h,hdif,abs_sub_le (R w) (R i) (R (i-1))]
  exact nested_from_steps z w B step z w le_rfl hzw le_rfl (by simp [B])

end Window.Pairs
