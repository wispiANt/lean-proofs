module

public import Joined.NodeOuterDrift

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_tail {m N k l b : ℕ} (X : RowPair m N)
    (c : Fin m → ℝ) (d : Fin N → ℝ) (C P U i s : ℝ)
    (hb : 20 ≤ b) (hk : k < m) (hl : l < N) (hm : b*k ≤ m) (hn : b*l ≤ N)
    (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (hC : ∀ x, |c x| ≤ C) (hD : ∀ x, |d x| ≤ C)
    (hs : |s*i| * (2*C) ≤ 1) (hs' : 0 ≤ s) (hP : 0 ≤ P) (hi : P ≤ |i|)
    (hX : X ∈ productSlice m N k l)
    (hw : |∑ x ∈ X.2, d x| ≤ U)
    (hx : |(∑ x ∈ X.1, c x)+(∑ x ∈ X.2, d x)-i| ≤ 5*P)
    (E : Finset (RowPair m N))
    (he : ∀ Y ∈ E, |(∑ x ∈ Y.1, c x)+(∑ x ∈ Y.2, d x)-b*i| ≤ b*P/8) :
    let a := ((b*k-k:ℕ):ℝ)/(m-(k:ℝ))
    let f := ((b*l-l:ℕ):ℝ)/(N-(l:ℝ))
    let S := (univ \ X.1).powersetCard (b*k-k) ×ˢ (univ \ X.2).powersetCard (b*l-l)
    |f-a| * U ≤ P →
    density S (fun Y => (X.1 ∪ Y.1,X.2 ∪ Y.2) ∈ E) ≤
      Real.exp ((s*i)^2*(a*(∑ x, c x^2) + f*(∑ x, d x^2)) - s*(b*i^2/2)) := by
  intro a f S hf
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hX
  have x₁ := (mem_powersetCard.mp hx₁).2
  have x₂ := (mem_powersetCard.mp hx₂).2
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hk.le))
  have ha' : a ≤ 1 := by
    unfold a
    rw [div_le_one (sub_pos.mpr (by exact_mod_cast hk)),← Nat.cast_sub hk.le]
    exact_mod_cast Nat.sub_le_sub_right hm k
  have h := node_remainder_tail (k := b*k-k) (l := b*l-l) X c d C (s*i) (s*(b*i^2/2))
    (by omega) (by omega) (by omega) (by omega) hc hd hC hD hs E
  rw [x₁,x₂] at h
  apply h
  intro Y hy hY
  apply node_outer_drift _ _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast hb) hi hP ha ha' hf hw hx _ hs'
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have h₁ : Disjoint X.1 Y.1 := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp ((mem_powersetCard.mp hy₁).1 hy)).2 hx
  have h₂ : Disjoint X.2 Y.2 := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp ((mem_powersetCard.mp hy₂).1 hy)).2 hx
  simpa only [sum_union h₁,sum_union h₂] using he _ hY

end Window.Pairs
