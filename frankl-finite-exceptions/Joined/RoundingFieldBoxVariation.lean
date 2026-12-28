module

public import Joined.FieldRectangleSummation
public import Joined.HiddenFieldVariationEnvelope
public import Joined.RoundingFieldBoxGeometry
public import Joined.RoundingPartGeometry

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 780000 in
/-- The actual summed field changes by a small L² amount between
any two selected observations in the short box, with costs
charged against the corrected K and g margins. -/
theorem rounding_field_box_variation {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a)
    (W : ℕ) (R c : ℝ) (hc : 0 < c) (hR : (W : ℝ) ≤ R)
    (hK : 0 < b.K) (hg : 0 < b.g) (hW : W ≤ b.K ∧ W ≤ b.g)
    (hI : 2*(b.K+W) ≤ b.m) (hO : 2*(b.g+W) ≤ b.N)
    (hMargin : 2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*(b.g : ℝ))
    (hF : ∀ j X, |(F j).test X| ≤ 1)
    (hField : ∀ j (X : Row a.n),
      |(prefixCount b.m X : ℝ)-b.K| ≤ R →
      |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R →
      ((F j).conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ ((F j).insideSize : ℝ)-prefixCount b.m X ∧
          c*(b.g : ℝ) ≤ ((F j).outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
        (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-(F j).insideSize ∧
          c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-(F j).outsideSize) (F j).mode)
    (u v : ChainOrders b → ℕ × ℕ)
    (hu : ∀ o, b.K-W ≤ (u o).1 ∧ (u o).1 ≤ b.K+W ∧ b.g-W ≤ (u o).2 ∧ (u o).2 ≤ b.g+W)
    (hv : ∀ o, b.K-W ≤ (v o).1 ∧ (v o).1 ≤ b.K+W ∧ b.g-W ≤ (v o).2 ∧ (v o).2 ≤ b.g+W) :
    let value (o : ChainOrders b) (s : ℕ × ℕ) :=
      ∑ j, (F j).value b (rankPairRow b hm (orderedPrefix o.1 s.1,orderedPrefix o.2 s.2))
    Real.sqrt (𝔼 o : ChainOrders b, (value o (u o)-value o (v o))^2) ≤
      8*Real.sqrt (2*((2*(W : ℝ))/(c*(b.K : ℝ))+(2*(W : ℝ))/(c*(b.g : ℝ))))*
        (∑ j, (F j).deviation b) := by
  classical
  intro value
  let n := b.m
  let m := b.N
  let k := b.K-W
  let l := b.g-W
  let N := 2*W
  let δ := c*(b.K : ℝ)
  let ε := c*(b.g : ℝ)
  have hδ : 0 < δ := by
    have H : (0 : ℝ) < b.K := by exact_mod_cast hK
    exact mul_pos hc H
  have hε : 0 < ε := by
    have H : (0 : ℝ) < b.g := by exact_mod_cast hg
    exact mul_pos hc H
  have hEndI : k+N = b.K+W := by dsimp [k,N]; omega
  have hEndO : l+N = b.g+W := by dsimp [l,N]; omega
  have hn : k+N ≤ b.m := by rw [hEndI]; omega
  have hm' : l+N ≤ b.N := by rw [hEndO]; omega
  have hBox (j : J) :=
    rounding_field_box_geometry b hm (F j) W R c hR hW
      (by omega) (by omega) (hField j)
  have hTerminal (j : J) := (hBox j).2 (k+N) (l+N) (by omega) (by rw [hEndI])
    (by omega) (by rw [hEndO])
  have hPartI (j : J) :
      HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ ((F j).insideSize : ℝ)-(b.K+W : ℕ))
        (c*(b.K : ℝ) ≤ (n : ℝ)-(b.K+W : ℕ)-(F j).insideSize) (F j).mode := by
    have H := (hTerminal j).2
    rw [hEndI,hEndO] at H
    generalize (F j).mode = mode at H ⊢
    cases mode <;> exact H.1
  have hPartO (j : J) :
      HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.g : ℝ) ≤ ((F j).outsideSize : ℝ)-(b.g+W : ℕ))
        (c*(b.g : ℝ) ≤ (m : ℝ)-(b.g+W : ℕ)-(F j).outsideSize) (F j).mode := by
    have H := (hTerminal j).2
    rw [hEndI,hEndO] at H
    generalize (F j).mode = mode at H ⊢
    cases mode <;> exact H.2
  have hGeomI (j : J) :=
    rounding_part_terminal_geometry n b.K W (F j).insideSize c hc hK hW.1 hI
      (hBox j).1.1 hMargin.1 (F j).mode (hPartI j)
  have hGeomO (j : J) :=
    rounding_part_terminal_geometry m b.g W (F j).outsideSize c hc hg hW.2 hO
      (hBox j).1.2 hMargin.2 (F j).mode (hPartO j)
  let edge (j : J) (o : ChainOrders b) (s : ℕ × ℕ) :=
    (F j).value b (rankPairRow b hm (orderedPrefix o.1 s.1,orderedPrefix o.2 s.2))
  let A (j : J) (o : ChainOrders b) :=
    (range (N+1)).sup' nonempty_range_add_one fun i =>
      (range (N+1)).sup' nonempty_range_add_one fun t => |edge j o (k+i,l+t)-edge j o (k,l)|
  let C := 4*Real.sqrt (2*((N : ℝ)/δ+(N : ℝ)/ε))
  have hA (j : J) : Real.sqrt (𝔼 o : ChainOrders b, (A j o)^2) ≤ C*(F j).deviation b := by
    rw [← univ_product_univ,expect_product]
    have H := hidden_field_variation_envelope b hm (F j) k l N N (hBox j).1.1 (hBox j).1.2
      hn hm' δ ε hδ hε
      (by
        rw [hEndI]
        have H := (hGeomI j).2.1
        generalize (F j).mode = mode at H ⊢
        cases mode <;> exact H.1)
      (by
        rw [hEndO]
        have H := (hGeomO j).2.1
        generalize (F j).mode = mode at H ⊢
        cases mode <;> exact H.1)
      (fun i hi => (hGeomI j).2.2 (k+i) (by rw [← hEndI]; omega))
      (fun i hi => (hGeomO j).2.2 (l+i) (by rw [← hEndO]; omega))
      (hF j) (fun p q => ⟨
        (hTerminal j).1 (orderedPrefix p (k+N))
          (mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card p hn⟩)
          (orderedPrefix q (l+N))
          (mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card q hm'⟩),
        ((hBox j).2 k l (by omega) (by omega) (by omega) (by omega)).1 (orderedPrefix p k)
          (mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card p (by omega)⟩)
          (orderedPrefix q l) (mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card q (by omega)⟩)⟩)
    simpa only [A,edge,C,Nat.add_zero,Prod.fst,Prod.snd] using H
  have hDom (j : J) (o : ChainOrders b) (s : ℕ × ℕ)
      (hs : k ≤ s.1 ∧ s.1 ≤ k+N ∧ l ≤ s.2 ∧ s.2 ≤ l+N) :
      |edge j o s-edge j o (k,l)| ≤ A j o := by
    let i := s.1-k
    let t := s.2-l
    have hi : i ∈ range (N+1) := mem_range.mpr (by dsimp [i]; omega)
    have ht : t ∈ range (N+1) := mem_range.mpr (by dsimp [t]; omega)
    have he : s = (k+i,l+t) := by
      apply Prod.ext <;> dsimp [i,t] <;> omega
    rw [he]
    unfold A
    exact (le_sup' (fun t => |edge j o (k+i,l+t)-edge j o (k,l)|) ht).trans
      (le_sup' (fun i => (range (N+1)).sup' nonempty_range_add_one fun t =>
        |edge j o (k+i,l+t)-edge j o (k,l)|) hi)
  have hC : 0 ≤ C := by unfold C; positivity
  have H := finite_field_rectangle_selection edge (fun _ => (k,l)) u v C hC
    (fun j => (F j).deviation b) A
    (fun j o => hDom j o (u o) (by rw [hEndI,hEndO]; exact hu o))
    (fun j o => hDom j o (v o) (by rw [hEndI,hEndO]; exact hv o)) hA
  exact H.trans_eq (by unfold C N δ ε; push_cast; ring)

end WindowRanks
