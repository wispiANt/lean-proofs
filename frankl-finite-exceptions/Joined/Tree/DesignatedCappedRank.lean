module

public import Joined.Tree.CompletedRankBounds
public import Joined.Tree.DesignatedCappedBlock
public import Joined.Tree.DesignatedPartIncreasing
public import Joined.Tree.DesignatedPrivateOverlap

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000 in
/-- At fixed ranks the two capped designated pools have the disjoint
comparison and both directed one-overlap bounds on the free orders.
The norms are conditional on the prescribed recipient sets. -/
theorem designated_capped_rank_bounds {m N n r a b : ℕ} (A : CompletedOrderData m N n) (hF : Shifted A.family)
    (hdis : Disjoint (univ.map A.inside) (univ.map A.outside)) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (R S : Row n) (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hfa : 4*R.card ≤ a*A.g) (hfb : 4*S.card ≤ b*A.g) (hlarge : 8000 ≤ (a+b)*A.K)
    (cap₁ cap₂ : AdjacentRankCap) (z w : ℤ)
    (hz : z ∈ Icc (-(a : ℤ)*A.M) ((a : ℤ)*A.L)) (hw : w ∈ Icc (-(b : ℤ)*A.M) ((b : ℤ)*A.L)) :
    let x := (((a*A.K : ℕ) : ℤ)+z).toNat
    let y := (((b*A.K : ℕ) : ℤ)+w).toNat
    let u := (((a*A.g-R.card : ℕ) : ℤ)-z).toNat
    let v := (((b*A.g-S.card : ℕ) : ℤ)-w).toNat
    let pass₁ (c : Bool) := designatedCappedTest A R a cap₁ c z
    let pass₂ (c : Bool) := designatedCappedTest A S b cap₂ c w
    let f (c : Bool) (X : Row m) (Y : Row N) := if pass₁ c X Y then (1 : ℝ) else 0
    let h (c : Bool) (X : Row m) (Y : Row N) := if pass₂ c X Y then (1 : ℝ) else 0
    let p := ∑ c, capCoinWeight cap₁.weight c*(𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, f c X Y)
    let q' := ∑ c, capCoinWeight cap₂.weight c*(𝔼 X ∈ slice m y, 𝔼 Y ∈ slice N v, h c X Y)
    let H (j : ℕ) := ∑ c₁, ∑ c₂, capCoinWeight cap₁.weight c₁*capCoinWeight cap₂.weight c₂*
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ' : Equiv.Perm (Fin N),
        f c₁ (orderPrefix π.toEmbedding x) (orderPrefix τ'.toEmbedding u) *
          h c₂ (orderInterval π.toEmbedding (x-j) y) (orderInterval τ'.toEmbedding (u+j) v))
    let D := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let V := p*(1-p)
    let W := q'*(1-q')
    H 0 ≤ p*q' ∧
    |H 0-H 1| ≤ D*V^(1/2 : ℝ)*W^(1/2 : ℝ) ∧
    |H 0-H 1| ≤ D*V^(129/256 : ℝ)*W^(127/256 : ℝ) ∧
    |H 0-H 1| ≤ D*V^(127/256 : ℝ)*W^(129/256 : ℝ) := by
  intro x y u v pass₁ pass₂ f h p q' H D V W
  obtain ⟨_,_,harea,_,_,_⟩ := merger_inside_rank_sizes r a b A.K A.L A.M m ha hb hK hab hba hrows hLM hMK hI z w hz hw
  have hi : x+y ≤ m := by change 5*(x+y) ≤ 4*m at harea; omega
  have ho : u+v ≤ N := by
    have hOut : u+1+v ≤ N := (designated_merger_outside_room r a b A.g A.L A.M N R.card S.card
      hrows hLM hMg hO hrg hfa hfb z w hz hw).2.2
    omega
  have hmono (t : ℕ) (T : Row n) (hT : Disjoint (univ.map A.inside ∪ univ.map A.outside) T)
      (cap : AdjacentRankCap) (z : ℤ) (c : Bool) (d₁ d₂ : ℕ) :
      PartIncreasing d₁ d₂ (fun XY => if designatedCappedTest A T t cap c z XY.1 XY.2 then (1 : ℝ) else 0) := by
    let G : Prop := z ≤ A.lo t+cap.cutoff+(if c then 1 else 0)
    let P (XY : RowPair m N) : Prop := G ∧ A.test t (embedParts A.inside A.outside XY ∪ T)
    let Q (XY : RowPair m N) := if G ∧ A.test t (embedParts A.inside A.outside XY ∪ T) then (1 : ℝ) else 0
    have he : (fun XY : RowPair m N => if designatedCappedTest A T t cap c z XY.1 XY.2 then (1 : ℝ) else 0) = Q := by
      funext XY
      cases XY
      rename_i X Y
      by_cases hp : P (X,Y)
      · have ht : designatedCappedTest A T t cap c z X Y := hp
        simp only [ht,true_and,ite_true,Q,show G ∧ A.test t (embedParts A.inside A.outside (X,Y) ∪ T) from hp]
      · have ht : ¬designatedCappedTest A T t cap c z X Y := hp
        simp only [ht,ite_false,Q,show ¬(G ∧ A.test t (embedParts A.inside A.outside (X,Y) ∪ T)) from hp]
    rw [he]
    exact designated_part_increasing (k := d₁) (l := d₂) (b := t) (d := A.K+A.g) (upper := A.K+A.L)
      (budget := A.J*t/A.q) A.inside A.outside A.family hF hdis hσ hτ T hT G
  have hf (c : Bool) : PartIncreasing x u (fun XY => f c XY.1 XY.2) :=
    hmono a R (hfree.mono_right subset_union_left) cap₁ z c x u
  have hh (c : Bool) : PartIncreasing y v (fun XY => h c XY.1 XY.2) :=
    hmono b S (hfree.mono_right subset_union_right) cap₂ w c y v
  have hneg := greedy_disjoint_private_correlation hi ho cap₁.weight cap₂.weight
    cap₁.normalized cap₂.normalized (fun c XY => f c XY.1 XY.2) (fun c XY => h c XY.1 XY.2) hf hh
  simp only [productSlice,expect_product] at hneg
  refine ⟨by simpa only [H,Nat.sub_zero,Nat.add_zero] using hneg,?_⟩
  have hover := designated_private_overlap_at_rank r a b A.K A.g A.L A.M m N R.card S.card
    ha hb hK hab hba hrows hLM hMK hMg hI hO hrg hfa hfb hlarge z w hz hw
    cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized pass₁ pass₂
  let p₀ (c : Bool) := 𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, f c X Y
  let q₀ (c : Bool) := 𝔼 X ∈ slice m y, 𝔼 Y ∈ slice N v, h c X Y
  have hp : (1-cap₁.weight)*p₀ false+cap₁.weight*p₀ true = p := by
    change _ = ∑ c, capCoinWeight cap₁.weight c*p₀ c
    rw [Fintype.sum_bool]
    simp only [capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    exact add_comm _ _
  have hq : (1-cap₂.weight)*q₀ false+cap₂.weight*q₀ true = q' := by
    change _ = ∑ c, capCoinWeight cap₂.weight c*q₀ c
    rw [Fintype.sum_bool]
    simp only [capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    exact add_comm _ _
  let p' := (1-cap₁.weight)*p₀ false+cap₁.weight*p₀ true
  let q'' := (1-cap₂.weight)*q₀ false+cap₂.weight*q₀ true
  change |H 0-H 1| ≤ D*(p'*(1-p'))^(1/2 : ℝ)*(q''*(1-q''))^(1/2 : ℝ) ∧
    |H 0-H 1| ≤ D*(p'*(1-p'))^(129/256 : ℝ)*(q''*(1-q''))^(127/256 : ℝ) ∧
    |H 0-H 1| ≤ D*(p'*(1-p'))^(127/256 : ℝ)*(q''*(1-q''))^(129/256 : ℝ) at hover
  rw [show p' = p from hp,show q'' = q' from hq] at hover
  exact hover

end WindowTree
