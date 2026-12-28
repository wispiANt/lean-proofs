module

public import Joined.Tree.CompletedRankMarginal
public import Joined.Tree.EmbeddedBadPool
public import Joined.Tree.GreedyDisjointCorrelation
public import Joined.Tree.PrivateMergerOverlap

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

noncomputable def CompletedOrderData.cappedJoint (A : CompletedOrderData m N n) (a b : ℕ)
    (cap₁ cap₂ : AdjacentRankCap) (t z w : ℤ) : ℝ :=
  let s := (((a*A.K : ℕ) : ℤ)+t).toNat
  let u := (((a*A.g : ℕ) : ℤ)-t).toNat
  ∑ p : GreedyOrderPair m N, if z ≤ A.cappedBlock a cap₁ p.1.1 p.2 0 0 ∧
    w ≤ A.cappedBlock b cap₂ p.1.2 p.2 s u then pairedCapWeight cap₁.weight cap₂.weight p else 0

/-- For the actual completed children, the disjoint joint survival is
bounded by the product of the marginals, and moving the start one rank
changes the joint survival by the three variance-weighted bounds. -/
theorem completed_actual_rank_bounds {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (cap₁ cap₂ : AdjacentRankCap) (z w : ℤ)
    (hz : z ∈ Ioc (A.lo a) (A.hi a)) (hw : w ∈ Ioc (A.lo b) (A.hi b)) :
    let p := A.cappedSurvival a cap₁ z
    let q := A.cappedSurvival b cap₂ w
    let V := p*(1-p)
    let W := q*(1-q)
    let D := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let J := A.cappedJoint a b cap₁ cap₂
    J z z w ≤ p*q ∧
    |J z z w-J (z-1) z w| ≤ D*V^(1/2 : ℝ)*W^(1/2 : ℝ) ∧
    |J z z w-J (z-1) z w| ≤ D*V^(129/256 : ℝ)*W^(127/256 : ℝ) ∧
    |J z z w-J (z-1) z w| ≤ D*V^(127/256 : ℝ)*W^(129/256 : ℝ) := by
  intro p q V W D J
  let x := (((a*A.K : ℕ) : ℤ)+z).toNat
  let y := (((b*A.K : ℕ) : ℤ)+w).toNat
  let u := (((a*A.g : ℕ) : ℤ)-z).toNat
  let v := (((b*A.g : ℕ) : ℤ)-w).toNat
  let P (c : Bool) (X : Row m) (Y : Row N) := A.cappedTest a cap₁ c z X Y
  let Q (c : Bool) (X : Row m) (Y : Row N) := A.cappedTest b cap₂ c w X Y
  let f (c : Bool) (X : Row m) (Y : Row N) := if P c X Y then (1 : ℝ) else 0
  let g (c : Bool) (X : Row m) (Y : Row N) := if Q c X Y then (1 : ℝ) else 0
  let H j := ∑ c₁, ∑ c₂, capCoinWeight cap₁.weight c₁*capCoinWeight cap₂.weight c₂*
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f c₁ (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding u) *
      g c₂ (orderInterval π.toEmbedding (x-j) y) (orderInterval τ.toEmbedding (u+j) v))
  have hJ₀ : J z z w = H 0 := by
    have he := completed_rank_joint_law A hd hsep hD hrows hLM hMK hMg hI hO cap₁ cap₂ z w hz hw 0 (by decide)
    change J (z-(0 : ℤ)) z w = H 0 at he
    rwa [sub_zero] at he
  have hJ₁ : J (z-1) z w = H 1 := by
    exact completed_rank_joint_law A hd hsep hD hrows hLM hMK hMg hI hO cap₁ cap₂ z w hz hw 1 (by decide)
  obtain ⟨fit₁,fit₂,_⟩ := completed_capped_room A hrows hLM hMK hMg hI hO
  have hp : p = ∑ c, capCoinWeight cap₁.weight c*(𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, f c X Y) :=
    completed_rank_marginal A a cap₁ z hz hd hsep hD (by simpa only [Nat.cast_zero] using fit₁)
  have hq : q = ∑ c, capCoinWeight cap₂.weight c*(𝔼 X ∈ slice m y, 𝔼 Y ∈ slice N v, g c X Y) :=
    completed_rank_marginal A b cap₂ w hw hd hsep hD (by simpa only [Nat.cast_zero] using fit₂)
  have hf (c) : PartIncreasing x u (fun XY => f c XY.1 XY.2) := by
    convert completed_passing_part_increasing A.inside A.outside A.family hD hd hσ hτ
      (k := x) (l := u) (b := a) (d := A.K+A.g) (upper := A.K+A.L) (budget := A.J*a/A.q)
      (z ≤ A.lo a+cap₁.cutoff+(if c then 1 else 0)) using 1
    ext XY
    by_cases ht : A.cappedTest a cap₁ c z XY.1 XY.2
    · have he : _ := ht
      simp only [CompletedOrderData.cappedTest,CompletedOrderData.test] at he
      simp [f,P,ht,he]
    · have he : _ := ht
      simp only [CompletedOrderData.cappedTest,CompletedOrderData.test] at he
      simp [f,P,ht,he]
  have hg (c) : PartIncreasing y v (fun XY => g c XY.1 XY.2) := by
    convert completed_passing_part_increasing A.inside A.outside A.family hD hd hσ hτ
      (k := y) (l := v) (b := b) (d := A.K+A.g) (upper := A.K+A.L) (budget := A.J*b/A.q)
      (w ≤ A.lo b+cap₂.cutoff+(if c then 1 else 0)) using 1
    ext XY
    by_cases ht : A.cappedTest b cap₂ c w XY.1 XY.2
    · have he : _ := ht
      simp only [CompletedOrderData.cappedTest,CompletedOrderData.test] at he
      simp [g,Q,ht,he]
    · have he : _ := ht
      simp only [CompletedOrderData.cappedTest,CompletedOrderData.test] at he
      simp [g,Q,ht,he]
  have hw' : w ∈ Icc (A.lo b) (A.hi b) := mem_Icc.mpr ⟨(mem_Ioc.mp hw).1.le,(mem_Ioc.mp hw).2⟩
  obtain ⟨_,_,harea,_,_,_,hOut⟩ :=
    merger_rank_room r a b A.K A.g A.L A.M m N ha hb hK hab hba hrows hLM hMK hMg hI hO z w hz hw'
  have hi : x+y ≤ m := by change 5*(x+y) ≤ 4*m at harea; omega
  have ho : u+v ≤ N := by change u+1+v ≤ N at hOut; omega
  have hneg := greedy_disjoint_private_correlation hi ho cap₁.weight cap₂.weight
    cap₁.normalized cap₂.normalized (fun c XY => f c XY.1 XY.2) (fun c XY => g c XY.1 XY.2) hf hg
  simp only [productSlice,expect_product] at hneg
  have hneg' : H 0 ≤ p*q := by
    rw [hp,hq]
    simpa only [H,Nat.sub_zero,Nat.add_zero] using hneg
  have hover := merger_private_overlap_at_rank r a b A.K A.g A.L A.M m N
    ha hb hK hab hba hrows hLM hMK hMg hI hO hlarge z w hz hw'
    cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized P Q
  refine ⟨hJ₀.le.trans hneg',?_⟩
  rw [hJ₀,hJ₁]
  dsimp only [V,W]
  have hpf : p = (1-cap₁.weight)*(𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, f false X Y) +
      cap₁.weight*(𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, f true X Y) := by
    rw [hp]
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    exact add_comm _ _
  have hqf : q = (1-cap₂.weight)*(𝔼 X ∈ slice m y, 𝔼 Y ∈ slice N v, g false X Y) +
      cap₂.weight*(𝔼 X ∈ slice m y, 𝔼 Y ∈ slice N v, g true X Y) := by
    rw [hq]
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    exact add_comm _ _
  rw [hpf,hqf]
  exact hover

end WindowTree
