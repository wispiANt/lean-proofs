module

public import Joined.DisjointRankMean
public import Joined.Tree.CurvatureAmbientTrialGeometry
public import Joined.Tree.CurvatureGapLaw
public import Joined.Tree.CurvatureSharedPositionLaw

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- Two disjoint positional rows have the sequential disjoint
slice law after a common uniform relabelling. -/
theorem curvature_disjoint_positions_law {n k l : ℕ} {A B : Row n}
    (hA : A ∈ slice n k) (hB : B ∈ slice n l) (hD : Disjoint A B)
    (F : Row n → Row n → ℝ) :
    (𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B)) =
      𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, F X Y := by
  have hkn : k ≤ n := by simpa only [(mem_powersetCard.mp hA).2,Fintype.card_fin] using card_le_univ A
  have h₀ : (A ∩ B).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hD,card_empty]
  rw [uniform_permuted_occupancy_pair hA hB h₀ (fun p => F p.1 p.2),merger_overlap_pair_expectation hkn]
  refine expect_congr rfl fun X _ => expect_congr ?_ (fun _ _ => rfl)
  ext Y
  simp only [overlapSlice,Window.slice,mem_filter,mem_powersetCard,subset_univ,true_and,card_eq_zero]
  rw [and_comm,← disjoint_iff_inter_eq_empty,disjoint_comm,← subset_compl_iff_disjoint_right]

/-- Read the ordinary two-part split under its exact disjoint law
while retaining an arbitrary function of the two full rows. -/
theorem curvature_actual_disjoint_split_law {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    {k l u v : ℕ} (hI : k+u ≤ b.m) (hO : l+v ≤ b.N)
    (F : Row a.n → Row a.n → ℝ) :
    let P := curvatureAmbientInterval b.m 0 k
    let Q := curvatureAmbientInterval b.N 0 l
    let X := curvatureAmbientInterval b.m k u
    let Y := curvatureAmbientInterval b.N l v
    (𝔼 o : ChainOrders b, F (rankPairRow b hm (o.1 • P,o.2 • Q))
      (rankPairRow b hm (o.1 • X,o.2 • Y))) =
      disjointRankMean k l u v (fun A B C D => F (rankPairRow b hm (A,B)) (rankPairRow b hm (C,D))) := by
  intro P Q X Y
  obtain ⟨hP,hX,hDX,_⟩ := curvature_ambient_disjoint_split hI
  obtain ⟨hQ,hY,hDY,_⟩ := curvature_ambient_disjoint_split hO
  let G (A C : Row b.m) (B D : Row b.N) := F (rankPairRow b hm (A,B)) (rankPairRow b hm (C,D))
  change (𝔼 o : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N),
    G (o.1 • P) (o.1 • X) (o.2 • Q) (o.2 • Y)) = _
  rw [← univ_product_univ,expect_product]
  have h (p : Equiv.Perm (Fin b.m)) :
      (𝔼 q : Equiv.Perm (Fin b.N), G (p • P) (p • X) (q • Q) (q • Y)) =
        𝔼 B ∈ slice b.N l, 𝔼 D ∈ Bᶜ.powersetCard v, G (p • P) (p • X) B D :=
    curvature_disjoint_positions_law hQ hY hDY (G (p • P) (p • X))
  rw [expect_congr rfl (fun p _ => h p),
    curvature_disjoint_positions_law hP hX hDX
      (fun A C => 𝔼 B ∈ slice b.N l, 𝔼 D ∈ Bᶜ.powersetCard v, G A C B D)]
  exact expect_congr rfl (fun A _ => expect_comm _ _ _)

/-- Simultaneous one-overlap and missing-label law for the two
parts of the adjacent split. Both distinguished labels remain
available to the joint test. -/
theorem curvature_actual_adjacent_split_law {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    {k l u v : ℕ} (hk : 0 < k) (hu : 0 < u) (hI : k-1+u ≤ b.m) (hO : l+1+v ≤ b.N)
    (F : Row a.n → Row a.n → Fin a.n → Fin a.n → ℝ) :
    let P := curvatureAmbientInterval b.m 0 k
    let Q := curvatureAmbientInterval b.N 0 l
    let X := curvatureAmbientInterval b.m (k-1) u
    let Y := curvatureAmbientInterval b.N (l+1) v
    let x : Fin b.m := ⟨k-1,by omega⟩
    let y : Fin b.N := ⟨l,by omega⟩
    let G (A C : Row b.m) (B D : Row b.N) (s : Fin b.m) (t : Fin b.N) :=
      F (rankPairRow b hm (A,B)) (rankPairRow b hm (C,D)) (rankPairInside b hm s) (rankPairOutside b hm t)
    (𝔼 o : ChainOrders b, G (o.1 • P) (o.1 • X) (o.2 • Q) (o.2 • Y) (o.1 x) (o.2 y)) =
      𝔼 A ∈ slice b.m k, 𝔼 s ∈ A, 𝔼 C ∈ Aᶜ.powersetCard (u-1),
        𝔼 B ∈ slice b.N l, 𝔼 D ∈ Bᶜ.powersetCard v, 𝔼 t ∈ (B∪D)ᶜ, G A (insert s C) B D s t := by
  intro P Q X Y x y G
  obtain ⟨hP,hX,hPX,_⟩ := curvature_ambient_inside_overlap hk hu hI
  obtain ⟨hQ,hY,hQY,hy,_⟩ := curvature_ambient_outside_gap hO
  change (𝔼 o : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N),
    G (o.1 • P) (o.1 • X) (o.2 • Q) (o.2 • Y) (o.1 x) (o.2 y)) = _
  rw [← univ_product_univ,expect_product]
  have h (p : Equiv.Perm (Fin b.m)) :
      (𝔼 q : Equiv.Perm (Fin b.N), G (p • P) (p • X) (q • Q) (q • Y) (p x) (q y)) =
        𝔼 B ∈ slice b.N l, 𝔼 D ∈ Bᶜ.powersetCard v, 𝔼 t ∈ (B∪D)ᶜ, G (p • P) (p • X) B D (p x) t :=
    curvature_gapped_disjoint_positions_law hQ hY hQY hy (fun B D t => G (p • P) (p • X) B D (p x) t)
  rw [expect_congr rfl (fun p _ => h p),
    curvature_overlapping_positions_law hP hX hu hPX
      (fun A C s => 𝔼 B ∈ slice b.N l, 𝔼 D ∈ Bᶜ.powersetCard v, 𝔼 t ∈ (B∪D)ᶜ, G A C B D s t)]

/-- In the adjacent split the shared label is counted twice and
the missing label is skipped. This is the corresponding exact
score identity. -/
theorem curvature_adjacent_aggregate_score {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (c : Fin a.n → ℝ) {A C : Row b.m} {B D : Row b.N} {s : Fin b.m} {t : Fin b.N}
    (hAC : A ∩ C = {s}) (hBD : Disjoint B D) (ht : t ∉ B∪D) :
    score c (rankPairRow b hm (A∪C,insert t (B∪D))) =
      score c (rankPairRow b hm (A,B))+score c (rankPairRow b hm (C,D))+
        (c (rankPairOutside b hm t)-c (rankPairInside b hm s)) := by
  simp only [curvature_score_rank_pair,sum_insert ht,sum_union hBD]
  have he := sum_union_inter (s₁ := A) (s₂ := C) (f := fun x => c (rankPairInside b hm x))
  rw [hAC,sum_singleton] at he
  linarith only [he]

end WindowTree
