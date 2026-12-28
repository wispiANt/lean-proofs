module

public import Joined.BoundaryDensities
public import Joined.Tree.DeletedLeafRanks
public import Joined.Tree.DeletedLinearBudget

@[expose] public section

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowTree

/-- The product-slice rejection density is the expectation over the
embedded label sets. This identity also holds for empty slices. -/
theorem embedded_rejection_expectation {n m N k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Family n) :
    (𝔼 XY ∈ (univ.map σ).powersetCard k ×ˢ (univ.map τ).powersetCard l,
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) =
      density (productSlice m N k l) (· ∉ acceptedProductSlice σ τ F k l) := by
  classical
  unfold density
  let S := productSlice m N k l
  have hd : (𝔼 XY ∈ S, if XY ∉ acceptedProductSlice σ τ F k l then (1 : ℝ) else 0) =
      (((S.filter (· ∉ acceptedProductSlice σ τ F k l)).card : ℝ)/S.card) := expect_indicator_eq S _
  rw [← hd]
  let f (X : Row n) (Y : Row n) := if X∪Y ∉ F then (1 : ℝ) else 0
  have hrelabel {j k : ℕ} (e : Fin j ↪ Fin n) (u : Row n → ℝ) :
      (𝔼 X ∈ (univ.map e).powersetCard k, u X) = 𝔼 X ∈ slice j k, u (X.map e) := by
    rw [powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
    rfl
  change (𝔼 XY ∈ (univ.map σ).powersetCard k ×ˢ (univ.map τ).powersetCard l, f XY.1 XY.2) = _
  rw [expect_product,hrelabel σ]
  have he : (𝔼 X ∈ slice m k, 𝔼 Y ∈ (univ.map τ).powersetCard l, f (X.map σ) Y) =
      𝔼 X ∈ slice m k, 𝔼 Y ∈ slice N l, f (X.map σ) (Y.map τ) :=
    expect_congr rfl fun X _ => hrelabel τ (f (X.map σ))
  rw [he,← expect_product']
  exact expect_congr rfl fun XY hXY => by
    change XY ∈ productSlice m N k l at hXY
    have he : XY ∉ acceptedProductSlice σ τ F k l ↔ XY.1.map σ ∪ XY.2.map τ ∉ F := by
      unfold acceptedProductSlice
      exact ⟨fun h hF => h (mem_filter.mpr ⟨hXY,hF⟩), fun h hmem => h (mem_filter.mp hmem).2⟩
    simp only [f,he]

set_option maxHeartbeats 1300000 in
/-- At a negative rank after deleting the first floor(r/500) labels,
normalized linear scores pair with the rejection function at the
5/8 power of the original rank-one-closer rejection density. -/
theorem actual_deleted_rank_linear {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (F : Family a.n) (hF : Admissible a F) (hshift : Shifted F)
    (hK : v.K ≤ a.d) (hg : 0 < v.g) (hr : 1000 ≤ a.r)
    (hlo : a.r*v.K ≤ v.m) (hhi : v.m ≤ 2*a.r*v.K)
    (j : ℕ) (hj : 1 ≤ j) (hjK : 2*j ≤ v.K)
    (hroom : 2*(v.g+j) ≤ v.N) (hsmall : 8000*v.reject F (j-1) ≤ 1) :
    let D := initialSegment a.n (a.r/500)
    let A := initialSegment a.n v.m \ D
    let B := (initialSegment a.n v.m)ᶜ
    ∀ (x y : Fin a.n → ℝ), (∑ u ∈ A, x u) = 0 → (∑ w ∈ B, y w) = 0 →
      ((v.K-j : ℕ) : ℝ)/A.card*(∑ u ∈ A, (x u)^2) ≤ 1 →
      ((v.g+j : ℕ) : ℝ)/B.card*(∑ w ∈ B, (y w)^2) ≤ 1 →
    |𝔼 XY ∈ A.powersetCard (v.K-j) ×ˢ B.powersetCard (v.g+j),
      if XY.1∪XY.2 ∉ F then (∑ u ∈ XY.1, x u)+(∑ w ∈ XY.2, y w) else 0| ≤
      2*Real.sqrt 20*(8000*v.reject F (j-1))^(5/8 : ℝ) := by
  classical
  intro D A B x y hx hy hxV hyV
  let I := initialSegment a.n v.m
  let d := a.r/500
  have hd : d ≤ v.m := by
    have h := Nat.le_mul_of_pos_right a.r (show 0 < v.K by omega)
    exact (Nat.div_le_self ..).trans (h.trans hlo)
  have hDI : D ⊆ I := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,hh.trans_le hd⟩
  have hdCard : D.card = d := card_initialSegment (hd.trans hm)
  have hI : I.card = v.m := card_initialSegment hm
  have hA : A.card = v.m-d := by rw [show A = I \ D from rfl,card_sdiff_of_subset hDI,hI,hdCard]
  have hB : B.card = v.N := by simp only [B,I,card_compl,Fintype.card_fin,card_initialSegment hm,Split.N]
  have hKm : v.K ≤ v.m := (Nat.le_mul_of_pos_left _ (by omega : 0 < a.r)).trans hlo
  have hAD : A∪D = I := sdiff_union_of_subset hDI
  have hD : D.Nonempty := card_pos.mp (by rw [hdCard]; dsimp only [d]; omega)
  have hd' : a.r ≤ 1000*d := by dsimp only [d]; omega
  have hkA : v.K-j < A.card := by
    have hrK : 2*v.K ≤ a.r*v.K := Nat.mul_le_mul_right _ (by omega)
    have hdK : d+v.K ≤ a.r*v.K := by
      have hdiv : d ≤ a.r/2 := by dsimp only [d]; omega
      have hKr : a.r ≤ a.r*v.K := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hA]
    omega
  have hlB : v.g+j < B.card := by rw [hB]; omega
  have hsmall' : 2*(v.K-j)*D.card ≤ (A∪D).card := by
    rw [hdCard,hAD,hI]
    have h₁ : 2*d ≤ a.r := by dsimp only [d]; omega
    calc
      _ = (2*d)*(v.K-j) := by ring
      _ ≤ a.r*v.K := Nat.mul_le_mul h₁ (Nat.sub_le ..)
      _ ≤ _ := hlo
  have hsize : 2*(A.card : ℝ) ≤ 8000*D.card*(v.K-j : ℕ) := by
    have h₁ : 2*A.card ≤ 4*a.r*v.K := by
      calc
        _ ≤ 2*v.m := Nat.mul_le_mul_left _ (by rw [hA]; exact Nat.sub_le ..)
        _ ≤ 2*(2*a.r*v.K) := Nat.mul_le_mul_left _ hhi
        _ = _ := by ring
    have h₂ : 4*a.r*v.K ≤ 8000*d*(v.K-j) := by
      have h₃ := Nat.mul_le_mul hd' (show v.K ≤ 2*(v.K-j) by omega)
      calc
        _ = 4*(a.r*v.K) := by ring
        _ ≤ 4*((1000*d)*(2*(v.K-j))) := Nat.mul_le_mul_left _ h₃
        _ = _ := by ring
    rw [hdCard]
    exact_mod_cast h₁.trans h₂
  obtain ⟨O,hOF,hOK,hOg,hOL,hOM,hOJ,hOq,hσ,hτ,hdis,hsep,hcover,houtside,hsplit,hdd,hmin,hprob⟩ :=
    deleted_pure_order_geometry v hm F hF hshift d hd 0 0 0 0
  have hBmap : univ.map O.outside = B := by
    rw [houtside]; exact (pure_tree_label_parts v hm).2.1
  have hAmap : univ.map O.inside = A := by
    rw [← union_sdiff_cancel_right hdd.symm,← hsplit,(pure_tree_label_parts v hm).1]
  have hIMap : univ.map (rankPairInside v hm) = A∪D := by rw [hsplit,hAmap]
  have hDorig : (𝔼 XY ∈ (A∪D).powersetCard (v.K-j) ×ˢ B.powersetCard (v.g+j),
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) = v.reject F j := by
    rw [← hIMap,← hBmap,embedded_rejection_expectation,houtside,bad_pool_rank_rejection v hm hK F j (by omega)]
  have hReduced (l : ℕ) (hl : l ≤ v.K) (hi : v.K-l ≤ v.m-d) (ho : v.g+l ≤ v.N) :
      (𝔼 XY ∈ A.powersetCard (v.K-l) ×ˢ B.powersetCard (v.g+l),
        if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ v.reject F l := by
    rw [← hAmap,← hBmap,embedded_rejection_expectation]
    exact hprob l hl hK hi ho
  have hDeep : (v.rank (-(j : ℤ))).Nonempty := by
    apply rank_nonempty_of_bounds hm hK <;> push_cast <;> omega
  have hAnti := negative_rejection_antitone v F hshift hm hK hKm hg
    (Nat.sub_le j 1) hDeep
  have hi' : v.K-j ≤ v.m-d := by rw [← hA]; exact hkA.le
  have hi'' : v.K-(j-1) ≤ v.m-d := by rw [← hA]; omega
  have h₂ : (𝔼 XY ∈ A.powersetCard (v.K-j+1) ×ˢ B.powersetCard (v.g+j-1),
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ v.reject F (j-1) := by
    rw [show v.K-j+1 = v.K-(j-1) by omega,show v.g+j-1 = v.g+(j-1) by omega]
    exact hReduced (j-1) (by omega) hi'' (by omega)
  refine deleted_linear_density_budget A D B F hshift (hAmap ▸ hdd.symm) ?_ hD ?_ ?_ _ _ (by omega) (by omega)
    hkA hlB hsmall' (by rwa [hB]) 8000 (v.reject F (j-1)) (by norm_num)
    (by unfold Split.reject; positivity) hsmall hsize
    ((hReduced j (by omega) hi' (by omega)).trans hAnti) (hDorig.le.trans hAnti) h₂ x y hx hy hxV hyV
  · rw [hAD]; exact disjoint_compl_right
  · rw [← hAmap]; exact hmin
  · rw [← hAmap,← hBmap]; exact hsep

end WindowTree
