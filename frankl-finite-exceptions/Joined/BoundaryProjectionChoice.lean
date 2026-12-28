module

public import Joined.BadLabels
public import Joined.BoundaryMarkPairs
public import Joined.MarkedRankLinks

@[expose] public section

open Finset Window WindowCompare LastStretch

namespace WindowRanks

open Classical in
noncomputable def heavyRankMarks (V U : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) (ε : ℝ) : Finset ℕ :=
  U.filter (fun y => ε < density ((V.powersetCard k ×ˢ U.powersetCard l).filter (fun X => y ∈ X.2)) (· ∈ D))

open Classical in
theorem heavy_rank_marks_bound (V U : Finset ℕ) (k l : ℕ) (ε : ℝ)
    (hl : 0 < l) (hlU : l ≤ U.card) (hε : 0 < ε)
    (D : Finset (Finset ℕ × Finset ℕ)) (hkV : k ≤ V.card) :
    let S := V.powersetCard k ×ˢ U.powersetCard l
    let p := density S (· ∈ D)
    let M := heavyRankMarks V U k l D ε
    p ≤ ε/4 →
    (M.card : ℝ)*((l : ℝ)/U.card) ≤ 2*p/ε^2 := by
  classical
  intro S p M hp
  let f (Y : Finset ℕ) := sliceAvg V k (fun X => if (X,Y) ∈ D then (1 : ℝ) else 0)
  have hF₀ (Y : Finset ℕ) : 0 ≤ f Y :=
    avg_nonneg (fun X _ _ => by split_ifs <;> norm_num)
  have hF₁ (Y : Finset ℕ) : f Y ≤ 1 :=
    avg_le hkV (fun X _ _ => by split_ifs <;> norm_num)
  have hL : l-1+1=l := by omega
  have hp' : sliceAvg U (l-1+1) f ≤ p := by
    rw [hL,show p = _ from product_slice_passing_density V U k l D]
    exact (sliceAvg_commute _ _ _ _ _).ge
  have hLink (y : ℕ) (hy : y ∈ M) :
      1-(1-ε) ≤ sliceAvg (U.erase y) (l-1) (fun Y => f (insert y Y)) := by
    have ⟨hyU,hyε⟩ := mem_filter.mp hy
    have H := product_slice_right_link V U k (l-1) D y hyU
    rw [hL,sliceAvg_commute] at H
    linarith only [H,hyε]
  have H := bad_labels (Z := M) (a := l-1) (f := f) (filter_subset _ _) (by omega) hF₀ hF₁
    (show 0 < 2/ε by positivity) hp' hLink
  have hc : 1/(2*(2/ε)) = ε/4 := by field_simp <;> norm_num
  have hR : (2/ε)*p/2 = p/ε := by ring
  rw [hc,hR] at H
  have hL' : ((l-1 : ℕ) : ℝ) + 1 = l := by exact_mod_cast hL
  rw [hL',show 1-(1-ε)-p-ε/4 = ε/2+(ε/4-p) by ring] at H
  let q : ℝ := (M.card : ℝ)*((l : ℝ)/U.card)
  change q ≤ _
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hEq : ((l : ℝ)*M.card/U.card) = q := by dsimp [q]; ring
  rw [hEq,mul_add] at H
  have hh : q*(ε/2) ≤ p/ε := by
    linarith only [H,mul_nonneg hq₀ (sub_nonneg.mpr hp)]
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  have hhh := (le_div_iff₀ hε).mp hh
  nlinarith only [hhh]

set_option maxHeartbeats 1300000 in
open Classical in
theorem choose_boundary_mark_projection (V U : Finset ℕ) (k l : ℕ) (ε : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hU : 1 < U.card) (hlU : l ≤ U.card)
    (hε : 0 < ε) (D : Finset (Finset ℕ × Finset ℕ)) :
    let S := V.powersetCard k ×ˢ U.powersetCard l
    let p := density S (· ∈ D)
    let M := heavyRankMarks V U k l D ε
    k ≤ V.card → 0 < p → p ≤ ε/4 → p ≤ ε^2/4 → p ≤ ε^4/48 →
    (∀ x ∈ V, density (S.filter (fun X => x ∈ X.1)) (· ∈ D) ≤ 2*ε) →
    (M.card : ℝ)*((l : ℝ)/U.card) ≤ 2*p/ε^2 ∧
    ∃ z ≤ 1, let T := V.powersetCard k ×ˢ (U \ M).powersetCard (l-z)
      let E := markedProjection V U M k l z D
      (z = 0 ∧ p/3 ≤ density T (· ∈ E) ∧
        (∀ x ∈ V, density (T.filter (fun X => x ∈ X.1)) (· ∈ E) ≤ 4*ε) ∧
        (∀ y ∈ U \ M, density (T.filter (fun X => y ∈ X.2)) (· ∈ E) ≤ 4*ε)) ∨
      (z = 1 ∧ ε^2/6 ≤ density T (· ∈ E)) := by
  classical
  intro S p M hkV hp hSmall hSmall' hSmall'' hLeft
  have hM : M ⊆ U := filter_subset _ _
  let q : ℝ := (M.card : ℝ)*((l : ℝ)/U.card)
  have hq : q ≤ 2*p/ε^2 := heavy_rank_marks_bound V U k l ε hl hlU hε D hkV hSmall
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hε₂ : 0 < ε^2 := sq_pos_of_pos hε
  have hL : l-1+1=l := by omega
  have hqHalf : q ≤ 1/2 := hq.trans ((div_le_iff₀ hε₂).mpr (by linarith only [hSmall']))
  refine ⟨hq,?_⟩
  have hU₀ : (0 : ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have hU₁ : (0 : ℝ) < ((U.card-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < U.card-1 by omega)
  have hUC : ((U.card-1 : ℕ) : ℝ)+1 = U.card := by exact_mod_cast (show U.card-1+1=U.card by omega)
  have hDu : (U.card : ℝ) ≤ 2*((U.card-1 : ℕ) : ℝ) := by
    exact_mod_cast (show U.card ≤ 2*(U.card-1) by omega)
  have hLift : density S (fun X => 2 ≤ (X.2 ∩ M).card) =
      density (U.powersetCard l) (fun X => 2 ≤ (X ∩ M).card) := by
    have hh : S.filter (fun X => 2 ≤ (X.2 ∩ M).card) =
        V.powersetCard k ×ˢ ((U.powersetCard l).filter (fun X => 2 ≤ (X ∩ M).card)) := by
      ext X
      simp only [S,mem_filter,mem_product]
      tauto
    have hN : (0:ℝ) < (V.powersetCard k).card := by
      exact_mod_cast (powersetCard_nonempty.mpr hkV).card_pos
    unfold density
    rw [hh,show S = _ from rfl,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    rw [mul_div_mul_left _ _ hN.ne']
  have hRate : ((l : ℝ)/((U.card-1 : ℕ) : ℝ))*(M.card : ℝ) ≤ 2*q := by
    have hh : (l : ℝ)/((U.card-1 : ℕ) : ℝ) ≤ 2*((l : ℝ)/U.card) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hU₁ hU₀]
      nlinarith only [mul_le_mul_of_nonneg_left hDu (Nat.cast_nonneg (α := ℝ) l)]
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans_eq (by dsimp [q]; ring)
  have hQuad : (2*q)^2 ≤ p/3 := by
    have hh : 0 ≤ 4*p/ε^2 := by positivity
    have hD : 2*q ≤ 4*p/ε^2 := by
      convert mul_le_mul_of_nonneg_left hq (show 0 ≤ (2 : ℝ) by norm_num) using 1 <;> ring
    have hSq := pow_le_pow_left₀ (show 0 ≤ 2*q by positivity) hD 2
    refine hSq.trans ?_
    have hε₄ : 0 < ε^4 := by positivity
    have hEst := mul_le_mul_of_nonneg_left hSmall'' hp.le
    have hDiv : 16*p^2/ε^4 ≤ p/3 := (div_le_iff₀ hε₄).mpr (by nlinarith only [hEst])
    convert hDiv using 1 <;> ring
  have hTwo : density S (fun X => 2 ≤ (X.2 ∩ M).card) ≤ p/3 := by
    rw [hLift]
    exact (multiple_marks_probability U M l hM hU hlU).trans
      ((pow_le_pow_left₀ (by positivity) hRate 2).trans hQuad)
  obtain ⟨z,hz,hP⟩ := mark_zero_or_one S D (fun X => (X.2 ∩ M).card) p hp.le le_rfl hTwo
  refine ⟨z,hz,?_⟩
  let T := V.powersetCard k ×ˢ (U \ M).powersetCard (l-z)
  let E := markedProjection V U M k l z D
  have H := hP.trans (marked_projection_density V U M hM k l z (by omega) D)
  have hE₀ : 0 ≤ density T (· ∈ E) := by unfold density; positivity
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
  · left
    have hA : density S (fun X => (X.2 ∩ M).card = 0) ≤ 1 := by
      unfold density
      exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le ..) (Nat.cast_nonneg _)
    refine ⟨rfl,H.trans ((mul_le_mul_of_nonneg_left hA hE₀).trans_eq (mul_one _)),?_,?_⟩
    · intro x hx
      exact (unmarked_left_link_bound V U M hM k l x hk hx D hqHalf).trans
        (by linarith only [hLeft x hx])
    · intro y hy
      have hyU := (mem_sdiff.mp hy).1
      have hyM := (mem_sdiff.mp hy).2
      have hyL : density (S.filter (fun X => y ∈ X.2)) (· ∈ D) ≤ ε := by
        by_contra! H
        exact hyM (mem_filter.mpr ⟨hyU,H⟩)
      have hErase : (U.erase y).card = U.card-1 := card_erase_of_mem hyU
      have hc : ((l-1 : ℕ) : ℝ)+1 = l := by exact_mod_cast hL
      have hSub : ((l-1 : ℕ) : ℝ)/((U.card-1 : ℕ) : ℝ) ≤ (l : ℝ)/U.card := by
        rw [div_le_div_iff₀ hU₁ hU₀,← hUC,← hc]
        have hh : (l : ℝ) ≤ U.card := by exact_mod_cast hlU
        linarith only [hh,hUC,hc]
      have hSk := (mul_le_mul_of_nonneg_left hSub (Nat.cast_nonneg (α := ℝ) M.card)).trans hqHalf
      rw [← hErase] at hSk
      exact (unmarked_right_link_bound V U M hM k l y hl hy D hSk).trans
        (by linarith only [hyL,hε])
  · right
    refine ⟨rfl,?_⟩
    have hA : density S (fun X => (X.2 ∩ M).card = 1) ≤ q := by
      refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) S.card)).trans
        (product_mark_hit_bound V U M hM k l)
      have hh : (S.filter (fun X => (X.2 ∩ M).card = 1)).card ≤
          (S.filter (fun X => ¬Disjoint X.2 M)).card := by
        apply card_le_card
        intro X hX
        obtain ⟨hXs,h⟩ := mem_filter.mp hX
        refine mem_filter.mpr ⟨hXs,?_⟩
        intro he
        rw [disjoint_iff_inter_eq_empty.mp he,card_empty] at h
        omega
      exact_mod_cast hh
    have hH := H.trans (mul_le_mul_of_nonneg_left (hA.trans hq) hE₀)
    have hR := (le_div_iff₀ hε₂).mp (show p/3 ≤ density T (· ∈ E)*(2*p)/ε^2 by
      simpa only [mul_div_assoc] using hH)
    apply (le_of_mul_le_mul_right ?_ hp)
    nlinarith only [hR]

end WindowRanks
