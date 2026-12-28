module

public import Joined.BadLabels
public import Joined.RankLinks
public import Joined.Window.Ranks

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Inserting the fixed tag identifies its link slice with a
smaller unconditioned slice on the other labels. -/
theorem tagged_powersetCard {α : Type*} [DecidableEq α] (O : Finset α) (l : ℕ)
    {x : α} (hx : x ∈ O) :
    ((O.powersetCard (l + 1)).filter fun Y => x ∈ Y) =
      ((O.erase x).powersetCard l).image (insert x) := by
  ext Y
  simp only [mem_filter, mem_powersetCard, mem_image]
  constructor
  · rintro ⟨⟨hYO, hl⟩, hxY⟩
    refine ⟨Y.erase x, ⟨erase_subset_erase _ hYO, ?_⟩, insert_erase hxY⟩
    have h := card_erase_add_one hxY
    omega
  · rintro ⟨Z, ⟨hZ, hl⟩, rfl⟩
    refine ⟨⟨insert_subset hx (hZ.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem (fun hh => (mem_erase.mp (hZ hh)).1 rfl), hl]

theorem tagged_powersetCard_sum {α : Type*} [DecidableEq α] (O : Finset α) (l : ℕ)
    {x : α} (hx : x ∈ O) (f : Finset α → ℝ) :
    (∑ Y ∈ (O.powersetCard (l + 1)).filter (fun Y => x ∈ Y), f Y) =
      ∑ Z ∈ (O.erase x).powersetCard l, f (insert x Z) := by
  rw [tagged_powersetCard O l hx]
  apply sum_image
  intro A hA B hB h
  have ha : x ∉ A := fun hh => (mem_erase.mp ((mem_powersetCard.mp hA).1 hh)).1 rfl
  have hb : x ∉ B := fun hh => (mem_erase.mp ((mem_powersetCard.mp hB).1 hh)).1 rfl
  simpa only [erase_insert ha, erase_insert hb] using congrArg (fun T => T.erase x) h

/-- The paper's low-link bound on one side of a product slice. An outside
test averages the original test over the independent inside coordinate. -/
theorem bad_links_product {α : Type*} [DecidableEq α]
    (I O B : Finset α) (k l : ℕ) (hB : B ⊆ O)
    (hk : k ≤ I.card) (hl : l + 1 ≤ O.card)
    (f : Finset α → Finset α → ℝ)
    (hf : ∀ X Y, f X Y ∈ Set.Icc (0 : ℝ) 1)
    (δ κ : ℝ)
    (hδ : sliceAvg O (l + 1) (fun Y => sliceAvg I k (fun X => f X Y)) ≤ δ)
    (hκ : ∀ x ∈ B, 1 - κ ≤
      sliceAvg (O.erase x) l (fun Y => sliceAvg I k (fun X => f X (insert x Y)))) :
    ((l + 1) * B.card / O.card : ℝ) * (1 - κ - δ - 1 / 4) ≤ δ := by
  have h₀ (Y : Finset α) : 0 ≤ sliceAvg I k (fun X => f X Y) :=
    avg_nonneg (fun X _ _ => (hf X Y).1)
  have h₁ (Y : Finset α) : sliceAvg I k (fun X => f X Y) ≤ 1 :=
    avg_le hk (fun X _ _ => (hf X Y).2)
  have hh := bad_labels hB hl h₀ h₁ (by norm_num : (0 : ℝ) < 2) hδ hκ
  norm_num at hh ⊢
  linarith only [hh]

/-- The missing table on rank zero, averaged over the inside part. -/
noncomputable def outsideRankMissing {a : Parameters} (v : Split a) (D : Family a.n)
    (Y : Row a.n) : ℝ :=
  sliceAvg (initialSegment a.n v.m) v.K (fun X => if X ∪ Y ∈ D then 0 else 1)

private theorem rank_zero_product_expectation {a : Parameters} (v : Split a)
    (hK : v.K ≤ a.d) (f : Row a.n → ℝ) :
    (∑ X ∈ v.rank 0, f X) =
      ∑ Y ∈ (initialSegment a.n v.m)ᶜ.powersetCard v.g,
        ∑ X ∈ (initialSegment a.n v.m).powersetCard v.K, f (X ∪ Y) := by
  have hkl : v.K + v.g = a.d := Nat.add_sub_of_le hK
  rw [← sum_comm]
  simpa only [sub_self, sum_product] using Window.sum_rank v v.K v.g hkl f

/-- The independent slice average is exactly the missing fraction in
the central rank. -/
theorem outsideRankMissing_average {a : Parameters} (v : Split a)
    (D : Family a.n) (hm : v.m ≤ a.n) (hK : v.K ≤ a.d)
    (hI : v.K ≤ v.m) (hO : v.g ≤ v.N) :
    sliceAvg (initialSegment a.n v.m)ᶜ v.g (outsideRankMissing v D) =
      1 - v.p D 0 := by
  classical
  let I := initialSegment a.n v.m
  let O := Iᶜ
  have hi : I.card = v.m := card_initialSegment hm
  have ho : O.card = v.N := by rw [card_compl, Fintype.card_fin, hi]; rfl
  have hkl : v.K + v.g = a.d := Nat.add_sub_of_le hK
  have hzero := Window.rank_card v hm v.K v.g hkl
  rw [sub_self] at hzero
  have hr : 0 < (v.rank 0).card := by
    rw [hzero]
    exact Nat.mul_pos (Nat.choose_pos hI) (Nat.choose_pos hO)
  have hR : (0 : ℝ) < (v.rank 0).card := by exact_mod_cast hr
  have hsum := rank_zero_product_expectation v hK (fun X => if X ∈ D then (0 : ℝ) else 1)
  rw [show (∑ X ∈ v.rank 0, if X ∈ D then (0 : ℝ) else 1) = ((v.rank 0 \ D).card : ℝ) by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
    rw [filter_notMem_eq_sdiff]] at hsum
  unfold outsideRankMissing sliceAvg
  change ((∑ Y ∈ O.powersetCard v.g, (∑ X ∈ I.powersetCard v.K,
    if X ∪ Y ∈ D then (0 : ℝ) else 1) / I.card.choose v.K) / O.card.choose v.g) =
      1 - v.p D 0
  rw [← sum_div, div_div, hi, ho, ← Nat.cast_mul, ← hzero, ← hsum, Split.p]
  have hh := card_sdiff_add_card_inter (v.rank 0) D
  have hh' : (((v.rank 0) \ D).card : ℝ) + ((v.rank 0 ∩ D).card : ℝ) = (v.rank 0).card := by exact_mod_cast hh
  apply (div_eq_iff hR.ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']
  linarith only [hh']


private theorem rank_zero_through_label {a : Parameters} (v : Split a)
    (hK : v.K ≤ a.d) (l : ℕ) (hg : v.g = l + 1)
    {x : Fin a.n} (hx : x ∈ (initialSegment a.n v.m)ᶜ) (f : Row a.n → ℝ) :
    ∑ X ∈ (v.rank 0).filter (fun X => x ∈ X), f X =
      ∑ Y ∈ ((initialSegment a.n v.m)ᶜ.erase x).powersetCard l,
        ∑ X ∈ (initialSegment a.n v.m).powersetCard v.K, f (X ∪ insert x Y) := by
  classical
  let I := initialSegment a.n v.m
  let O := Iᶜ
  have hxI : x ∉ I := mem_compl.mp hx
  rw [sum_filter, rank_zero_product_expectation v hK (fun X => if x ∈ X then f X else 0), hg]
  change (∑ Y ∈ O.powersetCard (l + 1), ∑ X ∈ I.powersetCard v.K,
    if x ∈ X ∪ Y then f (X ∪ Y) else 0) = _
  have hswap (Y : Row a.n) :
      (∑ X ∈ I.powersetCard v.K, if x ∈ X ∪ Y then f (X ∪ Y) else 0) =
        if x ∈ Y then (∑ X ∈ I.powersetCard v.K, f (X ∪ Y)) else 0 := by
    by_cases HY : x ∈ Y
    · simp [HY]
    · rw [ite_eq_right HY]
      apply sum_eq_zero
      intro X HX
      have hxX : x ∉ X := fun uh => hxI ((mem_powersetCard.mp HX).1 uh)
      simp [HY, hxX]
  simp_rw [hswap]
  rw [← sum_filter, tagged_powersetCard_sum O l hx]

/-- The missing rank link is exactly the average over the tagged
outside slice with the inside slice left uniform. -/
theorem outsideRankMissing_link {a : Parameters} (v : Split a)
    (D : Family a.n) (hm : v.m ≤ a.n) (hK : v.K ≤ a.d)
    (hI : v.K ≤ v.m) (hO : v.g ≤ v.N) (l : ℕ) (hg : v.g = l + 1)
    {x : Fin a.n} (hx : x ∈ (initialSegment a.n v.m)ᶜ) :
    sliceAvg ((initialSegment a.n v.m)ᶜ.erase x) l
      (fun Y => outsideRankMissing v D (insert x Y)) = 1 - rankLink v D 0 x := by
  classical
  let I := initialSegment a.n v.m
  let O := Iᶜ
  let R := (v.rank 0).filter (fun X => x ∈ X)
  have hi : I.card = v.m := card_initialSegment hm
  have ho : O.card = v.N := by rw [card_compl, Fintype.card_fin, hi]; rfl
  have hcard : R.card = I.card.choose v.K * (O.erase x).card.choose l := by
    have hh := rank_zero_through_label v hK l hg hx (fun _ => (1 : ℝ))
    change (∑ _ ∈ R, (1 : ℝ)) =
      ∑ _ ∈ (O.erase x).powersetCard l, ∑ _ ∈ I.powersetCard v.K, (1 : ℝ) at hh
    simp only [sum_const, nsmul_eq_mul, mul_one, card_powersetCard] at hh
    rw [mul_comm] at hh
    exact_mod_cast hh
  have hsmall : l ≤ (O.erase x).card := by
    have he := card_erase_add_one hx
    change (O.erase x).card + 1 = O.card at he
    omega
  have hR : (0 : ℝ) < R.card := by
    rw [hcard]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (hi ▸ hI)) (Nat.choose_pos hsmall)
  have hsum := rank_zero_through_label v hK l hg hx (fun X => if X ∈ D then (0 : ℝ) else 1)
  change (∑ X ∈ R, if X ∈ D then (0 : ℝ) else 1) =
    ∑ Y ∈ (O.erase x).powersetCard l, ∑ X ∈ I.powersetCard v.K,
      if X ∪ insert x Y ∈ D then (0 : ℝ) else 1 at hsum
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, filter_notMem_eq_sdiff] at hsum
  have hAccept : (R ∩ D).card = ((v.rank 0).filter (fun X => x ∈ X ∧ X ∈ D)).card := by
    congr 1
    ext X
    simp only [R, mem_inter, mem_filter, and_assoc]
  unfold outsideRankMissing sliceAvg rankLink
  change (∑ Y ∈ (O.erase x).powersetCard l, (∑ X ∈ I.powersetCard v.K,
      if X ∪ insert x Y ∈ D then (0 : ℝ) else 1) / I.card.choose v.K) / (O.erase x).card.choose l =
    1 - (((v.rank 0).filter (fun X => x ∈ X ∧ X ∈ D)).card : ℝ) / R.card
  rw [← hAccept, ← sum_div, div_div, ← Nat.cast_mul, ← hcard, ← hsum]
  have hh := card_sdiff_add_card_inter R D
  have hh' : ((R \ D).card : ℝ) + (R ∩ D).card = R.card := by exact_mod_cast hh
  apply (div_eq_iff hR.ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']
  linarith only [hh']

/-- Simultaneously low outside links occupy at most a constant times
the missing fraction multiplied by N/g. -/
theorem rank_bad_outside_links {a : Parameters} (v : Split a) (D : Family a.n)
    (hm : v.m ≤ a.n) (hK : v.K ≤ a.d) (hI : v.K ≤ v.m)
    (hO : v.g ≤ v.N) (hg : 0 < v.g)
    (κ : ℝ) (hκ : κ ≤ 1 / 2) (hδ : 1 - v.p D 0 ≤ 1 / 8) :
    let B := ((initialSegment a.n v.m)ᶜ.filter fun x => rankLink v D 0 x < κ)
    ((v.g : ℝ) / v.N) * B.card ≤ 8 * (1 - v.p D 0) := by
  let I := initialSegment a.n v.m
  let O := Iᶜ
  let B := O.filter fun x => rankLink v D 0 x < κ
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  have hi : I.card = v.m := card_initialSegment hm
  have ho : O.card = v.N := by rw [card_compl, Fintype.card_fin, hi]; rfl
  have hf (X Y : Row a.n) : (if X ∪ Y ∈ D then (0 : ℝ) else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split <;> norm_num
  have hsmall : ∀ x ∈ B, 1 - κ ≤
      sliceAvg (O.erase x) l (fun Y => outsideRankMissing v D (insert x Y)) := by
    intro x hx
    have h := mem_filter.mp hx
    rw [outsideRankMissing_link v D hm hK hI hO l (by omega) h.1]
    linarith only [h.2]
  have hav : sliceAvg O (l + 1) (outsideRankMissing v D) ≤ 1 - v.p D 0 := by
    rw [← show v.g = l + 1 by omega]
    exact (outsideRankMissing_average v D hm hK hI hO).le
  have hk : v.K ≤ I.card := hi.symm ▸ hI
  have hs : l + 1 ≤ O.card := by omega
  have h := bad_links_product I O B v.K l (filter_subset _ _) hk hs
    (fun X Y => if X ∪ Y ∈ D then 0 else 1) hf (1 - v.p D 0) κ hav hsmall
  rw [ho, ← show (v.g : ℝ) = (l : ℝ) + 1 by exact_mod_cast (show v.g = l + 1 by omega)] at h
  let z : ℝ := (v.g : ℝ) * B.card / v.N
  have hz : 0 ≤ z := by unfold z; positivity
  have hcoef : (1 / 8 : ℝ) ≤ 1 - κ - (1 - v.p D 0) - 1 / 4 := by
    linarith only [hκ, hδ]
  have h' := (mul_le_mul_of_nonneg_left hcoef hz).trans h
  change (v.g : ℝ) / v.N * B.card ≤ _
  unfold z at h'
  rw [div_mul_eq_mul_div]
  linarith only [h']

end WindowRanks
