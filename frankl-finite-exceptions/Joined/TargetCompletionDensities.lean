module

public import Joined.CompletedPartition
public import Joined.PartLinkAverages
public import Joined.TrimProduct

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Passing density on arbitrary two ordered ground sets as an iterated
slice average. This converts the removal inequality to the repair input. -/
theorem product_slice_passing_density (V W : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) :
    density (V.powersetCard k ×ˢ W.powersetCard l) (· ∈ D) =
      sliceAvg V k (fun X => sliceAvg W l (fun Y => if (X,Y) ∈ D then 1 else 0)) := by
  classical
  rw [density]
  unfold sliceAvg
  rw [← sum_div, div_div, mul_comm (W.card.choose l : ℝ), ← Nat.cast_mul, ← card_powersetCard,
    ← card_powersetCard, ← card_product]
  have h := sum_product (V.powersetCard k) (W.powersetCard l)
    (fun Z => if Z ∈ D then (1 : ℝ) else 0)
  rw [← h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Link density at an outside label, represented by inserting the tag
into a smaller outside slice. -/
theorem product_slice_right_link (V W : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) (z : ℕ) (hz : z ∈ W) :
    density ((V.powersetCard k ×ˢ W.powersetCard (l+1)).filter fun X => z ∈ X.2) (· ∈ D) =
      sliceAvg V k (fun X => sliceAvg (W.erase z) l
        (fun Y => if (X,insert z Y) ∈ D then 1 else 0)) := by
  classical
  let T := (W.powersetCard (l+1)).filter (fun Y => z ∈ Y)
  have he : (V.powersetCard k ×ˢ W.powersetCard (l+1)).filter (fun X => z ∈ X.2) =
      V.powersetCard k ×ˢ T := by
    ext X
    simp only [mem_filter, mem_product,T]
    tauto
  have hc : T.card = (W.erase z).card.choose l := by
    have h := tagged_powersetCard_sum W l hz (fun _ => (1 : ℝ))
    simpa [T, sum_const, nsmul_eq_mul, card_powersetCard] using h
  rw [he,density]
  unfold sliceAvg
  rw [← sum_div, div_div, mul_comm ((W.erase z).card.choose l : ℝ), ← hc,
    ← Nat.cast_mul, ← card_powersetCard, ← card_product]
  have h := sum_product (V.powersetCard k) T (fun Z => if Z ∈ D then (1 : ℝ) else 0)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  have hs (X : Finset ℕ) :
      (∑ Y ∈ T, if (X,Y) ∈ D then (1 : ℝ) else 0) =
        ∑ Y ∈ (W.erase z).powersetCard l, if (X,insert z Y) ∈ D then (1 : ℝ) else 0 :=
    tagged_powersetCard_sum W l hz (fun Y => if (X,Y) ∈ D then 1 else 0)
  rw [h, sum_congr rfl (fun X _ => hs X)]

/-- Link density at an inside label, represented by inserting the tag
into a smaller inside slice. -/
theorem product_slice_left_link (V W : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) (z : ℕ) (hz : z ∈ V) :
    density ((V.powersetCard (k+1) ×ˢ W.powersetCard l).filter fun X => z ∈ X.1) (· ∈ D) =
      sliceAvg (V.erase z) k (fun X => sliceAvg W l
        (fun Y => if (insert z X,Y) ∈ D then 1 else 0)) := by
  classical
  let T := (V.powersetCard (k+1)).filter (fun X => z ∈ X)
  have he : (V.powersetCard (k+1) ×ˢ W.powersetCard l).filter (fun X => z ∈ X.1) =
      T ×ˢ W.powersetCard l := by
    ext X
    simp only [mem_filter, mem_product,T]
    tauto
  have hc : T.card = (V.erase z).card.choose k := by
    have h := tagged_powersetCard_sum V k hz (fun _ => (1 : ℝ))
    simpa [T, sum_const, nsmul_eq_mul, card_powersetCard] using h
  rw [he,density]
  unfold sliceAvg
  rw [← sum_div, div_div, mul_comm (W.card.choose l : ℝ), ← hc,
    ← Nat.cast_mul, ← card_powersetCard, ← card_product]
  have h := sum_product T (W.powersetCard l) (fun Z => if Z ∈ D then (1 : ℝ) else 0)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_comm] at h
  have hs (Y : Finset ℕ) :
      (∑ X ∈ T, if (X,Y) ∈ D then (1 : ℝ) else 0) =
        ∑ X ∈ (V.erase z).powersetCard k, if (insert z X,Y) ∈ D then (1 : ℝ) else 0 :=
    tagged_powersetCard_sum V k hz (fun X => if (X,Y) ∈ D then 1 else 0)
  rw [h, sum_congr rfl (fun Y _ => hs Y),sum_comm]


private theorem shifted_indicator_left (V : Finset ℕ)
    (D : Finset (Finset ℕ × Finset ℕ))
    (h : ∀ X Y, (X,Y) ∈ D → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
      (insert y (X.erase x),Y) ∈ D)
    (Y : Finset ℕ) (X : Finset ℕ) (_ : X ⊆ V)
    (x : ℕ) (hx : x ∈ X) (y : ℕ) (hy : y ∈ V) (hy' : y ∉ X) (hxy : x < y) :
    (if (X,Y) ∈ D then (1 : ℝ) else 0) ≤ if (insert y (X.erase x),Y) ∈ D then 1 else 0 := by
  by_cases hp : (X,Y) ∈ D
  · simp [hp,h X Y hp x hx y hy hy' hxy]
  · simp only [hp,ite_false]
    split_ifs <;> norm_num

private theorem shifted_indicator_right (W : Finset ℕ)
    (D : Finset (Finset ℕ × Finset ℕ))
    (h : ∀ X Y, (X,Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ W, y ∉ Y → x < y →
      (X,insert y (Y.erase x)) ∈ D)
    (X : Finset ℕ) (Y : Finset ℕ) (_ : Y ⊆ W)
    (x : ℕ) (hx : x ∈ Y) (y : ℕ) (hy : y ∈ W) (hy' : y ∉ Y) (hxy : x < y) :
    (if (X,Y) ∈ D then (1 : ℝ) else 0) ≤ if (X,insert y (Y.erase x)) ∈ D then 1 else 0 := by
  by_cases hp : (X,Y) ∈ D
  · simp [hp,h X Y hp x hx y hy hy' hxy]
  · simp only [hp,ite_false]
    split_ifs <;> norm_num

private theorem missing_plus_present {T : Type*} [DecidableEq T] (S D : Finset T)
    (hS : S.Nonempty) : density S (· ∉ D) + density S (· ∈ D) = 1 := by
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  unfold density
  rw [← add_div, filter_notMem_eq_sdiff, filter_mem_eq_inter, ← Nat.cast_add,
    card_sdiff_add_card_inter, div_self hs]

/-- Trim both ordered parts, then pad the outside. The repair inputs are
checked on the original real complement, and each retained label keeps
its original link lower bound. -/
theorem repair_trimmed_padded_complement (a₀ : ℝ) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (h k l : ℕ) (V V' U U' P : Finset ℕ) (D : Finset (Finset ℕ × Finset ℕ)),
        0 < h → V'.card = h*(k+1) → (U' ∪ P).card = h*(l+1) → l+1 ≤ U'.card →
        V' ⊆ V → U' ⊆ U →
        (∀ x ∈ V \ V', ∀ y ∈ V', x < y) →
        (∀ x ∈ U \ U', ∀ y ∈ U', x < y) →
        (∀ x ∈ U', ∀ y ∈ P, x < y) →
        (∀ X Y, (X,Y) ∈ D → Y.card = l+1) →
        (∀ X Y, (X,Y) ∈ D → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
          (insert y (X.erase x),Y) ∈ D) →
        (∀ X Y, (X,Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
          (X,insert y (Y.erase x)) ∈ D) →
        let S := V.powersetCard (k+1) ×ˢ U.powersetCard (l+1)
        density S (· ∉ D) ≤ τ₀ →
        (∀ y ∈ V', a₀ ≤ density (S.filter fun X => y ∈ X.1) (· ∈ D)) →
        (∀ y ∈ U', a₀ ≤ density (S.filter fun X => y ∈ X.2) (· ∈ D)) →
        ∃ X Y : Fin h → Finset ℕ,
          (∀ i, (X i,Y i) ∈ D) ∧ V' ⊆ univ.biUnion X ∧ U' ⊆ univ.biUnion Y := by
  classical
  obtain ⟨τ₀,hτ₀,hr⟩ := repair_padded_complement a₀ ha₀ ha₁
  refine ⟨τ₀,hτ₀,?_⟩
  intro h k l V V' U U' P D hh hcardV hcardU hU hVsub hUsub hVsep hUsep hOrder
    hsize hLeft hRight S hMissing hLinkLeft hLinkRight
  let T := V'.powersetCard (k+1) ×ˢ U'.powersetCard (l+1)
  let F (X Y : Finset ℕ) := if (X,Y) ∈ D then (1 : ℝ) else 0
  have hk : k+1 ≤ V'.card := by rw [hcardV]; exact Nat.le_mul_of_pos_left _ hh
  have hT : T.Nonempty := (powersetCard_nonempty.mpr hk).product (powersetCard_nonempty.mpr hU)
  have hS : S.Nonempty := (powersetCard_nonempty.mpr (hk.trans (card_le_card hVsub))).product
    (powersetCard_nonempty.mpr (hU.trans (card_le_card hUsub)))
  have hLeft' := shifted_indicator_left V D hLeft
  have hRight' := shifted_indicator_right U D hRight
  have hp : density S (· ∈ D) ≤ density T (· ∈ D) := by
    change density (V.powersetCard (k+1) ×ˢ U.powersetCard (l+1)) (· ∈ D) ≤
      density (V'.powersetCard (k+1) ×ˢ U'.powersetCard (l+1)) (· ∈ D)
    rw [product_slice_passing_density, product_slice_passing_density]
    exact trim_product_density V V' U U' hVsub hUsub hVsep hUsep (k+1) (l+1) hk hU F hLeft' hRight'
  have hm : density T (· ∉ D) ≤ τ₀ := by
    linarith only [hp, hMissing, missing_plus_present S D hS, missing_plus_present T D hT]
  have hl₁ (y : ℕ) (hy : y ∈ V') : a₀ ≤ density (T.filter fun X => y ∈ X.1) (· ∈ D) := by
    apply (hLinkLeft y hy).trans
    change density ((V.powersetCard (k+1) ×ˢ U.powersetCard (l+1)).filter fun X => y ∈ X.1) (· ∈ D) ≤
      density ((V'.powersetCard (k+1) ×ˢ U'.powersetCard (l+1)).filter fun X => y ∈ X.1) (· ∈ D)
    rw [product_slice_left_link V U k (l+1) D y (hVsub hy),
      product_slice_left_link V' U' k (l+1) D y hy]
    exact trim_product_left_link V V' U U' hVsub hUsub hVsep hUsep k (l+1) hk hU F hLeft' hRight' y hy
  have hl₂ (y : ℕ) (hy : y ∈ U') : a₀ ≤ density (T.filter fun X => y ∈ X.2) (· ∈ D) := by
    apply (hLinkRight y hy).trans
    change density ((V.powersetCard (k+1) ×ˢ U.powersetCard (l+1)).filter fun X => y ∈ X.2) (· ∈ D) ≤
      density ((V'.powersetCard (k+1) ×ˢ U'.powersetCard (l+1)).filter fun X => y ∈ X.2) (· ∈ D)
    rw [product_slice_right_link V U (k+1) l D y (hUsub hy),
      product_slice_right_link V' U' (k+1) l D y hy]
    rw [sliceAvg_commute V (U.erase y), sliceAvg_commute V' (U'.erase y)]
    exact trim_product_left_link U U' V V' hUsub hVsub hUsep hVsep l (k+1) hU hk
      (fun Y X => F X Y) hRight' hLeft' y hy
  exact hr h (k+1) l V' U' P D hh hcardV hcardU hU hOrder hsize
    (fun X Y h x hx y hy => hLeft X Y h x hx y (hVsub hy))
    (fun X Y h x hx y hy => hRight X Y h x hx y (hUsub hy)) hm hl₁ hl₂

end WindowRanks
