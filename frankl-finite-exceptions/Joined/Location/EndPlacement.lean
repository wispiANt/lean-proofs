module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

/-! The sorted-row chain, with the ordered coordinates given explicitly. -/

namespace Window.Location

open Finset

/-- A shifted test is monotone when every ordered coordinate increases. -/
theorem shifted_test_monotone_ordered {n k : ℕ} (f : Test n)
    (hf : ShiftedTest (d := k) f) (a b : Fin k → Fin n)
    (ha : StrictMono a) (hb : StrictMono b) (hab : ∀ j, a j ≤ b j) :
    f (univ.image a) ≤ f (univ.image b) := by
  classical
  let mix (t : ℕ) (j : Fin k) := if t ≤ j.val then b j else a j
  have hmix (t : ℕ) : StrictMono (mix t) := by
    intro i j hij
    have hval : i.val < j.val := hij
    by_cases hj : t ≤ j.val
    · by_cases hi : t ≤ i.val
      · simpa [mix, hi, hj] using hb hij
      · simpa [mix, hi, hj] using (hab i).trans_lt (hb hij)
    · have hi : ¬ t ≤ i.val := by omega
      simpa [mix, hi, hj] using ha hij
  let R (t : ℕ) : Row n := univ.image (mix t)
  have hR (t : ℕ) : R t ∈ slice n k :=
    mem_powersetCard.mpr ⟨subset_univ _, by simp [R, card_image_of_injective _ (hmix t).injective]⟩
  have hends : R k = univ.image a ∧ R 0 = univ.image b := by
    constructor
    · have hm : mix k = a := by funext j; simp [mix, not_le_of_gt j.isLt]
      simp [R, hm]
    · have hm : mix 0 = b := by funext j; simp [mix]
      simp [R, hm]
  have step (t : ℕ) : f (R (t + 1)) ≤ f (R t) := by
    by_cases ht : t < k
    · let u : Fin k := ⟨t, ht⟩
      have hm₁ : mix (t + 1) u = a u := by simp [mix, u]
      have hm₂ : mix t u = b u := by simp [mix, u]
      have hother (j : Fin k) (hj : j ≠ u) : mix (t + 1) j = mix t j := by
        have hjval : j.val ≠ t := fun h => hj (Fin.ext h)
        have he : t + 1 ≤ j.val ↔ t ≤ j.val := by omega
        simp [mix, he]
      rcases (hab u).eq_or_lt with he | hl
      · have hm : mix (t + 1) = mix t := by
          funext j
          by_cases hj : j = u
          · rw [hj, hm₁, hm₂, he]
          · exact hother j hj
        simp [R, hm]
      · have hx : a u ∈ R (t + 1) := mem_image.mpr ⟨u, mem_univ _, hm₁⟩
        have hy : b u ∉ R (t + 1) := by
          intro hy
          obtain ⟨j, _, hj⟩ := mem_image.mp hy
          by_cases hju : j = u
          · rw [hju, hm₁] at hj
            exact hl.ne hj
          · rw [hother j hju, ← hm₂] at hj
            exact hju ((hmix t).injective hj)
        have hnew : rightShift (R (t + 1)) (a u) (b u) = R t := by
          ext z
          simp only [rightShift, R, mem_insert, mem_erase, mem_image, mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨hza, j, rfl⟩)
            · exact ⟨u, hm₂⟩
            · have hju : j ≠ u := by
                intro h
                subst j
                exact hza hm₁
              exact ⟨j, (hother j hju).symm⟩
          · rintro ⟨j, rfl⟩
            by_cases hju : j = u
            · left
              rw [hju, hm₂]
            · right
              rw [← hother j hju]
              exact ⟨fun he => hju ((hmix (t + 1)).injective (he.trans hm₁.symm)), j, rfl⟩
        exact (hf.2 _ (hR _) _ hx _ hy hl).trans_eq (congrArg f hnew)
    · have hm : mix (t + 1) = mix t := by
        funext j
        have h₁ : ¬ t + 1 ≤ j.val := by have := j.isLt; omega
        have h₂ : ¬ t ≤ j.val := by have := j.isLt; omega
        simp [mix, h₁, h₂]
      simp [R, hm]
  have hh := (antitone_nat_of_succ_le (f := fun t => f (R t)) step) (Nat.zero_le k)
  change f (R k) ≤ f (R 0) at hh
  rwa [hends.1, hends.2] at hh

/-- The maximal coordinatewise right shift by at most h when the resulting
row must fit in length n. -/
def capped_end_placement {L n d : ℕ} (hd : d ≤ n) (h : ℕ)
    (x : Fin d → Fin L) (i : Fin d) : Fin n :=
  ⟨min ((x i).val + h) (n - d + i.val),
    lt_of_le_of_lt (min_le_right _ _) (by have := i.isLt; omega)⟩

theorem capped_end_placement_strictMono {L n d : ℕ} (hd : d ≤ n) (h : ℕ)
    (x : Fin d → Fin L) (hx : StrictMono x) :
    StrictMono (capped_end_placement hd h x) := by
  intro i j hij
  have hxy : (x i).val < (x j).val := hx hij
  have hij' : i.val < j.val := hij
  change min ((x i).val + h) (n - d + i.val) < min ((x j).val + h) (n - d + j.val)
  exact lt_min ((min_le_left _ _).trans_lt (by omega)) ((min_le_right _ _).trans_lt (by omega))

/-- Any ordered row with the given displacement bound lies below the capped
placement. The capacity bound comes from the cardinality of the suffix. -/
theorem capped_end_test_dominates {L n d : ℕ} (hd : d ≤ n) (h : ℕ)
    (x : Fin d → Fin L) (hx : StrictMono x) (y : Fin d → Fin n) (hy : StrictMono y)
    (hyMove : ∀ i, (y i).val ≤ (x i).val + h) (f : Test n) (hf : ShiftedTest (d := d) f) :
    f (univ.image y) ≤ f (univ.image (capped_end_placement hd h x)) := by
  classical
  apply shifted_test_monotone_ordered f hf _ _ hy (capped_end_placement_strictMono hd h x hx)
  intro i
  have hs : (Ici i).image y ⊆ Ici (y i) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact mem_Ici.mpr (hy.monotone (mem_Ici.mp hj))
  have hc := card_le_card hs
  rw [card_image_of_injective _ hy.injective, Fin.card_Ici, Fin.card_Ici] at hc
  change (y i).val ≤ min ((x i).val + h) (n - d + i.val)
  have hi := i.isLt
  have hYi := (y i).isLt
  exact le_min (hyMove i) (by omega)

/-- The capped placement also preserves the componentwise order of input rows. -/
theorem capped_end_test_monotone {L n d : ℕ} (hd : d ≤ n) (h : ℕ)
    (x x' : Fin d → Fin L) (hx : StrictMono x) (hx' : StrictMono x')
    (horder : ∀ i, x i ≤ x' i) (f : Test n) (hf : ShiftedTest (d := d) f) :
    f (univ.image (capped_end_placement hd h x)) ≤
      f (univ.image (capped_end_placement hd h x')) := by
  classical
  apply shifted_test_monotone_ordered f hf _ _
    (capped_end_placement_strictMono hd h x hx)
    (capped_end_placement_strictMono hd h x' hx')
  intro i
  change min ((x i).val + h) (n - d + i.val) ≤ min ((x' i).val + h) (n - d + i.val)
  exact min_le_min (Nat.add_le_add_right (horder i) h) le_rfl

/-- A rightward displacement bound gives the prefix comparison required by
the support witness in §19.4(b). -/
theorem ordered_end_prefix_count {L n d h b v : ℕ}
    (x : Fin d → Fin L) (y : Fin d → Fin n) (hx : StrictMono x) (hy : StrictMono y)
    (hmove : ∀ i, (y i).val ≤ (x i).val + h) (hb : b + h ≤ v) :
    prefixCount b (univ.image x) ≤ prefixCount v (univ.image y) := by
  classical
  have hcard {M : ℕ} (z : Fin d → Fin M) (hz : StrictMono z) (p : ℕ) :
      prefixCount p (univ.image z) = (univ.filter fun i => (z i).val < p).card := by
    unfold prefixCount
    have hset : univ.image z ∩ initialSegment M p = (univ.filter fun i => (z i).val < p).image z := by
      ext a
      simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter, mem_initialSegment]
      exact ⟨fun ⟨⟨i, hi⟩, ha⟩ => ⟨i, hi.symm ▸ ha, hi⟩,
        fun ⟨i, hi, ha⟩ => ⟨⟨i, ha⟩, ha ▸ hi⟩⟩
    rw [hset, card_image_of_injective _ hz.injective]
  rw [hcard x hx, hcard y hy]
  apply card_le_card
  intro i hi
  have hi' := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, by have := hmove i; omega⟩

end Window.Location
