module

public import FixedProof.Scores.L39

@[expose] public section

/-!
# Lemma 39, step (1): the last row cannot complete a cover
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

set_option maxHeartbeats 2000000 in
/-- there is no exceptional event for the rows on the complement of an accepted row -/
theorem no_pair (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) (hc : NoCover r U V B κ e f) {j : ℤ} (hj : -B < j) {X Y : Finset α}
    (hX : X ⊆ U) (hY : Y ⊆ V) (cX : (X.card : ℤ) = κ + j) (cY : (Y.card : ℤ) = e - j) (hf : f j X Y)
    (hr : Room (r - 3) (U \ X).card (V \ Y).card B L κ e (-j) p₁ R) {c c' : ℕ} (hcc : c + c' = r - 3) {z : ℤ} (hz : |z| ≤ (c + 1) * B)
    (w : Od (U \ X)) (w' : Od (V \ Y)) : ¬ (Pre f κ e c z w w' ∧ Suf f κ e c' (-j + 1 - z) w w') := by
  rintro ⟨hP, hS⟩
  obtain ⟨hB, hLB⟩ := hn.LB
  have hr3 := hn.hr
  have hjL : j ≤ L := by by_contra hcon; exact h.top j X Y (by linarith) hf
  have cU : ((U \ X).card : ℤ) = U.card - κ - j := by
    have := card_sdiff_add_card_eq_card hX; zify at this; linarith
  have cV : ((V \ Y).card : ℤ) = V.card - e + j := by
    have := card_sdiff_add_card_eq_card hY; zify at this; linarith
  have cc : (c : ℤ) + c' = r - 3 := by zify [hr3] at hcc; exact hcc
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr3
  have k2 := hn.k2; have e1 := hn.e1; have e2 := hn.e2; have e3 := hn.e3; have hR := hn.hR
  have hκ : R + B ≤ κ := by
    have := hn.k1
    have pM : 0 ≤ p₁ * U.card := by have := hn.hp; positivity
    have : (R : ℝ) + B ≤ κ := by linarith
    exact_mod_cast this
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have c0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have c0' : (0 : ℤ) ≤ c' := Nat.cast_nonneg c'
  have cB : ((c : ℤ) + 1) * B ≤ r * B := by nlinarith
  have rB : 0 ≤ (r : ℤ) * B := by positivity
  have ck : κ ≤ (c + 1) * κ := by nlinarith
  have ck' : κ ≤ (c' + 1) * κ := by nlinarith
  have ce : e ≤ (c + 1) * e := by nlinarith
  have ce' : e ≤ (c' + 1) * e := by nlinarith
  have sk : (c + 1) * κ + (c' + 1) * κ = r * κ - κ := by linear_combination κ * cc
  have se : (c + 1) * e + (c' + 1) * e = r * e - e := by linear_combination e * cc
  set M' := (U \ X).card with hM'
  set N' := (V \ Y).card with hN'
  have a1 := w.card_im (iv M' 0 ((c + 1) * κ + z))
  have a2 := w'.card_im (iv N' 0 ((c + 1) * e - z))
  have a3 := w.card_im (iv M' (M' - (c' + 1) * κ - (-j + 1 - z)) M')
  have a4 := w'.card_im (iv N' (N' - (c' + 1) * e + (-j + 1 - z)) N')
  have b1 := card_iv (N := M') (lo := 0) (hi := (c + 1) * κ + z) le_rfl (by linarith) (by rw [cU]; linarith)
  have b2 := card_iv (N := N') (lo := 0) (hi := (c + 1) * e - z) le_rfl (by linarith) (by rw [cV]; nlinarith)
  have b3 := card_iv (N := M') (lo := M' - (c' + 1) * κ - (-j + 1 - z)) (hi := M') (by rw [cU]; linarith) (by linarith) le_rfl
  have b4 := card_iv (N := N') (lo := N' - (c' + 1) * e + (-j + 1 - z)) (hi := N') (by rw [cV]; nlinarith) (by linarith) le_rfl
  obtain ⟨l₁, X₁, Y₁, s1, u1, v1, q1⟩ := G_rows c _ _ _ hP (by rw [a1, b1]; ring) (by rw [a2, b2]; ring)
  obtain ⟨l₂, X₂, Y₂, s2, u2, v2, q2⟩ := G_rows c' _ _ _ hS (by rw [a3, b3]; ring) (by rw [a4, b4]; ring)
  -- all rows together
  let ι := (Fin (c + 1) ⊕ Fin (c' + 1)) ⊕ Unit
  have cι : Fintype.card ι = r := by simp only [ι, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  let E : Fin r ≃ ι := (Fintype.equivFinOfCardEq cι).symm
  let l : ι → ℤ := Sum.elim (Sum.elim l₁ l₂) fun _ => j
  let XX : ι → Finset α := Sum.elim (Sum.elim X₁ X₂) fun _ => X
  let YY : ι → Finset α := Sum.elim (Sum.elim Y₁ Y₂) fun _ => Y
  have sl : ∑ i, l i = 1 := by
    simp only [ι, l, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, s1, s2]; simp
  have m1 : ∀ i, X₁ i ⊆ U ∧ Y₁ i ⊆ V := fun i =>
    ⟨((subset_biUnion_of_mem X₁ (mem_univ i)).trans u1.le).trans ((w.im_sub _).trans sdiff_subset),
      ((subset_biUnion_of_mem Y₁ (mem_univ i)).trans v1.le).trans ((w'.im_sub _).trans sdiff_subset)⟩
  have m2 : ∀ i, X₂ i ⊆ U ∧ Y₂ i ⊆ V := fun i =>
    ⟨((subset_biUnion_of_mem X₂ (mem_univ i)).trans u2.le).trans ((w.im_sub _).trans sdiff_subset),
      ((subset_biUnion_of_mem Y₂ (mem_univ i)).trans v2.le).trans ((w'.im_sub _).trans sdiff_subset)⟩
  have all : ∀ i, XX i ⊆ U ∧ YY i ⊆ V ∧ ((XX i).card : ℤ) = κ + l i ∧ ((YY i).card : ℤ) = e - l i ∧ f (l i) (XX i) (YY i) := by
    rintro ((i | i) | i)
    · exact ⟨(m1 i).1, (m1 i).2, (q1 i).2.1, (q1 i).2.2, (q1 i).1⟩
    · exact ⟨(m2 i).1, (m2 i).2, (q2 i).2.1, (q2 i).2.2, (q2 i).1⟩
    · exact ⟨hX, hY, cX, cY, hf⟩
  have lL : ∀ i, l i ≤ L := fun i => by by_contra hcon; exact h.top _ _ _ (by linarith) (all i).2.2.2.2
  have real : ∀ i, -B < l i := by
    intro i; by_contra hcon
    have e1 := add_sum_erase univ l (mem_univ i)
    have e2 : ∑ x ∈ univ.erase i, l x ≤ ((r - 1 : ℕ) : ℤ) * L := by
      refine (sum_le_card_nsmul _ _ L fun x _ => lL x).trans ?_
      rw [card_erase_of_mem (mem_univ i), card_univ, cι, nsmul_eq_mul]
    have := hn.hB
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at e2
    linarith
  refine hc ⟨fun i => l (E i), fun i => XX (E i), fun i => YY (E i), ?_, fun i => ⟨real _, all _⟩, ?_, ?_⟩
  · rw [← sl]; exact E.sum_comp l
  · have cov : U \ univ.biUnion (fun i => XX (E i)) ⊆ w.im (iv M' ((c + 1) * κ + z) (M' - (c' + 1) * κ - (-j + 1 - z))) := by
      intro x hx
      obtain ⟨hxU, hx'⟩ := mem_sdiff.1 hx
      have hx'' : ∀ i, x ∉ XX i := fun i hi => hx' (mem_biUnion.2 ⟨E.symm i, mem_univ _, by simpa using hi⟩)
      have hxX : x ∉ X := hx'' (.inr ())
      have h1 : x ∉ w.im (iv M' 0 ((c + 1) * κ + z)) := by
        rw [← u1]; intro hh; obtain ⟨i, -, hi⟩ := mem_biUnion.1 hh; exact hx'' (.inl (.inl i)) hi
      have h2 : x ∉ w.im (iv M' (M' - (c' + 1) * κ - (-j + 1 - z)) M') := by
        rw [← u2]; intro hh; obtain ⟨i, -, hi⟩ := mem_biUnion.1 hh; exact hx'' (.inl (.inr i)) hi
      have hxI : x ∈ w.im univ := by rw [w.im_univ]; exact mem_sdiff.2 ⟨hxU, hxX⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hxI
      rw [w.mem_im, mem_iv] at h1 h2 ⊢
      have := i.2
      omega
    have := card_le_card cov
    have b5 := card_iv (N := M') (lo := (c + 1) * κ + z) (hi := M' - (c' + 1) * κ - (-j + 1 - z)) (by linarith) (by rw [cU]; linarith) (by linarith)
    rw [w.card_im] at this
    zify at this
    rw [b5] at this
    linarith
  · intro y hy
    by_cases hyY : y ∈ Y
    · exact mem_biUnion.2 ⟨E.symm (.inr ()), mem_univ _, by simpa [YY] using hyY⟩
    · have hyI : y ∈ w'.im univ := by rw [w'.im_univ]; exact mem_sdiff.2 ⟨hy, hyY⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hyI
      have hi := i.2
      by_cases hlo : (i : ℤ) < (c + 1) * e - z
      · have : (w' i : α) ∈ w'.im (iv N' 0 ((c + 1) * e - z)) := by rw [w'.mem_im, mem_iv]; omega
        rw [← v1] at this
        obtain ⟨k, -, hk⟩ := mem_biUnion.1 this
        exact mem_biUnion.2 ⟨E.symm (.inl (.inl k)), mem_univ _, by simpa [YY] using hk⟩
      · have : (w' i : α) ∈ w'.im (iv N' (N' - (c' + 1) * e + (-j + 1 - z)) N') := by
          rw [w'.mem_im, mem_iv]; refine ⟨?_, by exact_mod_cast hi⟩; linarith
        rw [← v2] at this
        obtain ⟨k, -, hk⟩ := mem_biUnion.1 this
        exact mem_biUnion.2 ⟨E.symm (.inl (.inr k)), mem_univ _, by simpa [YY] using hk⟩

end Last
