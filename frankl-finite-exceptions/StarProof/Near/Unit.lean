module

public import StarProof.LargeK.Main
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Finset
namespace Near
open StarProofLargeK UniformCross
variable {n k r t : ℕ}

/-- deficiency form of Hall's theorem -/
theorem hall {S : Fin r → PointSet n} (hS : ∀ i, (S i).Nonempty) {m : ℕ} (hm : m + 1 ≤ r)
    (h : ∀ x : Fin r → Fin n, (∀ i, x i ∈ S i) → (univ.image x).card ≤ m) :
    ∃ J : Finset (Fin r), J.Nonempty ∧ (J.biUnion S).card + r ≤ J.card + m := by
  classical
  let δ := r - (m + 1)
  let T : Fin r → Finset (Fin n ⊕ Fin δ) := fun i => (S i).disjSum univ
  by_cases hH : ∃ f : Fin r → Fin n ⊕ Fin δ, Function.Injective f ∧ ∀ i, f i ∈ T i
  · exfalso
    obtain ⟨f, hf, hfT⟩ := hH
    choose y hy using hS
    let x : Fin r → Fin n := fun i => (f i).elim id fun _ => y i
    have hx : ∀ i, x i ∈ S i := by
      intro i
      have := hfT i
      simp only [x]
      rcases hfi : f i with a | b
      · rw [hfi] at this; exact inl_mem_disjSum.mp this
      · exact hy i
    have h1 : (univ.image f) ⊆ (univ.image x).disjSum univ := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := mem_image.mp hp
      rcases hfi : f i with a | b
      · refine inl_mem_disjSum.mpr (mem_image.mpr ⟨i, mem_univ _, ?_⟩)
        simp only [x, hfi]; rfl
      · exact inr_mem_disjSum.mpr (mem_univ _)
    have h2 := card_le_card h1
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin, card_disjSum, card_univ, Fintype.card_fin] at h2
    have := h x hx
    simp only [δ] at h2; omega
  · rw [← Finset.all_card_le_biUnion_card_iff_exists_injective] at hH
    push Not at hH
    obtain ⟨J, hJ⟩ := hH
    have hJn : J.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; simp at hJ
    have h1 : (J.biUnion S).disjSum (univ : Finset (Fin δ)) ⊆ J.biUnion T := by
      intro p hp
      rcases p with a | b
      · obtain ⟨i, hi, ha⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hp)
        exact mem_biUnion.mpr ⟨i, hi, inl_mem_disjSum.mpr ha⟩
      · obtain ⟨i, hi⟩ := hJn
        exact mem_biUnion.mpr ⟨i, hi, inr_mem_disjSum.mpr (mem_univ _)⟩
    have h2 := card_le_card h1
    rw [card_disjSum, card_univ, Fintype.card_fin] at h2
    refine ⟨J, hJn, ?_⟩
    simp only [δ] at h2; omega

theorem scal {v : ℕ} (ht : 1 ≤ t) (htv : t < v) (hvn : v < n) (hnr : n ≤ r) :
    (n-v)^(r-v+t) * n^(v-t) < (n-t)^r := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hvR : (0:ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  set x : ℝ := 1 - v/n with hx
  set y : ℝ := 1 - t/n with hy
  have hx0 : 0 < x := by rw [hx, sub_pos, div_lt_one hn]; exact_mod_cast hvn
  have hy0 : 0 < y := by rw [hy, sub_pos, div_lt_one hn]; exact_mod_cast (by omega : t < n)
  have hy1 : y ≤ 1 := by rw [hy]; linarith [show (0:ℝ) ≤ t/n by positivity]
  have h1 : x < y ^ ((v:ℝ)/t) := by
    have := one_add_mul_self_lt_rpow_one_add (s := -((t:ℝ)/n)) (by linarith) (by
      rw [neg_ne_zero]; positivity) (p := (v:ℝ)/t) (by rw [lt_div_iff₀ htR, one_mul]; exact_mod_cast htv)
    rw [show 1 + -((t:ℝ)/n) = y by rw [hy]; ring] at this
    refine lt_of_eq_of_lt ?_ this
    rw [hx]; field_simp; ring
  have hv' : ((r-v+t:ℕ):ℝ) = r - v + t := by push_cast [Nat.cast_sub (show v ≤ r by omega)]; ring
  have h2 : x^(r-v+t) < y^r := by
    calc x^(r-v+t) < (y ^ ((v:ℝ)/t))^(r-v+t) := pow_lt_pow_left₀ h1 hx0.le (by omega)
      _ = y^((v:ℝ)/t * ((r-v+t:ℕ):ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
      _ ≤ y^(r:ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_ge hy0 hy1 ?_
          rw [hv', div_mul_eq_mul_div, le_div_iff₀ htR]
          have a1 : (t:ℝ) ≤ v := by exact_mod_cast htv.le
          have a2 : (v:ℝ) ≤ r := by exact_mod_cast (by omega : v ≤ r)
          nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr a2)]
      _ = _ := Real.rpow_natCast _ _
  have h3 := mul_lt_mul_of_pos_right h2 (pow_pos hn r)
  have e1 : x * n = ((n-v:ℕ):ℝ) := by rw [hx, Nat.cast_sub hvn.le]; field_simp
  have e2 : y * n = ((n-t:ℕ):ℝ) := by rw [hy, Nat.cast_sub (by omega)]; field_simp
  have e3 : (n:ℝ)^r = (n:ℝ)^(r-v+t) * (n:ℝ)^(v-t) := by rw [← pow_add]; congr 1; omega
  rw [← mul_pow, e2, e3, ← mul_assoc, ← mul_pow, e1] at h3
  exact_mod_cast h3

theorem star_unit (ht : 1 ≤ t) (htk : t ≤ k) (hn : n = k + 1) (hnr : n ≤ r)
    {F : Fin r → Family n} (hU : Uniform k F) (hF : CrossIntersecting t F) :
    ∏ i, (F i).card ≤ (n-t).choose (k-t) ^ r ∧ (∏ i, (F i).card = (n-t).choose (k-t) ^ r ↔
        ∃ T : Finset (Fin n), T.card = t ∧ ∀ i, F i = fullStar k T) := by
  classical
  have hback : (∃ T : PointSet n, T.card = t ∧ ∀ i, F i = fullStar k T) →
      ∏ i, (F i).card = (n-t).choose (k-t) ^ r := by
    rintro ⟨T, hT, h⟩
    simp [h, card_star (show T.card ≤ k by omega), hT]
  have hch : (n-t).choose (k-t) = n - t := by
    rw [show n - t = (k - t) + 1 by omega]; exact Nat.choose_succ_self_right _
  suffices h : ∏ i, (F i).card < (n-t).choose (k-t) ^ r ∨
      ((∀ i, (F i).card ≤ n-t) ∧ ∃ T : PointSet n, T.card = t ∧ ∀ i, F i ⊆ fullStar k T) by
    rcases h with h | ⟨h1, T, hT, h2⟩
    · exact ⟨h.le, fun e => absurd e h.ne, hback⟩
    · have h3 : ∏ i, (F i).card ≤ (n-t).choose (k-t) ^ r := by
        rw [hch]; simpa using prod_le_prod fun i (_ : i ∈ (univ : Finset (Fin r))) => h1 i
      refine ⟨h3, fun e => ⟨T, hT, fun i => ?_⟩, hback⟩
      refine eq_of_subset_of_card_le (h2 i) ?_
      rw [card_star (by omega), hT, hch]
      by_contra hlt
      push Not at hlt
      have hpos : ∀ j ∈ (univ : Finset (Fin r)), 0 < (F j).card := by
        intro j _
        by_contra h0
        have h0 : (F j).card = 0 := by omega
        rw [prod_eq_zero (mem_univ j) h0, hch] at e
        exact (pow_pos (by omega : 0 < n - t) r).ne e
      have := prod_lt_prod₀ (s := univ) (f := fun j => (F j).card) (g := fun _ => n - t)
        hpos (fun j _ => h1 j) ⟨i, mem_univ _, hlt⟩
      rw [prod_const, card_univ, Fintype.card_fin, ← hch, e] at this
      exact lt_irrefl _ this
  by_cases hne : ∀ i, (F i).Nonempty
  swap
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    left
    rw [prod_eq_zero (mem_univ i) (by rw [hi]; rfl)]
    exact pow_pos (Nat.choose_pos (by omega)) _
  let S : Fin r → PointSet n := fun i => univ.filter fun x => ({x}ᶜ : PointSet n) ∈ F i
  have hFS : ∀ i, F i = (S i).image fun x => ({x}ᶜ : PointSet n) := by
    intro i; ext X
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hX
      have h1 : (Xᶜ).card = 1 := by rw [card_compl, Fintype.card_fin, hU i X hX]; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have : ({x}ᶜ : PointSet n) = X := by rw [← hx, compl_compl]
      exact ⟨x, by rw [this]; exact hX, this⟩
    · rintro ⟨x, h, rfl⟩; exact h
  have hcard : ∀ i, (F i).card = (S i).card := fun i => by
    conv_lhs => rw [hFS i]
    exact card_image_of_injective _ fun x y h => singleton_injective (compl_injective h)
  have hSne : ∀ i, (S i).Nonempty := fun i => by rw [← card_pos, ← hcard]; exact card_pos.mpr (hne i)
  obtain ⟨J, hJ, h1⟩ := hall hSne (m := n - t) (by omega) (fun x hx => by
    have := hF (fun i => ({x i}ᶜ : PointSet n)) fun i => (mem_filter.mp (hx i)).2
    have e : (univ.filter fun y => ∀ i, y ∈ ({x i}ᶜ : PointSet n)) = (univ.image x)ᶜ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_singleton, mem_image, not_exists]
      exact ⟨fun h i e => h i e.symm, fun h i e => h i e.symm⟩
    rw [e, card_compl, Fintype.card_fin] at this
    omega)
  set U := J.biUnion S with hUd
  have hSU : ∀ i ∈ J, S i ⊆ U := fun i hi => subset_biUnion_of_mem S hi
  have hJr : J.card ≤ r := by simpa using card_le_univ J
  have hU0 : 0 < U.card := by
    obtain ⟨i, hi⟩ := hJ
    exact (card_pos.mpr (hSne i)).trans_le (card_le_card (hSU i hi))
  have hUn : U.card ≤ n - t := by omega
  rcases hUn.lt_or_eq with h2 | h2
  · left
    obtain ⟨v, hv⟩ : ∃ v, U.card = n - v ∧ v ≤ n := ⟨n - U.card, by omega, by omega⟩
    rw [hch]
    refine lt_of_le_of_lt ?_ (scal (v := v) ht (by omega) (by omega) hnr)
    have hSn : ∀ i, (S i).card ≤ n := fun i => by simpa using card_le_univ (S i)
    calc ∏ i, (F i).card = (∏ i ∈ J, (S i).card) * ∏ i ∈ Jᶜ, (S i).card := by
          rw [prod_mul_prod_compl]; exact prod_congr rfl fun i _ => hcard i
      _ ≤ U.card ^ J.card * n ^ (Jᶜ).card := Nat.mul_le_mul
          (prod_le_pow_card _ _ _ fun i hi => card_le_card (hSU i hi)) (prod_le_pow_card _ _ _ fun i _ => hSn i)
      _ = U.card^(r-v+t) * (U.card ^ (J.card - (r-v+t)) * n ^ (r - J.card)) := by
          rw [← mul_assoc, ← pow_add, card_compl, Fintype.card_fin]; congr 2; omega
      _ ≤ U.card^(r-v+t) * (n ^ (J.card - (r-v+t)) * n ^ (r - J.card)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by rw [← pow_add, hv.1]; congr 2; omega
  · right
    have hJu : J = univ := by rw [← card_eq_iff_eq_univ, Fintype.card_fin]; omega
    have hS : ∀ i, S i ⊆ U := fun i => hSU i (hJu ▸ mem_univ i)
    refine ⟨fun i => by rw [hcard, ← h2]; exact card_le_card (hS i), Uᶜ, ?_, fun i X hX => ?_⟩
    · rw [card_compl, Fintype.card_fin]; omega
    · refine mem_star.mpr ⟨hU i X hX, ?_⟩
      rw [hFS i] at hX
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
      exact compl_subset_compl.mpr (singleton_subset_iff.mpr (hS i hx))

end Near
