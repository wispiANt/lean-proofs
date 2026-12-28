module

public import Mathlib.Tactic
public import Joined.Last.LevelsF

@[expose] public section

universe u v w

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {α : Type u} [decAlpha : DecidableEq α]

def sliceBit (X : Finset α) (a : α) : ℝ := if a ∈ X then 1 else 0

def pairDifference {i : ℕ} (labels : Fin i × Bool ↪ α) (X : Finset α)
    (j : Fin i) : ℝ :=
  sliceBit X (labels (j, true)) - sliceBit X (labels (j, false))

/-- The product of differences of disjoint pairs of membership bits. -/
def alternatingTest {i : ℕ} (labels : Fin i × Bool ↪ α) (X : Finset α) : ℝ :=
  ∏ j, pairDifference labels X j

/-- Swapping one of the prescribed label pairs negates the product. -/
theorem alternatingTest_swap {i : ℕ} (labels : Fin i × Bool ↪ α) (X : Finset α)
    (j : Fin i) :
    alternatingTest labels (X.map (Equiv.swap (labels (j, true)) (labels (j, false))).toEmbedding) =
      -alternatingTest labels X := by
  let e := Equiv.swap (labels (j, true)) (labels (j, false))
  have he (a : α) : sliceBit (X.map e.toEmbedding) a = sliceBit X (e a) := by
    unfold sliceBit
    simp only [mem_map_equiv, e, Equiv.symm_swap]
  have h₁ : pairDifference labels (X.map e.toEmbedding) j = -pairDifference labels X j := by
    unfold pairDifference
    rw [he, he]
    simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have h₂ (t : Fin i) (ht : t ∈ univ.erase j) :
      pairDifference labels (X.map e.toEmbedding) t = pairDifference labels X t := by
    have hne := (mem_erase.mp ht).1
    have heq (b b' : Bool) : labels (t,b) ≠ labels (j,b') :=
      fun h => hne (congrArg Prod.fst (labels.injective h))
    unfold pairDifference
    rw [he, he]
    simp [e, Equiv.swap_apply_of_ne_of_ne (heq true true) (heq true false),
      Equiv.swap_apply_of_ne_of_ne (heq false true) (heq false false)]
  change (∏ t, pairDifference labels (X.map e.toEmbedding) t) =
    -(∏ t, pairDifference labels X t)
  rw [← Finset.mul_prod_erase _ _ (mem_univ j), ← Finset.mul_prod_erase _ _ (mem_univ j),
    h₁, Finset.prod_congr rfl h₂, neg_mul]

private def transversal {i : ℕ} (labels : Fin i × Bool ↪ α) (p : Fin i → Bool) :
    Finset α := univ.image (fun j => labels (j, p j))

private theorem transversal_card {i : ℕ} (labels : Fin i × Bool ↪ α) (p : Fin i → Bool) :
    (transversal labels p).card = i := by
  rw [transversal, card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun _ _ h => congrArg Prod.fst (labels.injective h)

private theorem transversal_bits {i : ℕ} (labels : Fin i × Bool ↪ α)
    (p : Fin i → Bool) (X : Finset α) :
    (∏ j, sliceBit X (labels (j,p j))) = Last.Lev.sub (transversal labels p) X := by
  have hiff : transversal labels p ⊆ X ↔ ∀ j, labels (j,p j) ∈ X := by
    simp [transversal, image_subset_iff]
  unfold Last.Lev.sub
  simp only [hiff]
  by_cases h : ∀ j, labels (j,p j) ∈ X
  · simp [h, sliceBit]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (by simp [sliceBit,hj])]
    simp [show ¬ ∀ t, labels (t,p t) ∈ X from fun contra => hj (contra j)]

private def pairSign : Bool → ℝ := fun b => if b then 1 else -1

private theorem alternating_expansion {i : ℕ} (labels : Fin i × Bool ↪ α) (X : Finset α) :
    alternatingTest labels X =
      ∑ p : Fin i → Bool, (∏ j, pairSign (p j)) * Last.Lev.sub (transversal labels p) X := by
  calc
    _ = ∏ j, ∑ b : Bool, pairSign b * sliceBit X (labels (j,b)) := by
      unfold alternatingTest
      apply prod_congr rfl
      intro j _
      simp [pairDifference, pairSign, sub_eq_add_neg, add_comm]
    _ = _ := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro p _
      rw [prod_mul_distrib, transversal_bits]

/-- The test lies in the span of monomials of degree at most i. -/
theorem alternatingTest_in_span {I : Finset α} {k i : ℕ} (labels : Fin i × Bool ↪ α)
    (hl : ∀ a, labels a ∈ I) :
    Last.Lev.res I k (alternatingTest labels) ∈ Last.Lev.V I k (i + 1) := by
  have he : alternatingTest labels =
      ∑ p : Fin i → Bool, (∏ j, pairSign (p j)) • Last.Lev.sub (transversal labels p) := by
    funext X
    rw [Finset.sum_apply]
    exact alternating_expansion labels X
  rw [he, map_sum]
  refine Submodule.sum_mem _ (fun p _ => ?_)
  rw [map_smul]
  apply Submodule.smul_mem
  apply Last.Lev.sub_mem
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact hl _
  · rw [transversal_card]
    omega

private theorem find_missed_pair {i : ℕ} (labels : Fin i × Bool ↪ α) {J : Finset α}
    (hJ : J.card < i) :
    ∃ j, labels (j,true) ∉ J ∧ labels (j,false) ∉ J := by
  classical
  by_contra h
  have hit (j : Fin i) : labels (j,true) ∈ J ∨ labels (j,false) ∈ J := by
    by_contra! hj
    exact h ⟨j,hj⟩
  let p (j : Fin i) : Bool := decide (labels (j,true) ∈ J)
  have hs : transversal labels p ⊆ J := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    by_cases hj : labels (j,true) ∈ J
    · simpa [p,hj] using hj
    · simpa [p,hj] using (hit j).resolve_left hj
  have he := card_le_card hs
  rw [transversal_card] at he
  omega

private theorem map_swap_fixed (X : Finset α) {a b : α}
    (h : a ∈ X ↔ b ∈ X) : X.map (Equiv.swap a b).toEmbedding = X := by
  apply Finset.eq_of_subset_of_card_le ?_ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change Equiv.swap a b y ∈ X
  by_cases hay : y = a
  · subst y
    simpa using h.mp hy
  by_cases hby : y = b
  · subst y
    simpa using h.mpr hy
  rwa [Equiv.swap_apply_of_ne_of_ne hay hby]

private theorem alternating_orthogonal_generator {I J : Finset α} {k i : ℕ}
    (labels : Fin i × Bool ↪ α) (hl : ∀ a, labels a ∈ I) (hJ : J.card < i) :
    ⟪Last.Lev.res I k (Last.Lev.sub J), Last.Lev.res I k (alternatingTest labels)⟫_ℝ = 0 := by
  classical
  obtain ⟨j,h₁,h₂⟩ := find_missed_pair labels hJ
  let e := Equiv.swap (labels (j,true)) (labels (j,false))
  let q : Equiv.Perm (Finset α) :=
    ⟨map e.toEmbedding, map e.symm.toEmbedding,
      fun X => by ext x; simp [mem_map_equiv],
      fun X => by ext x; simp [mem_map_equiv]⟩
  have hI : I.map e.toEmbedding = I := map_swap_fixed I (iff_of_true (hl _) (hl _))
  have hJmap : J.map e.toEmbedding = J := map_swap_fixed J
    ((iff_false_intro h₁).trans (iff_false_intro h₂).symm)
  let A := (I.powersetCard k).filter (J ⊆ ·)
  have hstay (X : Finset α) : X ∈ A ↔ q X ∈ A := by
    change X ∈ A ↔ X.map e.toEmbedding ∈ A
    simp only [A, mem_filter, mem_powersetCard, card_map]
    rw [← Finset.map_subset_map (f := e.toEmbedding) (s₁ := X) (s₂ := I), hI,
      ← Finset.map_subset_map (f := e.toEmbedding) (s₁ := J) (s₂ := X), hJmap]
  have hsum : (∑ X ∈ A, alternatingTest labels X) = ∑ X ∈ A, -alternatingTest labels X := by
    apply Finset.sum_equiv q hstay
    intro X _
    change alternatingTest labels X = -alternatingTest labels (X.map e.toEmbedding)
    rw [alternatingTest_swap, neg_neg]
  rw [sum_neg_distrib] at hsum
  rw [Last.Lev.inner_res]
  simp only [Last.Lev.sub, ite_mul, one_mul, zero_mul, ← sum_filter]
  change (∑ X ∈ A, alternatingTest labels X) = 0
  linarith only [hsum]

/-- The test function in paper 2.4(d) has the asserted orthogonal degree. -/
theorem alternatingTest_degree {I : Finset α} {k i : ℕ} (labels : Fin i × Bool ↪ α)
    (hl : ∀ a, labels a ∈ I) :
    Last.Lev.res I k (alternatingTest labels) ∈ Last.Lev.L I k i := by
  refine ⟨alternatingTest_in_span labels hl, ?_⟩
  change Last.Lev.res I k (alternatingTest labels) ∈ (Last.Lev.V I k i)ᗮ
  apply (Submodule.mem_orthogonal _ _).2
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J,hJ,rfl⟩ := hx
    exact alternating_orthogonal_generator labels hl hJ.2
  | zero => simp
  | add _ _ _ _ ihx ihy => simp [inner_add_left, ihx, ihy]
  | smul a x _ ih => simp [inner_smul_left, ih]

private def exactPairs {i : ℕ} (labels : Fin i × Bool ↪ α) (X : Finset α) : Prop :=
  ∀ j, labels (j,true) ∈ X ↔ labels (j,false) ∉ X

private def pairPattern {i : ℕ} (labels : Fin i × Bool ↪ α) (X : Finset α) (j : Fin i) : Bool :=
  decide (labels (j,true) ∈ X)

private theorem alternating_square {i : ℕ} (labels : Fin i × Bool ↪ α) (X : Finset α)
    [Decidable (exactPairs labels X)] :
    alternatingTest labels X ^ 2 = if exactPairs labels X then 1 else 0 := by
  classical
  by_cases hg : exactPairs labels X
  · rw [ite_eq_left hg, alternatingTest, ← prod_pow]
    apply prod_eq_one
    intro j _
    have hj := hg j
    by_cases h : labels (j, true) ∈ X
    · have hn := hj.mp h
      norm_num [pairDifference, sliceBit, h, hn]
    · have h' : labels (j,false) ∈ X := by by_contra hh; exact h (hj.mpr hh)
      simp [pairDifference, sliceBit, h, h']
  · rw [ite_eq_right hg, alternatingTest]
    obtain ⟨j,hj⟩ : ∃ j, ¬(labels (j,true) ∈ X ↔ labels (j,false) ∉ X) := by
      simpa only [exactPairs, not_forall] using hg
    have hz : pairDifference labels X j = 0 := by
      by_cases h₁ : labels (j,true) ∈ X <;> by_cases h₂ : labels (j,false) ∈ X <;>
        simp_all [pairDifference, sliceBit]
    simp [prod_eq_zero (mem_univ j) hz]

private theorem mem_transversal_label {i : ℕ} (labels : Fin i × Bool ↪ α)
    (p : Fin i → Bool) (j : Fin i) (b : Bool) :
    labels (j,b) ∈ transversal labels p ↔ p j = b := by
  unfold transversal
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    have hkb := labels.injective hk
    have hj : k = j := congrArg Prod.fst hkb
    exact hj ▸ congrArg Prod.snd hkb
  · intro h
    exact mem_image.mpr ⟨j,mem_univ _,congrArg (fun b => labels (j,b)) h⟩

private theorem mem_pairPattern {i : ℕ} {labels : Fin i × Bool ↪ α} {X : Finset α}
    (h : exactPairs labels X) (j : Fin i) (b : Bool) :
    labels (j,b) ∈ X ↔ pairPattern labels X j = b := by
  cases b
  · simp [pairPattern, not_congr (h j)]
  · simp [pairPattern]

open Classical in
private theorem exactPairs_card {I : Finset α} {k i : ℕ}
    (labels : Fin i × Bool ↪ α) (hl : ∀ a, labels a ∈ I) (hik : i ≤ k) :
    ((I.powersetCard k).filter (exactPairs labels)).card =
      2 ^ i * (I.card - 2 * i).choose (k - i) := by
  classical
  let R : Finset α := univ.map labels
  have hmem (j : Fin i) (b : Bool) : labels (j,b) ∈ R := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have hRI : R ⊆ I := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    exact hl j
  have hR : R.card = 2 * i := by
    simp [R, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have htr (p : Fin i → Bool) : transversal labels p ⊆ R := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact hmem j (p j)
  let U := (I.powersetCard k).filter (exactPairs labels)
  let V := (univ : Finset (Fin i → Bool)) ×ˢ (I \ R).powersetCard (k - i)
  let f (X : Finset α) := (pairPattern labels X, X \ R)
  let g (a : (Fin i → Bool) × Finset α) := transversal labels a.1 ∪ a.2
  have hintersection (X : Finset α) (hX : exactPairs labels X) :
      X ∩ R = transversal labels (pairPattern labels X) := by
    ext a
    constructor
    · intro ha
      obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_map.mp (mem_inter.mp ha).2
      exact (mem_transversal_label _ _ _ _).mpr ((mem_pairPattern hX _ _).mp (mem_inter.mp ha).1)
    · intro ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact mem_inter.mpr ⟨(mem_pairPattern hX _ _).mpr rfl, hmem _ _⟩
  have hg (a : (Fin i → Bool) × Finset α) (ha : a ∈ V) :
      ∀ j b, labels (j,b) ∈ g a ↔ a.1 j = b := by
    intro j b
    have hs := (mem_powersetCard.mp (mem_product.mp ha).2).1
    have hnot : labels (j,b) ∉ a.2 := fun h => (mem_sdiff.mp (hs h)).2 (hmem j b)
    simp [g, hnot, mem_transversal_label]
  have hcard : U.card = V.card := by
    refine card_bij' (fun X _ => f X) (fun a _ => g a) ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨⟨hXI,hkX⟩, hXP⟩ := (mem_filter.mp hX).imp_left mem_powersetCard.mp
      apply mem_product.mpr
      refine ⟨mem_univ _, mem_powersetCard.mpr ⟨sdiff_subset_sdiff hXI subset_rfl, ?_⟩⟩
      have hx := card_sdiff_add_card_inter X R
      rw [hintersection X hXP, transversal_card, hkX] at hx
      exact Nat.eq_sub_of_add_eq hx
    · intro a ha
      have hA := mem_powersetCard.mp (mem_product.mp ha).2
      have hd : Disjoint R a.2 := disjoint_of_subset_right hA.1
        (sdiff_disjoint : Disjoint (I \ R) R).symm
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨union_subset ((htr _).trans hRI) (hA.1.trans sdiff_subset), ?_⟩, ?_⟩
      · change (transversal labels a.1 ∪ a.2).card = k
        rw [card_union_of_disjoint (disjoint_of_subset_left (htr _) hd), transversal_card, hA.2]
        omega
      · intro j
        rw [hg a ha j true, hg a ha j false]
        cases a.1 j <;> simp
    · intro X hX
      change transversal labels (pairPattern labels X) ∪ (X \ R) = X
      rw [← hintersection X (mem_filter.mp hX).2]
      ext x
      by_cases h : x ∈ R <;> simp [h]
    · intro a ha
      apply Prod.ext
      · funext j
        change pairPattern labels (g a) j = a.1 j
        unfold pairPattern
        simp only [hg a ha j true]
        cases a.1 j <;> rfl
      · change (transversal labels a.1 ∪ a.2) \ R = a.2
        have hA := (mem_powersetCard.mp (mem_product.mp ha).2).1
        ext x
        have hz : x ∈ a.2 → x ∉ R := fun h => (mem_sdiff.mp (hA h)).2
        simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h,hn⟩ => h.resolve_left (fun ht => hn (htr _ ht)),
          fun h => ⟨Or.inr h,hz h⟩⟩
  change U.card = _
  rw [hcard]
  change ((univ : Finset (Fin i → Bool)) ×ˢ (I \ R).powersetCard (k - i)).card = _
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    card_powersetCard, card_sdiff_of_subset hRI, hR]

/-- The test's second moment as a ratio of counts. -/
theorem alternatingTest_second_moment_count {I : Finset α} {k i : ℕ}
    (labels : Fin i × Bool ↪ α) (hl : ∀ a, labels a ∈ I) (hik : i ≤ k) :
    Last.Lev.ms I k (alternatingTest labels) =
      (2 : ℝ) ^ i * ((I.card - 2 * i).choose (k - i) : ℝ) / I.card.choose k := by
  classical
  rw [Last.Lev.ms_apply, expect_eq_sum_div_card, card_powersetCard]
  simp_rw [alternating_square]
  rw [sum_boole, exactPairs_card labels hl hik]
  push_cast
  rfl

private theorem choose_factorial_real {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℝ) = n.factorial / ((k.factorial : ℝ) * (n - k).factorial) := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (by
    simpa only [Nat.mul_assoc] using Nat.choose_mul_factorial_mul_factorial h)

private theorem falling_factorial_real {n k : ℕ} (h : k ≤ n) :
    (n.descFactorial k : ℝ) = n.factorial / (n - k).factorial := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.factorial_mul_descFactorial h)

/-- The second-moment formula for the alternating test function in paper 2.4(d). -/
theorem alternatingTest_second_moment {I : Finset α} {k i : ℕ}
    (labels : Fin i × Bool ↪ α) (hl : ∀ a, labels a ∈ I) (hk : k ≤ I.card)
    (hi : i ≤ min k (I.card - k)) :
    Last.Lev.ms I k (alternatingTest labels) =
      (2 : ℝ) ^ i * k.descFactorial i * (I.card - k).descFactorial i /
        I.card.descFactorial (2 * i) := by
  have hik := (le_min_iff.mp hi).1
  have him := (le_min_iff.mp hi).2
  rw [alternatingTest_second_moment_count labels hl hik,
    choose_factorial_real hk, choose_factorial_real (by omega : k - i ≤ I.card - 2 * i),
    falling_factorial_real hik, falling_factorial_real him,
    falling_factorial_real (by omega : 2 * i ≤ I.card)]
  rw [show I.card - 2 * i - (k - i) = I.card - k - i by omega]
  field_simp

end WindowSlices
