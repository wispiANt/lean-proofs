module

public import FixedProof.Locate.PerDesign2
public import FixedProof.Locate.Layout
public import FixedProof.Locate.Slice

@[expose] public section

/-!
# A design and a family

A permutation `σ` of the labels moves the positions of a layout. `X_i(ω)` is the set of labels of row `i` for the word `ω`.
-/

open Finset
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ}

/-- the labels of row `i` -/
def lab (L : Layout r n d h g) (i : Fin r) (σ : Equiv.Perm (Fin n)) (ω : Fin L.k → Fin r) : Finset (Fin n) := (row (L.S i) L.pk ω).image σ

/-- mean score of a packet -/
noncomputable def pmean (L : Layout r n d h g) (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (p : Fin L.k) : ℝ := (∑ j, c (σ (L.pk (p, j)))) / r

/-- centred scores of the letters -/
noncomputable def pscore (L : Layout r n d h g) (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (p : Fin L.k) (j : Fin r) : ℝ :=
  c (σ (L.pk (p, j))) - pmean L c σ p

/-- the shift of row `i` -/
noncomputable def shiftR (L : Layout r n d h g) (c : Fin n → ℝ) (i : Fin r) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x ∈ L.S i, c (σ x) + ∑ p, pmean L c σ p

/-- the words of row `i` that give members -/
def words (L : Layout r n d h g) (F : Finset (Finset (Fin n))) (i : Fin r) (σ : Equiv.Perm (Fin n)) : Finset (Fin L.k → Fin r) :=
  univ.filter fun ω => lab L i σ ω ∈ F

lemma test_words (L : Layout r n d h g) (F : Finset (Finset (Fin n))) (i : Fin r) (σ : Equiv.Perm (Fin n)) (ω : Fin L.k → Fin r) :
    test (words L F i σ) ω = Last.ind F (lab L i σ ω) := by
  unfold test words Last.ind; simp

lemma row_disj (L : Layout r n d h g) (i : Fin r) (ω : Fin L.k → Fin r) : Disjoint (L.S i) (univ.image fun p => L.pk (p, ω p)) := by
  rw [disjoint_left]; intro x hx hx'
  obtain ⟨p, -, rfl⟩ := mem_image.1 hx'
  exact L.pk_S _ i hx

lemma row_inj (L : Layout r n d h g) (ω : Fin L.k → Fin r) : Function.Injective fun p => L.pk (p, ω p) := fun p q e =>
  congrArg Prod.fst (L.pk.injective e)

lemma card_row (L : Layout r n d h g) (i : Fin r) (ω : Fin L.k → Fin r) : (row (L.S i) L.pk ω).card = d := by
  unfold row
  rw [card_union_of_disjoint (row_disj L i ω), card_image_of_injective _ (row_inj L ω), card_univ, Fintype.card_fin]
  exact L.card i

lemma card_lab (L : Layout r n d h g) (i : Fin r) (σ : Equiv.Perm (Fin n)) (ω : Fin L.k → Fin r) : (lab L i σ ω).card = d := by
  unfold lab; rw [card_image_of_injective _ σ.injective, card_row]

/-- `c(X_i) = V + Δ_i` -/
lemma lin_lab (L : Layout r n d h g) (c : Fin n → ℝ) (i : Fin r) (σ : Equiv.Perm (Fin n)) (ω : Fin L.k → Fin r) :
    Last.lin c (lab L i σ ω) = score (pscore L c σ) ω + shiftR L c i σ := by
  unfold Last.lin lab row score pscore shiftR
  rw [sum_image σ.injective.injOn, sum_union (row_disj L i ω), sum_image (row_inj L ω).injOn, sum_sub_distrib]; ring

lemma pscore_sum [NeZero r] (L : Layout r n d h g) (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (p : Fin L.k) : ∑ j, pscore L c σ p j = 0 := by
  have : (r : ℝ) ≠ 0 := NeZero.ne _
  unfold pscore pmean; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

lemma pscore_le [NeZero r] (L : Layout r n d h g) {c : Fin n → ℝ} {γ : ℝ} (hc : ∀ x, |c x| ≤ γ) (σ : Equiv.Perm (Fin n)) (p : Fin L.k) (j : Fin r) :
    |pscore L c σ p j| ≤ 2 * γ := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 : |pmean L c σ p| ≤ γ := by
    unfold pmean; rw [abs_div, abs_of_pos r0, div_le_iff₀ r0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hc _).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold pscore
  exact (abs_sub _ _).trans (by linarith [hc (σ (L.pk (p, j)))])

/-- the variance of a row score -/
noncomputable def svar (L : Layout r n d h g) (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := ∑ p, (∑ j, pscore L c σ p j ^ 2) / r

lemma sum_center_sq [NeZero r] (b : Fin r → ℝ) : ∑ j, (b j - (∑ i, b i) / r) ^ 2 = ∑ j, b j ^ 2 - (∑ i, b i) ^ 2 / r := by
  have : (r : ℝ) ≠ 0 := NeZero.ne _
  have e : ∀ j, (b j - (∑ i, b i) / r) ^ 2 = b j ^ 2 - 2 * ((∑ i, b i) / r) * b j + ((∑ i, b i) / r) ^ 2 := fun j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma svar_le [NeZero r] (L : Layout r n d h g) {c : Fin n → ℝ} (hc : ∑ x, c x ^ 2 = 1) (σ : Equiv.Perm (Fin n)) : svar L c σ ≤ 1 := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 : ∀ p, (∑ j, pscore L c σ p j ^ 2) / r ≤ ∑ j, c (σ (L.pk (p, j))) ^ 2 := fun p => by
    refine (div_le_self (sum_nonneg fun _ _ => sq_nonneg _) r1).trans ?_
    unfold pscore pmean; rw [sum_center_sq fun j => c (σ (L.pk (p, j)))]
    have : 0 ≤ (∑ i, c (σ (L.pk (p, i)))) ^ 2 / (r : ℝ) := by positivity
    linarith
  refine (sum_le_sum fun p _ => h1 p).trans ?_
  rw [← sum_product', univ_product_univ, ← hc, ← Equiv.sum_comp σ fun x => c x ^ 2]
  have e : ∑ z : Fin L.k × Fin r, c (σ (L.pk z)) ^ 2 = ∑ x ∈ univ.image L.pk, c (σ x) ^ 2 :=
    (sum_image (f := fun x => c (σ x) ^ 2) L.pk.injective.injOn).symm
  rw [e]; exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

lemma svar_ge [NeZero r] (L : Layout r n d h g) (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) {i0 i1 : Fin r} (h01 : i0 ≠ i1) :
    (∑ p, (c (σ (L.pk (p, i0))) - c (σ (L.pk (p, i1)))) ^ 2) / (2 * r) ≤ svar L c σ := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  unfold svar; rw [sum_div]
  refine sum_le_sum fun p _ => ?_
  rw [div_le_div_iff₀ (by positivity) r0]
  have h1 : pscore L c σ p i0 ^ 2 + pscore L c σ p i1 ^ 2 ≤ ∑ j, pscore L c σ p j ^ 2 := by
    rw [← sum_pair h01 (f := fun j => pscore L c σ p j ^ 2)]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have h2 : c (σ (L.pk (p, i0))) - c (σ (L.pk (p, i1))) = pscore L c σ p i0 - pscore L c σ p i1 := by unfold pscore; ring
  rw [h2]
  have : (pscore L c σ p i0 - pscore L c σ p i1) ^ 2 ≤ 2 * ∑ j, pscore L c σ p j ^ 2 := by
    nlinarith [sq_nonneg (pscore L c σ p i0 + pscore L c σ p i1)]
  nlinarith

lemma lab_update (L : Layout r n d h g) (i : Fin r) (σ : Equiv.Perm (Fin n)) (ω : Fin L.k → Fin r) (p : Fin L.k) {j : Fin r} (hj : j ≠ ω p) :
    σ (L.pk (p, ω p)) ∈ lab L i σ ω ∧ σ (L.pk (p, j)) ∉ lab L i σ ω ∧
      lab L i σ (Function.update ω p j) = insert (σ (L.pk (p, j))) ((lab L i σ ω).erase (σ (L.pk (p, ω p)))) := by
  have mem : ∀ (η : Fin L.k → Fin r) x, σ x ∈ lab L i σ η ↔ x ∈ L.S i ∨ ∃ q, L.pk (q, η q) = x := fun η x => by
    unfold lab row; simp
  refine ⟨(mem _ _).2 (Or.inr ⟨p, rfl⟩), fun hc => ?_, ?_⟩
  · rcases (mem _ _).1 hc with h | ⟨q, h⟩
    · exact L.pk_S _ _ h
    · have := L.pk.injective h; rw [Prod.mk.injEq] at this; obtain ⟨e1, e2⟩ := this; subst e1; exact hj e2.symm
  · ext y
    obtain ⟨x, rfl⟩ := σ.surjective y
    rw [mem_insert, mem_erase, mem, mem, σ.injective.eq_iff, σ.injective.ne_iff]
    constructor
    · rintro (h | ⟨q, rfl⟩)
      · exact Or.inr ⟨fun e => L.pk_S _ i (e ▸ h), Or.inl h⟩
      · by_cases hq : q = p
        · subst hq; left; rw [Function.update_self]
        · rw [Function.update_of_ne hq]
          exact Or.inr ⟨fun e => hq (congrArg Prod.fst (L.pk.injective e)), Or.inr ⟨q, rfl⟩⟩
    · rintro (rfl | ⟨h1, (h | ⟨q, rfl⟩)⟩)
      · exact Or.inr ⟨p, by rw [Function.update_self]⟩
      · exact Or.inl h
      · have hq : q ≠ p := by rintro rfl; exact h1 rfl
        exact Or.inr ⟨q, by rw [Function.update_of_ne hq]⟩

/-- the row tests of a shifted feasible family are closed upwards and free -/
lemma rows_words [NeZero r] (L : Layout r n d h g) {c : Fin n → ℝ} (hc : Monotone c) {F : Finset (Finset (Fin n))} (hs : Last.Shifted F) {s : ℕ}
    (hf : Last.Feasible r s F) (hhs : h < s) (σ : Equiv.Perm (Fin n)) : Rows (pscore L c σ) fun i => words L F i σ := by
  refine ⟨pscore_sum L c σ, ⟨fun p j => (σ (L.pk (p, j))).val, ?_, ?_, ?_⟩, ?_⟩
  · intro p j j' e
    have := L.pk.injective (σ.injective (Fin.ext e)); exact congrArg Prod.snd this
  · intro p j j' e
    exact sub_le_sub_right (hc (Fin.le_def.2 e)) _
  · intro i ω hω p j hj
    simp only [words, mem_filter, mem_univ, true_and] at hω ⊢
    by_cases e : j = ω p
    · subst e; rwa [Function.update_eq_self]
    · obtain ⟨h1, h2, h3⟩ := lab_update L i σ ω p e
      rw [h3]
      refine hs _ hω _ _ (lt_of_le_of_ne (Fin.le_def.2 hj) fun e' => e ?_) h1 h2
      exact (congrArg Prod.snd (L.pk.injective (σ.injective e'))).symm
  · intro X hX hall
    simp only [words, mem_filter, mem_univ, true_and] at hall
    have h1 := hf (fun i => lab L i σ (X i)) hall
    have h2 : (univ.biUnion fun i => lab L i σ (X i))ᶜ ⊆ L.hol.image σ := fun y hy => by
      obtain ⟨x, rfl⟩ := σ.surjective y
      by_contra hc
      have hx : x ∉ L.hol := fun h => hc (mem_image_of_mem _ h)
      rw [mem_compl] at hy; apply hy
      rw [mem_biUnion]
      by_cases hz : ∃ z, L.pk z = x
      · obtain ⟨⟨p, j⟩, rfl⟩ := hz
        obtain ⟨i, hi⟩ := (hX p).2 j
        refine ⟨i, mem_univ _, mem_image_of_mem _ (mem_union_right _ (mem_image.2 ⟨p, mem_univ _, ?_⟩))⟩
        simp only at hi; rw [hi]
      · push Not at hz
        obtain ⟨i, hi⟩ := L.cover x hx hz
        exact ⟨i, mem_univ _, mem_image_of_mem _ (mem_union_left _ hi)⟩
    have h3 := card_le_card h2
    rw [card_compl, Fintype.card_fin, card_image_of_injective _ σ.injective, L.hol_card] at h3
    omega

end Locate
