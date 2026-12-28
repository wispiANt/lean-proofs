module

public import Joined.Last.Avg
public import Joined.Last.Hyper

@[expose] public section

/-! Lemma 26 (pair bound) for tests with values in `[0, 1]`, by colouring and thinning. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m : ℕ}

/-- disjoint sets can be moved to disjoint sets of the same sizes on both sides -/
theorem exists_perm_sets {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → Finset (Fin n))
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (h1 : ∀ i, (A i ∩ inside n m).card = (B i ∩ inside n m).card)
    (h2 : ∀ i, (A i \ inside n m).card = (B i \ inside n m).card) :
    ∃ π ∈ sides n m, ∀ i, π • A i = B i := by
  classical
  have mk : ∀ A : ι → Finset (Fin n), (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      ∃ c : Fin n → Option ι, ∀ x i, c x = some i ↔ x ∈ A i := fun A hA => by
    refine ⟨fun x => if h : ∃ i, x ∈ A i then some h.choose else none, fun x i => ?_⟩
    by_cases h : ∃ i, x ∈ A i
    · simp only [h, dite_true, Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hx; by_contra hne
        exact disjoint_left.mp (hA _ _ hne) h.choose_spec hx
    · simp only [h, dite_false, reduceCtorEq, false_iff]
      exact fun hx => h ⟨i, hx⟩
  obtain ⟨c, hc⟩ := mk A hA
  obtain ⟨c', hc'⟩ := mk B hB
  have some_card : ∀ (s : Bool) (i : ι),
      (univ.filter fun x : Fin n => decide (x.val < m) = s ∧ c x = some i).card =
      (univ.filter fun x : Fin n => decide (x.val < m) = s ∧ c' x = some i).card := fun s i => by
    cases s
    · have e : ∀ (c : Fin n → Option ι) (A : ι → Finset (Fin n)), (∀ x i, c x = some i ↔ x ∈ A i) →
          (univ.filter fun x : Fin n => decide (x.val < m) = false ∧ c x = some i) = A i \ inside n m := fun c A hc => by
        ext x; simp [hc, and_comm]
      rw [e c A hc, e c' B hc', h2]
    · have e : ∀ (c : Fin n → Option ι) (A : ι → Finset (Fin n)), (∀ x i, c x = some i ↔ x ∈ A i) →
          (univ.filter fun x : Fin n => decide (x.val < m) = true ∧ c x = some i) = A i ∩ inside n m := fun c A hc => by
        ext x; simp [hc, and_comm]
      rw [e c A hc, e c' B hc', h1]
  have total : ∀ (c : Fin n → Option ι) (s : Bool), (univ.filter fun x : Fin n => decide (x.val < m) = s).card =
      (univ.filter fun x : Fin n => decide (x.val < m) = s ∧ c x = none).card +
        ∑ i, (univ.filter fun x : Fin n => decide (x.val < m) = s ∧ c x = some i).card := fun c s => by
    rw [card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => by simp), Fintype.sum_option]
    simp only [filter_filter]
  obtain ⟨π, hπ⟩ := exists_perm (κ := Bool × Option ι) (fun x => (decide (x.val < m), c x)) (fun x => (decide (x.val < m), c' x)) (by
    rintro ⟨s, o⟩
    simp only [Prod.mk.injEq]
    cases o with
    | some i => exact some_card s i
    | none =>
      have e1 := total c s
      have e2 := total c' s
      rw [sum_congr rfl fun i _ => some_card s i] at e1
      omega)
  have hπ1 : π ∈ sides n m := fun x => by
    have := congrArg Prod.fst (hπ x); simpa using this
  refine ⟨π, hπ1, fun i => ?_⟩
  ext y
  rw [mem_smul_iff, ← hc, ← hc']
  have := congrArg Prod.snd (hπ (π⁻¹ y)); simp only at this
  rw [show π (π⁻¹ y) = y from π.apply_symm_apply y] at this
  rw [this]

/-- subsets of `S` with given sizes on the two sides -/
def thin (m a a' : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  S.powerset.filter fun B => (B ∩ inside n m).card = a ∧ (B \ inside n m).card = a'

theorem mem_thin {a a' : ℕ} {S B : Finset (Fin n)} :
    B ∈ thin m a a' S ↔ B ⊆ S ∧ (B ∩ inside n m).card = a ∧ (B \ inside n m).card = a' := by simp [thin]

theorem smul_sdiff_inside {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) (X : Finset (Fin n)) :
    σ • X \ inside n m = σ • (X \ inside n m) := by
  rw [show σ • (X \ inside n m) = σ • X \ σ • inside n m from image_sdiff _ _ σ.injective, smul_inside h]

theorem thin_smul {a a' : ℕ} {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) (Φ : Finset (Fin n) → ℝ) :
    𝔼 B ∈ thin m a a' (σ • S), Φ B = 𝔼 B ∈ thin m a a' S, Φ (σ • B) := by
  classical
  have : thin m a a' (σ • S) = (thin m a a' S).image (σ • ·) := by
    ext B; simp only [mem_image, mem_thin]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨σ⁻¹ • B, ⟨fun x hx => ?_, ?_, ?_⟩, smul_inv_smul _ _⟩
      · have : σ x ∈ B := by rw [mem_smul_iff, inv_inv] at hx; exact hx
        exact mem_smul'.mp (h1 this)
      · rw [smul_inter_inside ((sides n m).inv_mem h), card_smul']; exact h2
      · rw [smul_sdiff_inside ((sides n m).inv_mem h), card_smul']; exact h3
    · rintro ⟨B, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨smul_finset_subset_smul_finset h1, by rw [smul_inter_inside h, card_smul', h2],
        by rw [smul_sdiff_inside h, card_smul', h3]⟩
  rw [this, expect_image (fun _ _ _ _ e => MulAction.injective σ e)]

/-! ## Second moment of a class -/

theorem colour_moment (f : Fin 25 → Bool) (hf : (univ.filter fun c => f c = true).card = 9) (n : ℕ) (w : Fin n → ℝ) :
    𝔼 χ : Fin n → Fin 25, ∑ i, w i * ((if f (χ i) then 1 else 0) - 9 / 25) = 0 ∧
    𝔼 χ : Fin n → Fin 25, (∑ i, w i * ((if f (χ i) then 1 else 0) - 9 / 25)) ^ 2 = 144 / 625 * ∑ i, w i ^ 2 := by
  have g0 : 𝔼 c : Fin 25, (if f c then (1 : ℝ) else 0) = 9 / 25 := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole, hf]; simp
  have g1 : 𝔼 c : Fin 25, ((if f c then (1 : ℝ) else 0) - 9 / 25) = 0 := by
    rw [expect_sub_distrib, g0, Fintype.expect_const]; ring
  have g2 : 𝔼 c : Fin 25, ((if f c then (1 : ℝ) else 0) - 9 / 25) ^ 2 = 144 / 625 := by
    have : ∀ c, ((if f c then (1 : ℝ) else 0) - 9 / 25) ^ 2 = 7 / 25 * (if f c then (1 : ℝ) else 0) + 81 / 625 := fun c => by
      split <;> norm_num
    simp only [this]
    rw [expect_add_distrib, ← mul_expect, g0, Fintype.expect_const]; norm_num
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun i => w i.succ
    simp only [Hyp.avg_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · simp only [expect_add_distrib, h1, Fintype.expect_const, add_zero, ← mul_expect, g1, mul_zero]
    · have e : ∀ (c : Fin 25) (χ : Fin n → Fin 25), (w 0 * ((if f c then 1 else 0) - 9 / 25) +
          ∑ i : Fin n, w i.succ * ((if f (χ i) then 1 else 0) - 9 / 25)) ^ 2 =
          w 0 ^ 2 * ((if f c then 1 else 0) - 9 / 25) ^ 2 + 2 * (w 0 * ((if f c then 1 else 0) - 9 / 25)) *
            (∑ i : Fin n, w i.succ * ((if f (χ i) then 1 else 0) - 9 / 25)) +
          (∑ i : Fin n, w i.succ * ((if f (χ i) then 1 else 0) - 9 / 25)) ^ 2 := fun c χ => by ring
      simp only [e, expect_add_distrib, h2, ← mul_expect, h1, Fintype.expect_const, mul_zero, g2]
      ring

/-- the class of a colouring -/
def cls (f : Fin 25 → Bool) (χ : Fin n → Fin 25) : Finset (Fin n) := univ.filter fun x => f (χ x) = true

/-- a class is seldom smaller than `.35` of a side -/
theorem cls_small (f : Fin 25 → Bool) (hf : (univ.filter fun c => f c = true).card = 9) (I : Finset (Fin n))
    (hI : 18432 ≤ I.card) :
    𝔼 χ : Fin n → Fin 25, (if 100 * (cls f χ ∩ I).card < 35 * I.card then (1 : ℝ) else 0) ≤ 1 / 8 := by
  obtain ⟨-, h2⟩ := colour_moment f hf n fun x => if x ∈ I then 1 else 0
  have M0 : (18432 : ℝ) ≤ I.card := by exact_mod_cast hI
  have e1 : ∀ χ : Fin n → Fin 25, ∑ x, (if x ∈ I then (1 : ℝ) else 0) * ((if f (χ x) then 1 else 0) - 9 / 25) =
      (cls f χ ∩ I).card - 9 / 25 * I.card := fun χ => by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole, filter_filter]
    have a1 : (univ.filter fun x => x ∈ I) = I := by ext; simp
    have a2 : (univ.filter fun x => x ∈ I ∧ f (χ x) = true) = cls f χ ∩ I := by ext; simp [cls, and_comm]
    rw [a1, a2]; ring
  have e2 : ∑ x, (if x ∈ I then (1 : ℝ) else 0) ^ 2 = I.card := by simp
  simp only [e1, e2] at h2
  have key : ∀ χ : Fin n → Fin 25, (if 100 * (cls f χ ∩ I).card < 35 * I.card then (1 : ℝ) else 0) ≤
      10000 / (I.card : ℝ) ^ 2 * (((cls f χ ∩ I).card : ℝ) - 9 / 25 * I.card) ^ 2 := fun χ => by
    split
    · next h =>
      have h : (100 : ℝ) * (cls f χ ∩ I).card < 35 * I.card := by exact_mod_cast h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · positivity
  refine (expect_le_expect fun χ _ => key χ).trans ?_
  rw [← mul_expect, h2, show 10000 / (I.card : ℝ) ^ 2 * (144 / 625 * I.card) = 2304 / I.card by field_simp; norm_num,
    div_le_iff₀ (by linarith)]
  linarith

theorem cls_smul (f : Fin 25 → Bool) (χ : Fin n → Fin 25) (σ : Equiv.Perm (Fin n)) : cls f (χ ∘ ⇑σ⁻¹) = σ • cls f χ := by
  ext x; rw [mem_smul_iff]; simp [cls]

theorem expect_colour (σ : Equiv.Perm (Fin n)) (G : (Fin n → Fin 25) → ℝ) :
    𝔼 χ, G (χ ∘ ⇑σ⁻¹) = 𝔼 χ, G χ :=
  Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun _ => rfl

/-- if the class is large on both sides it can be thinned -/
theorem thin_nonempty {a a' : ℕ} {S : Finset (Fin n)} (h1 : a ≤ (S ∩ inside n m).card) (h2 : a' ≤ (S ∩ (inside n m)ᶜ).card) :
    (thin m a a' S).Nonempty := by
  obtain ⟨B, hB, cB⟩ := exists_subset_card_eq h1
  obtain ⟨B', hB', cB'⟩ := exists_subset_card_eq h2
  have g1 : (B ∪ B') ∩ inside n m = B := by
    ext x; simp only [mem_inter, mem_union]
    have := @hB x; have := @hB' x; simp only [mem_inter, mem_compl] at *; tauto
  have g2 : (B ∪ B') \ inside n m = B' := by
    ext x; simp only [mem_sdiff, mem_union]
    have := @hB x; have := @hB' x; simp only [mem_inter, mem_compl] at *; tauto
  refine ⟨B ∪ B', mem_thin.mpr ⟨union_subset (hB.trans inter_subset_left) (hB'.trans inter_subset_left), ?_, ?_⟩⟩
  · rw [g1, cB]
  · rw [g2, cB']

/-- Lemma 26: a uniform disjoint pair, all sizes at most `.35` of the side -/
theorem pair_bound {A A' : Finset (Fin n)} (hAA : Disjoint A A') (hm : 18432 ≤ m) (hN : 18432 ≤ n - m)
    (a1 : 100 * (A ∩ inside n m).card ≤ 35 * m) (a2 : 100 * (A \ inside n m).card ≤ 35 * (n - m))
    (b1 : 100 * (A' ∩ inside n m).card ≤ 35 * m) (b2 : 100 * (A' \ inside n m).card ≤ 35 * (n - m))
    (Φ Ψ : Finset (Fin n) → ℝ) (hΦ : ∀ X, 0 ≤ Φ X ∧ Φ X ≤ 1) (hΨ : ∀ X, 0 ≤ Ψ X ∧ Ψ X ≤ 1) :
    avg n m (fun σ => Φ (σ • A) * Ψ (σ • A')) ^ 4 ≤
      16 * avg n m (fun σ => Φ (σ • A)) ^ 3 * avg n m (fun σ => Ψ (σ • A')) ^ 2 := by
  classical
  set P := avg n m fun σ => Φ (σ • A) * Ψ (σ • A')
  have P0 : 0 ≤ P := avg_nonneg fun σ _ => mul_nonneg (hΦ _).1 (hΨ _).1
  set S : Finset (Fin n) → Finset (Finset (Fin n)) := thin m (A ∩ inside n m).card (A \ inside n m).card
  set S' : Finset (Fin n) → Finset (Finset (Fin n)) := thin m (A' ∩ inside n m).card (A' \ inside n m).card
  have c1 : (univ.filter fun c => Hyp.one c = true).card = 9 := by decide
  have c2 : (univ.filter fun c => Hyp.two c = true).card = 9 := by decide
  have range01 : ∀ (s : Finset (Finset (Fin n))) (Φ : Finset (Fin n) → ℝ), (∀ X, 0 ≤ Φ X ∧ Φ X ≤ 1) →
      0 ≤ 𝔼 B ∈ s, Φ B ∧ 𝔼 B ∈ s, Φ B ≤ 1 := fun s Φ h => by
    refine ⟨expect_nonneg fun _ _ => (h _).1, ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact expect_le hs fun _ _ => (h _).2
  have H := Hyp.hyper n (fun a => 𝔼 B ∈ S (univ.filter fun x => a x = true), Φ B)
    (fun a => 𝔼 B ∈ S' (univ.filter fun x => a x = true), Ψ B) (fun a => range01 _ _ hΦ) (fun a => range01 _ _ hΨ)
  change (𝔼 χ : Fin n → Fin 25, (𝔼 B ∈ S (cls Hyp.one χ), Φ B) * 𝔼 B ∈ S' (cls Hyp.two χ), Ψ B) ^ 4 ≤
    (𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ S (cls Hyp.one χ), Φ B) ^ 3 * (𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ S' (cls Hyp.two χ), Ψ B) ^ 2 at H
  -- one class
  have one_le : ∀ (A : Finset (Fin n)) (f : Fin 25 → Bool) (Φ : Finset (Fin n) → ℝ), (∀ X, 0 ≤ Φ X ∧ Φ X ≤ 1) →
      (𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ thin m (A ∩ inside n m).card (A \ inside n m).card (cls f χ), Φ B) ≤
        avg n m fun σ => Φ (σ • A) := fun A f Φ hΦ => by
    set T := thin m (A ∩ inside n m).card (A \ inside n m).card
    have e : (𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ T (cls f χ), Φ B) =
        𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ T (cls f χ), avg n m fun σ => Φ (σ • B) := by
      rw [← avg_const (n := n) (m := m) (𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ T (cls f χ), Φ B)]
      simp only [← avg_comm]
      refine avg_congr fun σ hσ => ?_
      rw [← expect_colour σ]
      refine expect_congr rfl fun χ _ => ?_
      rw [cls_smul]; exact thin_smul hσ Φ
    rw [e]
    refine expect_le univ_nonempty fun χ _ => ?_
    have h0 : 0 ≤ avg n m fun σ => Φ (σ • A) := avg_nonneg fun σ _ => (hΦ _).1
    rcases (T (cls f χ)).eq_empty_or_nonempty with h | h
    · rw [h, expect_empty]; exact h0
    · refine expect_le h fun B hB => ?_
      obtain ⟨-, h1, h2⟩ := mem_thin.mp hB
      obtain ⟨π, hπ, h3⟩ := exists_perm_sets (ι := Unit) (m := m) (fun _ => A) (fun _ => B) (by simp) (by simp)
        (fun _ => h1.symm) fun _ => h2.symm
      rw [← h3 (), ← avg_mul_right hπ (fun σ => Φ (σ • A))]; simp only [mul_smul]; exact le_rfl
  -- the pair
  have two_eq : (𝔼 χ : Fin n → Fin 25, (𝔼 B ∈ S (cls Hyp.one χ), Φ B) * 𝔼 B ∈ S' (cls Hyp.two χ), Ψ B) =
      𝔼 χ : Fin n → Fin 25, if (S (cls Hyp.one χ)).Nonempty ∧ (S' (cls Hyp.two χ)).Nonempty then P else 0 := by
    have e : (𝔼 χ : Fin n → Fin 25, (𝔼 B ∈ S (cls Hyp.one χ), Φ B) * 𝔼 B ∈ S' (cls Hyp.two χ), Ψ B) =
        𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ S (cls Hyp.one χ), 𝔼 B' ∈ S' (cls Hyp.two χ),
          avg n m fun σ => Φ (σ • B) * Ψ (σ • B') := by
      rw [← avg_const (n := n) (m := m) (𝔼 χ : Fin n → Fin 25, (𝔼 B ∈ S (cls Hyp.one χ), Φ B) * 𝔼 B ∈ S' (cls Hyp.two χ), Ψ B)]
      simp only [← avg_comm]
      refine avg_congr fun σ hσ => ?_
      rw [← expect_colour σ]
      refine expect_congr rfl fun χ _ => ?_
      rw [cls_smul, cls_smul, thin_smul hσ Φ, thin_smul hσ Ψ, expect_mul_expect]
    rw [e]
    refine expect_congr rfl fun χ _ => ?_
    split
    · next h =>
      rw [← expect_const h.1 P]
      refine expect_congr rfl fun B hB => ?_
      rw [← expect_const h.2 P]
      refine expect_congr rfl fun B' hB' => ?_
      obtain ⟨h0, h1, h2⟩ := mem_thin.mp hB
      obtain ⟨h0', h1', h2'⟩ := mem_thin.mp hB'
      have hd : Disjoint B B' := by
        rw [disjoint_left]; intro x hx hx'
        have a := h0 hx; have b := h0' hx'
        simp only [cls, mem_filter, mem_univ, true_and, Hyp.one, Hyp.two, decide_eq_true_eq] at a b; omega
      obtain ⟨π, hπ, h3⟩ := exists_perm_sets (ι := Bool) (m := m) (fun i => if i then A else A') (fun i => if i then B else B')
        (by intro i j hij; cases i <;> cases j <;> simp_all [disjoint_comm])
        (by intro i j hij; cases i <;> cases j <;> simp_all [disjoint_comm])
        (by intro i; cases i <;> simp [h1, h1']) (by intro i; cases i <;> simp [h2, h2'])
      have h4 := h3 true; have h5 := h3 false
      simp only [ite_true, Bool.false_eq_true, ite_false] at h4 h5
      rw [← h4, ← h5]
      change _ = avg n m _
      rw [← avg_mul_right hπ (fun σ => Φ (σ • A) * Ψ (σ • A'))]; simp only [mul_smul]
    · next h =>
      rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h
      rcases h with h | h <;> rw [h] <;> simp
  -- the classes are large with probability 1/2
  have good : 1 / 2 * P ≤ 𝔼 χ : Fin n → Fin 25, if (S (cls Hyp.one χ)).Nonempty ∧ (S' (cls Hyp.two χ)).Nonempty then P else 0 := by
    have hmn : m ≤ n := by omega
    have g := fun f hf => cls_small (n := n) f hf (inside n m) (by rw [card_inside hmn]; exact hm)
    have g' := fun f hf => cls_small (n := n) f hf (inside n m)ᶜ (by rw [card_outside hmn]; exact hN)
    have k1 := g _ c1; have k2 := g _ c2; have k3 := g' _ c1; have k4 := g' _ c2
    set B : (Fin 25 → Bool) → Finset (Fin n) → (Fin n → Fin 25) → ℝ := fun f I χ =>
      if 100 * (cls f χ ∩ I).card < 35 * I.card then (1 : ℝ) else 0
    have B0 : ∀ f I χ, 0 ≤ B f I χ := fun f I χ => by change 0 ≤ ite _ _ _; split <;> norm_num
    have B1 : ∀ f I χ, 100 * (cls f χ ∩ I).card < 35 * I.card → B f I χ = 1 := fun f I χ h => ite_eq_left h
    have key : ∀ χ : Fin n → Fin 25, P * (1 - (B Hyp.one (inside n m) χ + B Hyp.two (inside n m) χ +
        B Hyp.one (inside n m)ᶜ χ + B Hyp.two (inside n m)ᶜ χ)) ≤
        if (S (cls Hyp.one χ)).Nonempty ∧ (S' (cls Hyp.two χ)).Nonempty then P else 0 := fun χ => by
      have n1 := B0 Hyp.one (inside n m) χ; have n2 := B0 Hyp.two (inside n m) χ
      have n3 := B0 Hyp.one (inside n m)ᶜ χ; have n4 := B0 Hyp.two (inside n m)ᶜ χ
      split
      · exact mul_le_of_le_one_right P0 (by linarith)
      · next h =>
        refine mul_nonpos_of_nonneg_of_nonpos P0 ?_
        by_contra hc; push Not at hc
        have big : ∀ f I, B f I χ < 1 → 35 * I.card ≤ 100 * (cls f χ ∩ I).card := fun f I h => by
          by_contra h'; push Not at h'; rw [B1 f I χ h'] at h; exact lt_irrefl _ h
        have t1 := big _ _ (by linarith : B Hyp.one (inside n m) χ < 1)
        have t2 := big _ _ (by linarith : B Hyp.two (inside n m) χ < 1)
        have t3 := big _ _ (by linarith : B Hyp.one (inside n m)ᶜ χ < 1)
        have t4 := big _ _ (by linarith : B Hyp.two (inside n m)ᶜ χ < 1)
        rw [card_inside hmn] at t1 t2; rw [card_outside hmn] at t3 t4
        exact h ⟨thin_nonempty (by omega) (by omega), thin_nonempty (by omega) (by omega)⟩
    refine le_trans ?_ (expect_le_expect fun χ _ => key χ)
    rw [← mul_expect, expect_sub_distrib, expect_add_distrib, expect_add_distrib, expect_add_distrib, Fintype.expect_const]
    nlinarith
  rw [two_eq] at H
  have F1 := one_le A Hyp.one Φ hΦ
  have F2 := one_le A' Hyp.two Ψ hΨ
  have F10 : 0 ≤ 𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ S (cls Hyp.one χ), Φ B := expect_nonneg fun χ _ => (range01 _ _ hΦ).1
  have F20 : 0 ≤ 𝔼 χ : Fin n → Fin 25, 𝔼 B ∈ S' (cls Hyp.two χ), Ψ B := expect_nonneg fun χ _ => (range01 _ _ hΨ).1
  have G1 := pow_le_pow_left₀ (by positivity) good 4
  have G2 := mul_le_mul (pow_le_pow_left₀ F10 F1 3) (pow_le_pow_left₀ F20 F2 2) (by positivity)
    (pow_nonneg (F10.trans F1) 3)
  have G3 := (G1.trans H).trans G2
  calc P ^ 4 = 16 * (1 / 2 * P) ^ 4 := by ring
    _ ≤ 16 * (avg n m (fun σ => Φ (σ • A)) ^ 3 * avg n m (fun σ => Ψ (σ • A')) ^ 2) := by gcongr
    _ = _ := by ring

end Last
