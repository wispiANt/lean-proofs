module

public import FixedProof.Last.ExchangeB

@[expose] public section

/-! Lemma 25 on two sides, position sets that contain a prescribed set, and a union bound along a path of position sets. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d : ℕ}

/-- the sizes in Lemma 25: both sides have at least `M` labels, and `A` takes a proper share of each -/
structure Share (n m : ℕ) (A : Finset (Fin n)) (κ M : ℝ) : Prop where
  κ0 : 0 < κ
  M0 : 0 < M
  big : ∀ I, IsSide n m I → M ≤ I.card ∧ κ * (I.card : ℝ) ^ 2 ≤ ((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card)

theorem inter_out (A : Finset (Fin n)) : A ∩ (inside n m)ᶜ = A \ inside n m := by ext x; simp

/-- `A`, `A'` have the same number of labels on each side -/
def SameRank (m : ℕ) (A A' : Finset (Fin n)) : Prop :=
  (A ∩ inside n m).card = (A' ∩ inside n m).card ∧ (A \ inside n m).card = (A' \ inside n m).card

theorem SameRank.card {A A' : Finset (Fin n)} (h : SameRank m A A') : A.card = A'.card := by
  have h1 := card_sdiff_add_card_inter A (inside n m)
  have h2 := card_sdiff_add_card_inter A' (inside n m)
  have h3 := h.1; have h4 := h.2; omega
theorem SameRank.symm {A A' : Finset (Fin n)} (h : SameRank m A A') : SameRank m A' A := ⟨h.1.symm, h.2.symm⟩
theorem SameRank.trans {A A' A'' : Finset (Fin n)} (h : SameRank m A A') (h' : SameRank m A' A'') : SameRank m A A'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Share.congr {A A' : Finset (Fin n)} {κ M : ℝ} (h : Share n m A κ M) (h' : SameRank m A A') : Share n m A' κ M := by
  refine ⟨h.κ0, h.M0, fun I hI => ?_⟩
  have := h.big I hI
  have e : (A ∩ I).card = (A' ∩ I).card := by
    rcases hI with rfl | rfl
    · exact h'.1
    · rw [inter_out, inter_out]; exact h'.2
  rwa [e] at this

/-- Lemma 25 on two sides -/
theorem exchange {f : Finset (Fin n) → ℝ} (hf : ∀ I, Up I f) (h01 : ∀ X, 0 ≤ f X ∧ f X ≤ 1) {A A' : Finset (Fin n)} {κ M : ℝ}
    (hA : Share n m A κ M) (h : SameRank m A A') :
    avg n m (fun σ => |f (σ • A) - f (σ • A')|) ≤ (A \ A').card * (6 / √(κ * M)) := by
  classical
  have κ0 := hA.κ0; have M0 := hA.M0
  set B := (A' ∩ inside n m) ∪ (A \ inside n m) with hB
  have b1 : B ∩ inside n m = A' ∩ inside n m := by ext x; simp only [hB, mem_inter, mem_union, mem_sdiff]; tauto
  have b2 : B \ inside n m = A \ inside n m := by ext x; simp only [hB, mem_inter, mem_union, mem_sdiff]; tauto
  have r1 : SameRank m A B := ⟨by rw [b1]; exact h.1, by rw [b2]⟩
  have r2 : SameRank m B A' := r1.symm.trans h
  have side : ∀ {I : Finset (Fin n)}, IsSide n m I → ∀ {X Y : Finset (Fin n)}, SameRank m A X → SameRank m X Y → X \ Y ⊆ I → Y \ X ⊆ I →
      avg n m (fun σ => |f (σ • X) - f (σ • Y)|) ≤ (X \ Y).card * (6 / √(κ * M)) := fun {I} hI {X Y} hX hXY h1 h2 => by
    have hs := hA.congr hX
    obtain ⟨g1, g2⟩ := hs.big I hI
    refine (exchange_side hI (hf I) h01 κ0 _ X Y rfl hXY.card h1 h2 g2).trans ?_
    gcongr
  have e1 := side (Or.inl rfl) ⟨rfl, rfl⟩ r1 (by intro x; simp only [hB, mem_inter, mem_union, mem_sdiff]; tauto)
    (by intro x; simp only [hB, mem_inter, mem_union, mem_sdiff]; tauto)
  have e2 := side (Or.inr rfl) r1 r2 (by intro x; simp only [hB, mem_inter, mem_union, mem_sdiff, mem_compl]; tauto)
    (by intro x; simp only [hB, mem_inter, mem_union, mem_sdiff, mem_compl]; tauto)
  have e3 : (A \ A').card = (A \ B).card + (B \ A').card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [hB, mem_inter, mem_union, mem_sdiff]; tauto
    · rw [disjoint_left]; intro x; simp only [hB, mem_inter, mem_union, mem_sdiff]; tauto
  calc _ ≤ avg n m (fun σ => |f (σ • A) - f (σ • B)| + |f (σ • B) - f (σ • A')|) := avg_mono fun σ _ => abs_sub_le _ _ _
    _ ≤ (A \ B).card * (6 / √(κ * M)) + (B \ A').card * (6 / √(κ * M)) := by rw [avg_add]; exact add_le_add e1 e2
    _ = _ := by rw [e3]; push_cast; ring

/-- on one side: a set of the size of `c` that contains `ρ` and differs from `c` as little as possible -/
theorem fit_side {c ρ : Finset (Fin n)} (h : ρ.card ≤ c.card) : ∃ T ⊆ c \ ρ, (ρ ∪ T).card = c.card := by
  have h1 := le_card_sdiff ρ c
  obtain ⟨T, h2, h3⟩ := exists_subset_card_eq h1
  exact ⟨T, h2, by rw [card_union_of_disjoint (disjoint_of_subset_right h2 disjoint_sdiff), h3]; omega⟩

/-- a position set of the rank of `C` that contains `R` -/
theorem fit {C R : Finset (Fin n)} (h1 : (R ∩ inside n m).card ≤ (C ∩ inside n m).card) (h2 : (R \ inside n m).card ≤ (C \ inside n m).card) :
    ∃ C', SameRank m C C' ∧ R ⊆ C' ∧ C' ⊆ C ∪ R ∧ (C \ C').card ≤ (R \ C).card := by
  obtain ⟨T, t1, t2⟩ := fit_side h1
  obtain ⟨T', t1', t2'⟩ := fit_side h2
  have m1 : ∀ x ∈ T, x ∈ C ∧ x ∈ inside n m ∧ x ∉ R := fun x hx => by
    have := t1 hx; simp only [mem_sdiff, mem_inter] at this; tauto
  have m2 : ∀ x ∈ T', x ∈ C ∧ x ∉ inside n m ∧ x ∉ R := fun x hx => by
    have := t1' hx; simp only [mem_sdiff] at this; tauto
  set C' := R ∪ T ∪ T'
  have c1 : C' ∩ inside n m = R ∩ inside n m ∪ T := by
    ext x; have := m1 x; have := m2 x; simp only [C', mem_inter, mem_union]; tauto
  have c2 : C' \ inside n m = R \ inside n m ∪ T' := by
    ext x; have := m1 x; have := m2 x; simp only [C', mem_sdiff, mem_union]; tauto
  have sr : SameRank m C C' := ⟨by rw [c1, t2], by rw [c2, t2']⟩
  refine ⟨C', sr, fun x hx => mem_union_left _ (mem_union_left _ hx), ?_, ?_⟩
  · intro x hx; have := m1 x; have := m2 x; simp only [C', mem_union] at hx ⊢; tauto
  · rw [card_sdiff_comm sr.card]
    refine card_le_card fun x hx => ?_
    have := m1 x; have := m2 x; simp only [C', mem_sdiff, mem_union] at hx ⊢; tauto

/-- a path of required sets gives a path of position sets of the same rank -/
theorem path (C : Finset (Fin n)) (R : ℕ → Finset (Fin n)) (h : ∀ k, (R k ∩ inside n m).card ≤ (C ∩ inside n m).card ∧
    (R k \ inside n m).card ≤ (C \ inside n m).card) :
    ∃ D : ℕ → Finset (Fin n), (∀ k, SameRank m C (D k) ∧ R k ⊆ D k) ∧ (C \ D 0).card ≤ (R 0 \ C).card ∧
      ∀ k, (D k \ D (k + 1)).card ≤ (R (k + 1) \ R k).card := by
  have step : ∀ (k : ℕ) (X : {X // SameRank m C X ∧ R k ⊆ X}), ∃ Y : {X // SameRank m C X ∧ R (k + 1) ⊆ X},
      (X.1 \ Y.1).card ≤ (R (k + 1) \ R k).card := fun k X => by
    obtain ⟨C', h1, h2, _, h4⟩ := fit (C := X.1) (R := R (k + 1)) ((h (k + 1)).1.trans X.2.1.1.le) ((h (k + 1)).2.trans X.2.1.2.le)
    exact ⟨⟨C', X.2.1.trans h1, h2⟩, h4.trans (card_le_card (sdiff_subset_sdiff subset_rfl X.2.2))⟩
  choose g hg using step
  obtain ⟨C₀, h1, h2, _, h4⟩ := fit (h 0).1 (h 0).2
  let D : (k : ℕ) → {X // SameRank m C X ∧ R k ⊆ X} := fun k => Nat.rec ⟨C₀, h1, h2⟩ (fun k X => g k X) k
  exact ⟨fun k => (D k).1, fun k => (D k).2, h4, fun k => hg k (D k)⟩

/-- the probability that `C` is accepted and one of the sets of the path is not -/
theorem path_bound {F : Finset (Finset (Fin n))} (hF : Shifted F) {C : Finset (Fin n)} {κ M : ℝ} (hC : Share n m C κ M)
    {D : ℕ → Finset (Fin n)} (hD : ∀ k, SameRank m C (D k)) (Q s₀ s₁ : ℕ) (h0 : (C \ D 0).card ≤ s₀)
    (h1 : ∀ k, (D k \ D (k + 1)).card ≤ s₁) :
    avg n m (fun σ => ind F (σ • C) - if σ • C ∈ F ∧ ∀ k ≤ Q, σ • D k ∈ F then 1 else 0) ≤ (s₀ + Q * s₁ : ℕ) * (6 / √(κ * M)) := by
  have κ0 := hC.κ0; have M0 := hC.M0
  have ex := fun {A A' : Finset (Fin n)} (hA : Share n m A κ M) (h : SameRank m A A') =>
    exchange (f := ind F) (fun I => hF.up I) (fun X => ⟨ind_nonneg F X, ind_le_one F X⟩) hA h
  have pt : ∀ σ : Equiv.Perm (Fin n), (ind F (σ • C) - if σ • C ∈ F ∧ ∀ k ≤ Q, σ • D k ∈ F then 1 else 0) ≤
      |ind F (σ • C) - ind F (σ • D 0)| + ∑ k ∈ range Q, |ind F (σ • D k) - ind F (σ • D (k + 1))| := fun σ => by
    have tel : ∀ q ≤ Q, |ind F (σ • D 0) - ind F (σ • D q)| ≤ ∑ k ∈ range Q, |ind F (σ • D k) - ind F (σ • D (k + 1))| := fun q hq => by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hq) fun _ _ _ => abs_nonneg _)
      rw [← sum_range_sub' fun k => ind F (σ • D k)]
      exact abs_sum_le_sum_abs _ _
    by_cases hc : σ • C ∈ F
    · by_cases ha : ∀ k ≤ Q, σ • D k ∈ F
      · rw [ite_eq_left ⟨hc, ha⟩, show ind F (σ • C) = 1 from ite_eq_left hc]
        rw [sub_self]; positivity
      · rw [ite_eq_right fun h => ha h.2, sub_zero]
        push Not at ha
        obtain ⟨q, hq, hq'⟩ := ha
        have e1 : ind F (σ • D q) = 0 := ite_eq_right hq'
        have := tel q hq
        have h3 := abs_sub_le (ind F (σ • C)) (ind F (σ • D 0)) (ind F (σ • D q))
        rw [e1, sub_zero, sub_zero] at h3
        rw [e1, sub_zero] at this
        have := le_abs_self (ind F (σ • C))
        linarith
    · rw [ite_eq_right fun h => hc h.1, show ind F (σ • C) = 0 from ite_eq_right hc, sub_self]; positivity
  refine (avg_mono fun σ _ => pt σ).trans ?_
  rw [avg_add, avg_sum]
  have a1 : avg n m (fun σ => |ind F (σ • C) - ind F (σ • D 0)|) ≤ s₀ * (6 / √(κ * M)) := (ex hC (hD 0)).trans (by gcongr)
  have a2 : ∑ k ∈ range Q, avg n m (fun σ => |ind F (σ • D k) - ind F (σ • D (k + 1))|) ≤ ∑ _k ∈ range Q, s₁ * (6 / √(κ * M)) :=
    sum_le_sum fun k _ => (ex (hC.congr (hD k)) ((hD k).symm.trans (hD (k + 1)))).trans (by gcongr; exact h1 k)
  rw [sum_const, card_range, nsmul_eq_mul] at a2
  push_cast; linarith

/-- moving labels from the inside to the outside keeps a set in `F` -/
theorem down_mem {F : Finset (Finset (Fin n))} (hF : Shifted F) : ∀ (s : ℕ) (X Y : Finset (Fin n)), (X \ Y).card = s → X ∈ F →
    X.card = Y.card → Y ∩ inside n m ⊆ X → X \ inside n m ⊆ Y → Y ∈ F := by
  intro s
  induction s with
  | zero =>
    intro X Y hs hX hc _ _
    rwa [← eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hs)) hc.ge]
  | succ s ih =>
    intro X Y hs hX hc h1 h2
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (X \ Y).card)
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_sdiff_comm hc.symm]; omega : 0 < (Y \ X).card)
    rw [mem_sdiff] at hx hy
    have xi : x.val < m := by by_contra h; exact hx.2 (h2 (mem_sdiff.mpr ⟨hx.1, fun h' => h (mem_inside.mp h')⟩))
    have yo : ¬ y.val < m := fun h => hy.2 (h1 (mem_inter.mpr ⟨hy.1, mem_inside.mpr h⟩))
    have hF' := hF X hX x y (Fin.lt_def.mpr (by omega)) hx.1 hy.2
    refine ih (insert y (X.erase x)) Y ?_ hF' ?_ ?_ ?_
    · have : insert y (X.erase x) \ Y = (X \ Y).erase x := by
        ext z; simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | h, h'⟩
          · exact absurd hy.1 h'
          · exact ⟨h.1, h.2, h'⟩
        · rintro ⟨a, b, c⟩; exact ⟨.inr ⟨a, b⟩, c⟩
      rw [this, card_erase_of_mem (mem_sdiff.mpr hx), hs]; rfl
    · have := card_pos.mpr ⟨x, hx.1⟩
      rw [card_insert_of_notMem fun h => hy.2 (mem_of_mem_erase h), card_erase_of_mem hx.1]; omega
    · intro z hz
      have hzY := (mem_inter.mp hz).1
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hx.2 (e ▸ hzY), h1 hz⟩)
    · intro z hz
      obtain ⟨z1, z2⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp z1 with rfl | h
      · exact hy.1
      · exact h2 (mem_sdiff.mpr ⟨mem_of_mem_erase h, z2⟩)

end Last
