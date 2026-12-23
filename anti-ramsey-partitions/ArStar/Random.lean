module

public import ArStar.Orbit

@[expose] public section

/-! Counting over random permutations: a dominant colour, and simultaneous good choices. -/

namespace ArStar

open Finset Pointwise

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of permutations that move `S` into a family of sets of size `|S|`. -/
lemma card_perm_mem (𝒳 : Finset (Finset α)) (S : Finset α) (h𝒳 : ∀ T ∈ 𝒳, T.card = S.card) :
    ((Fintype.card α).choose S.card : ℚ) *
      ((univ : Finset (Equiv.Perm α)).filter fun σ => σ • S ∈ 𝒳).card =
      (Fintype.card α).factorial * 𝒳.card := by
  have h := sum_perm_set (fun T : Finset α => if T ∈ 𝒳 then (1 : ℚ) else 0) S
  rw [sum_boole, sum_boole] at h
  have : (powersetCard S.card (univ : Finset α)).filter (fun T => T ∈ 𝒳) = 𝒳 := by
    ext T; rw [mem_filter, mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨⟨subset_univ _, h𝒳 T h⟩, h⟩⟩
  rwa [this] at h

/-- Simultaneous choice: if the exceptional families are small in total, some permutation avoids
all of them. -/
lemma exists_perm_avoid {ι : Type*} (J : Finset ι) (S : ι → Finset α) (𝒳 : ι → Finset (Finset α))
    (h𝒳 : ∀ i ∈ J, ∀ T ∈ 𝒳 i, T.card = (S i).card)
    (h : ∑ i ∈ J, ((𝒳 i).card : ℚ) / (Fintype.card α).choose (S i).card < 1) :
    ∃ σ : Equiv.Perm α, ∀ i ∈ J, σ • S i ∉ 𝒳 i := by
  by_contra hcon
  push Not at hcon
  have hf : (0 : ℚ) < (Fintype.card α).factorial := by positivity
  have h1 : (Fintype.card (Equiv.Perm α) : ℚ) ≤
      ∑ i ∈ J, (((univ : Finset (Equiv.Perm α)).filter fun σ => σ • S i ∈ 𝒳 i).card : ℚ) := by
    have : (univ : Finset (Equiv.Perm α)) ⊆
        J.biUnion fun i => univ.filter fun σ => σ • S i ∈ 𝒳 i := by
      intro σ _
      obtain ⟨i, hi, h⟩ := hcon σ
      exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, h⟩⟩
    have h2 := (card_le_card this).trans card_biUnion_le
    rw [card_univ] at h2
    exact_mod_cast h2
  have h3 : ∀ i ∈ J, (((univ : Finset (Equiv.Perm α)).filter fun σ => σ • S i ∈ 𝒳 i).card : ℚ) =
      (Fintype.card α).factorial * ((𝒳 i).card / (Fintype.card α).choose (S i).card) := by
    intro i hi
    have hc : (0 : ℚ) < (Fintype.card α).choose (S i).card := by
      exact_mod_cast Nat.choose_pos (card_le_univ _)
    rw [← mul_div_assoc, eq_div_iff hc.ne', mul_comm]
    exact card_perm_mem _ _ (h𝒳 i hi)
  rw [sum_congr rfl h3, ← mul_sum, Fintype.card_perm] at h1
  nlinarith

/-- If the colours of the two parts of a random split agree with high probability, then the sets of
size `s` have a dominant colour. -/
lemma dominate {s t : ℕ} (hst : 2 * s + t ≤ Fintype.card α) (g g' : Finset α → ℕ)
    (ℬ : Finset (Finset α)) (hℬ : ∀ E ∈ ℬ, E.card = s + t)
    (h : ∀ A D : Finset α, Disjoint A D → A.card = s → D.card = t → A ∪ D ∉ ℬ → g A = g' D) :
    ∃ A₀ : Finset α, A₀.card = s ∧
      (((powersetCard s (univ : Finset α)).filter fun A => g A ≠ g A₀).card : ℚ) *
        (Fintype.card α).choose (s + t) ≤ 2 * ℬ.card * (Fintype.card α).choose s := by
  set N := Fintype.card α with hN
  set P := powersetCard s (univ : Finset α) with hP
  have mP : ∀ A, A ∈ P ↔ A.card = s := by intro A; simp [hP, mem_powersetCard]
  have hPc : P.card = N.choose s := by rw [hP, card_powersetCard, card_univ]
  have hPpos : (0 : ℚ) < P.card := by
    rw [hPc]; exact_mod_cast Nat.choose_pos (by omega)
  have hf : (0 : ℚ) < N.factorial := by positivity
  set c : ℚ := ((N.choose (s + t) : ℕ) : ℚ) with hc
  -- one pair
  have hpair : ∀ q ∈ P ×ˢ P, c * ∑ σ : Equiv.Perm α, (if g (σ • q.1) ≠ g (σ • q.2) then (1 : ℚ) else 0) ≤
      2 * (N.factorial * ℬ.card) := by
    rintro ⟨A, A'⟩ hq
    rw [mem_product, mP, mP] at hq
    obtain ⟨hA, hA'⟩ := hq
    simp only at hA hA' ⊢
    obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (s := (A ∪ A')ᶜ) (n := t) (by
      rw [card_compl]; have := card_union_le A A'; omega)
    have hAD : Disjoint A D := by
      rw [Finset.disjoint_left]; intro x hx hx'
      have := hD hx'; rw [mem_compl, mem_union] at this; tauto
    have hAD' : Disjoint A' D := by
      rw [Finset.disjoint_left]; intro x hx hx'
      have := hD hx'; rw [mem_compl, mem_union] at this; tauto
    have hc1 : (A ∪ D).card = s + t := by rw [card_union_of_disjoint hAD, hA, hDc]
    have hc2 : (A' ∪ D).card = s + t := by rw [card_union_of_disjoint hAD', hA', hDc]
    have e1 := card_perm_mem ℬ (A ∪ D) (fun T hT => by rw [hc1]; exact hℬ T hT)
    have e2 := card_perm_mem ℬ (A' ∪ D) (fun T hT => by rw [hc2]; exact hℬ T hT)
    rw [hc1] at e1; rw [hc2] at e2
    have hsm : ∀ (σ : Equiv.Perm α) (A E : Finset α), Disjoint A E → Disjoint (σ • A) (σ • E) := by
      intro σ A E h
      rw [Finset.disjoint_left] at h ⊢
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_smul_finset.1 hx
      obtain ⟨z, hz, hz'⟩ := mem_smul_finset.1 hx'
      have : z = y := σ.injective hz'
      subst this; exact h hy hz
    have hpt : ∀ σ : Equiv.Perm α, (if g (σ • A) ≠ g (σ • A') then (1 : ℚ) else 0) ≤
        (if σ • (A ∪ D) ∈ ℬ then 1 else 0) + (if σ • (A' ∪ D) ∈ ℬ then 1 else 0) := by
      intro σ
      by_cases h1 : σ • (A ∪ D) ∈ ℬ
      · rw [ite_eq_left h1]; split_ifs <;> norm_num
      by_cases h2 : σ • (A' ∪ D) ∈ ℬ
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
      have h3 : g (σ • A) = g (σ • A') := by
        rw [smul_finset_union] at h1 h2
        rw [h _ _ (hsm σ A D hAD) (by rw [card_smul_finset, hA]) (by rw [card_smul_finset, hDc]) h1,
          h _ _ (hsm σ A' D hAD') (by rw [card_smul_finset, hA']) (by rw [card_smul_finset, hDc]) h2]
      simp [h3, h1, h2]
    have := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm α))) => hpt σ
    rw [sum_add_distrib, sum_boole (s := univ) (p := fun σ : Equiv.Perm α => σ • (A ∪ D) ∈ ℬ),
      sum_boole (s := univ) (p := fun σ : Equiv.Perm α => σ • (A' ∪ D) ∈ ℬ)] at this
    have hc0 : (0 : ℚ) ≤ c := by positivity
    have := mul_le_mul_of_nonneg_left this hc0
    rw [mul_add, e1, e2] at this
    linarith
  -- all pairs
  have hinv : ∀ σ : Equiv.Perm α, ∑ q ∈ P ×ˢ P, (if g (σ • q.1) ≠ g (σ • q.2) then (1 : ℚ) else 0) =
      ∑ q ∈ P ×ˢ P, (if g q.1 ≠ g q.2 then (1 : ℚ) else 0) := by
    intro σ
    refine sum_nbij' (fun q => σ • q) (fun q => σ⁻¹ • q) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      rw [mem_product, mP, mP] at hq ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, card_smul_finset]; exact hq
    · intro q hq
      rw [mem_product, mP, mP] at hq ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, card_smul_finset]; exact hq
    · intro q _; simp
    · intro q _; simp
    · intro q _; rfl
  have hall := sum_le_sum hpair
  rw [← mul_sum, sum_comm, sum_congr rfl fun σ _ => hinv σ, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_univ, Fintype.card_perm, card_product] at hall
  -- choose the best set
  obtain ⟨A₀, hA₀, hmin⟩ := exists_min_image P (fun A₀ => (P.filter fun A => g A ≠ g A₀).card)
    (card_pos.1 (by exact_mod_cast hPpos))
  refine ⟨A₀, (mP A₀).1 hA₀, ?_⟩
  have h1 : (P.card : ℚ) * (P.filter fun A => g A ≠ g A₀).card ≤
      ∑ q ∈ P ×ˢ P, (if g q.1 ≠ g q.2 then (1 : ℚ) else 0) := by
    rw [sum_product_right, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun A' hA' => ?_
    simp only
    rw [sum_boole]
    exact_mod_cast hmin A' hA'
  have hc0 : (0 : ℚ) ≤ c := by positivity
  set d : ℚ := ((P.filter fun A => g A ≠ g A₀).card : ℚ) with hd
  set s2 := ∑ q ∈ P ×ˢ P, (if g q.1 ≠ g q.2 then (1 : ℚ) else 0) with hs2
  have h2 : (P.card : ℚ) * d * c ≤ P.card * (P.card * (2 * ℬ.card)) := by
    have h3 : N.factorial * (s2 * c) ≤ N.factorial * (P.card * (P.card * (2 * ℬ.card)) : ℚ) := by
      push_cast at hall
      linarith
    have h4 := le_of_mul_le_mul_left h3 hf
    exact (mul_le_mul_of_nonneg_right h1 hc0).trans h4
  rw [← hPc]
  have h5 : (P.card : ℚ) * (d * c) ≤ P.card * (P.card * (2 * ℬ.card)) := by linarith
  have := le_of_mul_le_mul_left h5 hPpos
  linarith

end ArStar
