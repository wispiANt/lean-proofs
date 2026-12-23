module

public import ArStar.Average
public import ArStar.Near
public import ArStar.Three

@[expose] public section

/-! The bound for `2k+1` points from an inequality for one cyclic order and a few numbers. -/

namespace ArStar

open Finset

/-! Two binomial identities. -/
lemma binA {k : ℕ} (hk : 1 ≤ k) :
    2 * k * (2 * k - 1).choose (k - 1) = (k + 1) * (2 * k).choose (k - 1) := by
  have := Nat.choose_mul_succ_eq (2 * k - 1) (k - 1)
  rw [show 2 * k - 1 + 1 = 2 * k by omega, show 2 * k - (k - 1) = k + 1 by omega] at this
  rw [mul_comm, this, mul_comm]

lemma binB {k : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1) * (2 * k - 2).choose (k - 1) = k * (2 * k - 1).choose (k - 1) := by
  have := Nat.choose_mul_succ_eq (2 * k - 2) (k - 1)
  rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, show 2 * k - 1 - (k - 1) = k by omega] at this
  rw [mul_comm, this, mul_comm]

/-- The Erdős–Ko–Rado bound in the case needed. -/
lemma ekr_card {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF1 : ∀ S ∈ F, S.card = k) (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) {v : Fin (2 * k + 1)}
    (hv : k * F.card ≤ (2 * k + 1) * (F.filter fun S => v ∈ S).card) :
    F.card ≤ (2 * k).choose (k - 1) := by
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have e1 := card_star (by omega) hW hF1 v
  have e2 := card_split (F := F) v
  have h0 := binA (k := k) (by omega)
  have h9 := choose_half (k := k) (by omega)
  generalize (2 * k).choose (k - 1) = B at *
  by_contra hcon
  rcases Nat.lt_or_ge (badAt k F v).card ((2 * k - 1).choose (k - 1)) with h | h
  · obtain ⟨𝒳, ℰ, h1, h2, h3, h4⟩ := away_missing (by omega) hW hF1 hint v
      (δ := (2 * k - 1).choose (k - 1) - (badAt k F v).card) (by omega) (by omega)
    have := kk_linear (α := Fin (2 * k + 1)) (r := k) (t := 2 * k - 1) (by omega) h1 h2 (by omega)
    rw [show 2 * k - 1 - k + 1 = k by omega] at this
    have := Nat.le_of_mul_le_mul_left this (by omega)
    omega
  · generalize (2 * k - 1).choose (k - 1) = C at *
    generalize (badAt k F v).card = β at *
    generalize (F.filter fun S => v ∈ S).card = s at *
    generalize F.card = m at *
    have h1 : (k + 1) * B ≤ 2 * k * β := h0 ▸ Nat.mul_le_mul_left _ h
    have h2 : k * (B + 1) ≤ k * m := Nat.mul_le_mul_left _ (by omega)
    have h3 : (2 * k + 1) * s + (2 * k + 1) * β = (2 * k + 1) * B := by rw [← mul_add, e1]
    nlinarith

/-- Few bad sets at the chosen point are paid for by the deficiency. -/
lemma bad_le {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF1 : ∀ S ∈ F, S.card = k) (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) {v : Fin (2 * k + 1)}
    {b : ℕ} (hb : F.card + b = (2 * k).choose (k - 1))
    (hnr : (badAt k F v).card < (2 * k - 2).choose (k - 1)) : (badAt k F v).card ≤ k * b := by
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have h2 := away_small (by omega) hW hF1 hint v hnr
  have e1 := card_star (by omega) hW hF1 v
  have e2 := card_split (F := F) v
  have e3 : (badAt k F v).card = (away F v).card + b := by omega
  generalize (badAt k F v).card = β at *
  generalize (away F v).card = a at *
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel] at h2
  rw [hj, e3]
  rw [e3] at h2
  nlinarith

lemma sixth_lt {k β : ℕ} (hk : 3 ≤ k) (h : 6 * β < (2 * k).choose (k - 1)) :
    β < (2 * k - 2).choose (k - 1) := by
  have h2 := binA (k := k) (by omega)
  have h3 := binB (k := k) (by omega)
  generalize (2 * k).choose (k - 1) = B at *
  generalize (2 * k - 1).choose (k - 1) = C at *
  generalize (2 * k - 2).choose (k - 1) = D at *
  by_contra hcon
  push Not at hcon
  have h5 : (2 * k - 1) * D ≤ 2 * k * β := Nat.mul_le_mul (by omega) hcon
  have h6 : (k + 1) * (6 * β) < (k + 1) * B := Nat.mul_lt_mul_of_pos_left h (by omega)
  nlinarith

/-- A lower bound for the deficiency of an intersecting family which is far from every star. -/
def FarBound (k : ℕ) (b0 : ℚ) : Prop :=
  ∀ (F : Finset (Finset (Fin (2 * k + 1)))) (v : Fin (2 * k + 1)) (b : ℕ),
    (∀ S ∈ F, S.card = k) → (∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) →
    F.card + b = (2 * k).choose (k - 1) →
    k * F.card ≤ (2 * k + 1) * (F.filter fun S => v ∈ S).card →
    (2 * k).choose (k - 1) ≤ 6 * (badAt k F v).card → b0 ≤ b

set_option maxHeartbeats 800000 in
theorem odd_bound {k : ℕ} (hk : 3 ≤ k) {g Z b0 : ℚ} {lam nu : ℕ → ℕ → ℚ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hlam : ∀ a e, 0 ≤ lam a e) (hnu : ∀ a e, 0 ≤ nu a e) (hP : PerCycle k g lam nu)
    (z : ℕ → ℚ) (hz : ∀ u, 0 ≤ z u)
    (hz1 : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      lam a e * pr k a e ≤ z (2 * k + 1 - a - e))
    (hz2 : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k → nu a e * pr k a (2 * k + 1 - e) ≤ z (e - a))
    (hZ : ∑ u ∈ Icc 1 (2 * k), (2 * k + 1).choose u * z u ≤ Z)
    (hnear : 2 * k * Z ≤ (1 - g) * (2 * k).choose (k - 1)) (hfar : FarBound k b0)
    (hfar1 : Z < (1 - g) * b0 + 1)
    (hfar2 : Z + (2 * k + 1) ≤ (1 - g) * (2 * k - 2).choose (k - 2)) : Bound (2 * k + 1) := by
  classical
  intro f hf
  rw [show 2 * k + 1 - 1 = 2 * k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  obtain ⟨R, hR⟩ := exists_rep f
  set B := (2 * k).choose (k - 1) with hB
  have hBB : (2 * k).choose (k + 1) = B := by
    rw [hB, ← Nat.choose_symm (by omega : k - 1 ≤ 2 * k)]; congr 1; omega
  rw [hBB]
  have hBpos : (0 : ℚ) < B := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ 2 * k)
  set T := (colours f).filter fun i => (R i).card = k with hT
  set L1 := (colours f).filter fun i => (R i).card = 1 with hL1
  set L2 := (colours f).filter fun i => 2 ≤ (R i).card ∧ (R i).card < k with hL2
  have hle : ∀ i ∈ colours f, 1 ≤ (R i).card ∧ (R i).card ≤ k := by
    intro i hi
    have := rep_card_le hf hR hi; have := rep_pos hR hi; rw [hW] at *; omega
  have htot : (colours f).card ≤ T.card + (L1.card + L2.card) := by
    have : colours f ⊆ T ∪ (L1 ∪ L2) := by
      intro i hi
      have := hle i hi
      simp only [hT, hL1, hL2, mem_union, mem_filter]
      have : (R i).card = k ∨ (R i).card = 1 ∨ 2 ≤ (R i).card ∧ (R i).card < k := by omega
      tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  -- the family of top representatives
  set F := T.image R with hFdef
  have mT : ∀ i ∈ T, i ∈ colours f ∧ (R i).card = k := fun i hi => mem_filter.1 hi
  have hFc : F.card = T.card := by
    refine card_image_of_injOn fun i hi j hj h => ?_
    by_contra hij
    exact rep_ne hR (mT i hi).1 (mT j hj).1 hij h
  have hF : ∀ S ∈ F, S.card = k ∧ ∀ E : Finset (Fin (2 * k + 1)), E ≠ ∅ → E ≠ univ →
      f E = f S → k ≤ E.card := by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
    obtain ⟨h1, h2⟩ := mT i hi
    obtain ⟨-, -, h3, h4⟩ := hR i h1
    exact ⟨h2, fun E a b c => h2.symm.le.trans (h4 E a b (c.trans h3))⟩
  have hF1 : ∀ S ∈ F, S.card = k := fun S hS => (hF S hS).1
  have hint : ∀ S ∈ F, ∀ S' ∈ F, ¬ Disjoint S S' := by
    intro S hS S' hS' hd
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hS'
    obtain ⟨h1, h2⟩ := mT i hi
    obtain ⟨h1', h2'⟩ := mT j hj
    have hij : i ≠ j := by
      rintro rfl
      rw [disjoint_self_iff_empty] at hd; rw [hd] at h2; simp at h2; omega
    rcases before_or (R := R) hij with h | h
    · have := disj_size hf hR h1 h1' h hd; rw [hW] at this; omega
    · have := disj_size hf hR h1' h1 h hd.symm; rw [hW] at this; omega
  obtain ⟨v, hv⟩ := exists_degree hW hF1
  have hFB : F.card ≤ B := ekr_card hk hF1 hint hv
  obtain ⟨b, hb⟩ : ∃ b, F.card + b = B := ⟨B - F.card, by omega⟩
  have havg : ∀ I : Finset ℕ, I ⊆ L2 → (I.card : ℚ) + g * T.card ≤ g * B +
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), z D.card := by
    intro I hI
    have := average hf hR (by omega) hg hlam hnu hP I T
      (hI.trans (filter_subset _ _)) (filter_subset _ _) (fun i hi => (mem_filter.1 (hI hi)).2)
      (fun i hi => (mT i hi).2) z hz hz1 hz2
    rwa [hBB] at this
  -- sum over the sizes
  have hsizes : ∀ (I : Finset ℕ) (q : ℚ), 0 ≤ q → (∀ u, 1 ≤ u → u ≤ 2 * k →
      (((powersetCard u (univ : Finset (Fin (2 * k + 1)))).filter fun D => f D ∈ I).card : ℚ) ≤
        q * (2 * k + 1).choose u) →
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), z D.card ≤ q * Z := by
    intro I q hq h
    have hm : ∀ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), D.card ∈ Icc 1 (2 * k) := by
      intro D hD
      obtain ⟨h1, -⟩ := mem_filter.1 hD
      obtain ⟨h2, h3⟩ := mem_proper.1 h1
      have h4 := card_pos.2 (nonempty_iff_ne_empty.2 h2)
      have h5 := card_lt_card (ssubset_univ_iff.2 h3)
      rw [card_univ, hW] at h5
      rw [mem_Icc]; omega
    rw [← sum_fiberwise_of_maps_to hm]
    calc _ ≤ ∑ u ∈ Icc 1 (2 * k), q * ((2 * k + 1).choose u * z u) := by
          refine sum_le_sum fun u hu => ?_
          rw [mem_Icc] at hu
          rw [sum_congr rfl fun D hD => by rw [(mem_filter.1 hD).2], sum_const, nsmul_eq_mul]
          have h1 : ((((proper (Fin (2 * k + 1))).filter fun D => f D ∈ I).filter
              fun D => D.card = u).card : ℚ) ≤ q * (2 * k + 1).choose u := by
            refine le_trans ?_ (h u hu.1 hu.2)
            rw [Nat.cast_le]
            refine card_le_card fun D hD => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hD
            exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h2⟩, (mem_filter.1 h1).2⟩
          calc _ ≤ q * (2 * k + 1).choose u * z u := mul_le_mul_of_nonneg_right h1 (hz u)
            _ = _ := by ring
      _ = q * ∑ u ∈ Icc 1 (2 * k), (2 * k + 1).choose u * z u := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ hq
  have hbq : (T.card : ℚ) = B - b := by
    have : ((T.card + b : ℕ) : ℚ) = B := by rw [← hFc, hb]
    push_cast at this; linarith
  have hg' : 0 ≤ 1 - g := by linarith
  rcases Nat.lt_or_ge (6 * (badAt k F v).card) B with hnr | hfr
  · -- near a star
    obtain ⟨Δ, hΔ1, hΔ2, hΔ3⟩ := near_count hk hf hR v F hF hnr
    set β := (badAt k F v).card with hβ
    have hL1Δ : L1 ⊆ Δ := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      obtain ⟨x, hx⟩ := card_eq_one.1 h2
      have := hΔ2 x
      rwa [← hx, (hR i h1).2.2.1] at this
    set I := L2 \ Δ with hI
    have hcount : (colours f).card ≤ T.card + (cZ (k + 1) + I.card) := by
      have : L1 ∪ L2 ⊆ Δ ∪ I := by
        intro i hi
        rw [mem_union, hI, mem_sdiff]
        rcases mem_union.1 hi with h | h
        · exact Or.inl (hL1Δ h)
        · by_cases h' : i ∈ Δ
          · exact Or.inl h'
          · exact Or.inr ⟨h, h'⟩
      have h1 := (card_le_card this).trans (card_union_le _ _)
      have h2 : Disjoint L1 L2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
      rw [card_union_of_disjoint h2] at h1
      omega
    have hs := hsizes I (2 * β / B) (by positivity) (fun u h1 h2 => by
      have := hΔ3 I (sdiff_subset.trans (filter_subset _ _)) sdiff_disjoint
        (fun i hi => (mem_filter.1 (mem_sdiff.1 hi).1).2.2) u h1 h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
      exact this)
    have ha := havg I sdiff_subset
    -- number of bad sets against b
    have hβb : β ≤ k * b := bad_le hk hF1 hint hb (sixth_lt hk hnr)
    have hβq : (β : ℚ) ≤ k * b := by exact_mod_cast hβb
    have hZ0 : 0 ≤ Z := le_trans (sum_nonneg fun u _ => mul_nonneg (by positivity) (hz u)) hZ
    have h1 : 2 * (β : ℚ) / B * Z ≤ (1 - g) * b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hBpos]
      have h2 := mul_le_mul_of_nonneg_right hβq hZ0
      have h3 := mul_le_mul_of_nonneg_left hnear (by positivity : (0 : ℚ) ≤ b)
      linarith
    have h2 : (I.card : ℚ) ≤ b := by rw [hbq] at ha; linarith
    have h3 : I.card ≤ b := by exact_mod_cast h2
    omega
  · -- far from every star
    have hbb := hfar F v b hF1 hint hb hv hfr
    have hs := hsizes L2 1 zero_le_one (fun u _ _ => by
      rw [one_mul, Nat.cast_le]
      refine (card_filter_le _ _).trans ?_
      rw [card_powersetCard, card_univ, hW])
    have ha := havg L2 Subset.rfl
    rw [one_mul] at hs
    have h2 : (L2.card : ℚ) ≤ g * b + Z := by rw [hbq] at ha; linarith
    -- colours of single points
    have hL1s : ∀ i ∈ L1, ∃ x : Fin (2 * k + 1), f {x} = i := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      obtain ⟨x, hx⟩ := card_eq_one.1 h2
      exact ⟨x, by rw [← hx, (hR i h1).2.2.1]⟩
    rcases Nat.lt_or_ge L1.card 3 with hK | hK
    · have hc2 := two_le_cZ (m := k + 1) (by omega)
      have h4 : (L2.card : ℚ) < b + 1 := by
        have := mul_le_mul_of_nonneg_left hbb hg'
        linarith
      have h5 : L2.card < b + 1 := by exact_mod_cast h4
      omega
    · obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := two_lt_card_iff.1 hK
      obtain ⟨x, rfl⟩ := hL1s i hi
      obtain ⟨y, rfl⟩ := hL1s j hj
      obtain ⟨w, rfl⟩ := hL1s l hl
      have h4 := three_singles hk hW hf hF hint hij hil hjl
      have h5 : ((2 * k - 2).choose (k - 2) : ℚ) ≤ b := by
        have : (2 * k - 2).choose (k - 2) ≤ b := by omega
        exact_mod_cast this
      have h6 : L1.card ≤ 2 * k + 1 := by
        have : L1 ⊆ (univ : Finset (Fin (2 * k + 1))).image fun x => f {x} := by
          intro i hi
          obtain ⟨x, hx⟩ := hL1s i hi
          exact mem_image.2 ⟨x, mem_univ _, hx⟩
        exact (card_le_card this).trans (card_image_le.trans (by rw [card_univ, hW]))
      have h6q : (L1.card : ℚ) ≤ 2 * k + 1 := by exact_mod_cast h6
      have h7 : ((L1.card + L2.card : ℕ) : ℚ) ≤ b := by
        have := mul_le_mul_of_nonneg_left h5 hg'
        push_cast; linarith
      have h8 : L1.card + L2.card ≤ b := by exact_mod_cast h7
      omega

end ArStar
