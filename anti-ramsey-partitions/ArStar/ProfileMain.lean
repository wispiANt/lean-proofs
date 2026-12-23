module

public import ArStar.Profile

@[expose] public section

/-! The counting condition implies the inequality in one cyclic order. -/

namespace ArStar

open Finset

set_option maxHeartbeats 1600000 in
theorem perCycle_of_check {k : ℕ} (hk : 4 ≤ k) {w muT muB : ℕ → ℚ} {g G B : ℚ}
    (hw : ∀ a, 2 ≤ a → a ≤ k → w a = wt k a) (hT : ∀ a, 0 ≤ muT a) (hB : ∀ a, 0 ≤ muB a)
    (hG : G = (2 * k).choose (k - 2)) (hBB : B = (2 * k).choose (k + 1))
    (hc : Check k w muT muB g G B) :
    PerCycle k g (lamP k w muT muB) (lamP k w muT muB) := by
  classical
  intro J A hJ hA hdis hnes
  let c : ℕ → ℕ := fun i => (A i).card
  set Tp := J.filter fun i => c i = k with hTp
  set Bg := J.filter fun i => c i < k ∧ 2 * k + 1 < 3 * c i with hBg
  set Sm := J.filter fun i => 3 * c i ≤ 2 * k + 1 with hSm
  set t := Tp.card with ht
  set b := Bg.card with hb
  have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have mT : ∀ i ∈ Tp, i ∈ J ∧ c i = k := fun i hi => mem_filter.1 hi
  have mB : ∀ i ∈ Bg, i ∈ J ∧ c i < k ∧ 2 * k + 1 < 3 * c i := fun i hi => mem_filter.1 hi
  have mS : ∀ i ∈ Sm, i ∈ J ∧ 3 * c i ≤ 2 * k + 1 := fun i hi => mem_filter.1 hi
  have hJ' : ∀ i ∈ J, IsArc (A i) ∧ 2 ≤ c i ∧ c i ≤ k := hA
  have hdTB : Disjoint Tp Bg := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mT i h1).2; have := (mB i h2).2.1; omega
  set C := Tp ∪ Bg with hC
  have mC : ∀ i ∈ C, i ∈ J ∧ 2 * k + 1 < 3 * c i := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · obtain ⟨h1, h2⟩ := mT i h; exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := mB i h; exact ⟨h1, h3⟩
  have hCc : C.card = t + b := card_union_of_disjoint hdTB
  have hdSC : Disjoint Sm C := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mS i h1).2; have := (mC i h2).2; omega
  have hSCsub : Sm ∪ C ⊆ J := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · exact (mS i h).1
    · exact (mC i h).1
  have hcount : Sm.card + (t + b) ≤ 2 * k := by
    have := card_le_card hSCsub
    rw [card_union_of_disjoint hdSC, hCc] at this
    omega
  -- two arcs that do not cross
  have hnc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → c i ≤ c j → ¬ Crossing A i j →
      2 * c i + c j ≤ 2 * k + 1 ∨ 2 * c i ≤ c j := by
    intro i hi j hj hij hle hn
    have key : ∀ i ∈ J, ∀ j ∈ J, before A i j → (Disjoint (A i) (A j) ∨ A i ⊆ A j) →
        2 * c i + c j ≤ 2 * k + 1 ∨ 2 * c i ≤ c j := by
      intro i hi j hj hb h
      rcases h with h | h
      · exact Or.inl (hdis i hi j hj hb h)
      · exact Or.inr (hnes i hi j hj hb h)
    have hcase : Disjoint (A i) (A j) ∨ A i ⊆ A j ∨ A j ⊆ A i := by
      unfold Crossing at hn; tauto
    rcases before_or (R := A) hij with h | h
    · rcases hcase with h1 | h1 | h1
      · exact key i hi j hj h (Or.inl h1)
      · exact key i hi j hj h (Or.inr h1)
      · have h2 := card_le_card h1
        have h3 : A j = A i := eq_of_subset_of_card_le h1 hle
        exact key i hi j hj h (Or.inr h3.ge)
    · have h4 : c j = c i := by unfold before at h; simp only [c] at *; omega
      rcases hcase with h1 | h1 | h1
      · have := key j hj i hi h (Or.inl h1.symm); rw [h4] at this ⊢; exact this
      · have h3 : A i = A j := eq_of_subset_of_card_le h1 h4.le
        have := key j hj i hi h (Or.inr h3.ge); rw [h4] at this ⊢; exact this
      · have := key j hj i hi h (Or.inr h1); rw [h4] at this ⊢; exact this
  have hCcross : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Crossing A i j := by
    have : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → c i ≤ c j → Crossing A i j := by
      intro i hi j hj hij hle
      by_contra h
      have h1 := hnc i (mC i hi).1 j (mC j hj).1 hij hle h
      have := (mC i hi).2; have := (hJ' j (mC j hj).1).2.2
      omega
    intro i hi j hj hij
    rcases le_total (c i) (c j) with h | h
    · exact this i hi j hj hij h
    · exact (this j hj i hi hij.symm h).symm
  have harc : ∀ S ⊆ J, ∀ j ∈ S, IsArc (A j) ∧ 0 < (A j).card ∧ (A j).card ≤ k := by
    intro S hS j hj
    obtain ⟨h1, h2, h3⟩ := hJ' j (hS hj)
    exact ⟨h1, by simp only [c] at h2; omega, h3⟩
  have hCJ : C ⊆ J := subset_union_right.trans hSCsub
  -- sum over the big ones
  have hbigsum : (t : ℚ) / k + ∑ i ∈ Bg, (1 : ℚ) / c i ≤ 1 := by
    have h := crossing_sum (n := 2 * k + 1) (k := k) (by omega) C A (harc C hCJ) hCcross
    rw [hC, sum_union hdTB] at h
    have h2 : ∑ i ∈ Tp, (1 : ℚ) / (A i).card = t / k := by
      rw [sum_congr rfl fun i hi => by rw [show (A i).card = k from (mT i hi).2], sum_const,
        nsmul_eq_mul, ht]; ring
    rw [h2] at h; exact h
  have hfeas : b * k ≤ (k - t) * (k - 1) ∧ t ≤ k := by
    have h1 : (b : ℚ) * (1 / (k - 1 : ℕ)) ≤ ∑ i ∈ Bg, (1 : ℚ) / c i := by
      rw [hb, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun i hi => ?_
      have h2 := (mB i hi).2.1
      have h3 := (hJ' i (mB i hi).1).2.1
      exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < c i))
        (by exact_mod_cast (by omega : c i ≤ k - 1))
    have hk1 : (0 : ℚ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
    have h2 : (t : ℚ) / k + b * (1 / (k - 1 : ℕ)) ≤ 1 := by linarith
    have h3 : (t : ℚ) * (k - 1 : ℕ) + b * k ≤ k * (k - 1 : ℕ) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_pos hkq hk1).le
      field_simp at this
      linarith
    have h4 : t * (k - 1) + b * k ≤ k * (k - 1) := by exact_mod_cast h3
    have h5 : t ≤ k := by
      by_contra h
      push Not at h
      have : (k + 1) * (k - 1) ≤ t * (k - 1) := Nat.mul_le_mul_right _ h
      have : (k + 1) * (k - 1) = k * (k - 1) + (k - 1) := by ring
      omega
    refine ⟨?_, h5⟩
    rw [Nat.sub_mul]; omega
  -- the check
  obtain ⟨a0, -, hchk⟩ := hc t (mem_range.2 (by omega)) b
    (mem_range.2 (by
      by_contra h
      have h1 : k + 1 ≤ b := by omega
      have h2 : (k + 1) * k ≤ b * k := Nat.mul_le_mul_right _ h1
      have h3 : (k - t) * (k - 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      have := hfeas.1
      have h4 : (k + 1) * k = k * k + k := by ring
      omega)) hfeas.1
  set β := beta k w muT muB a0 t b with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; unfold beta; split_ifs; exacts [le_rfl, le_max_left _ _]
  -- the arcs with size between n/3 and k
  have hBgV : ∑ i ∈ Bg, wt k (c i) ≤ bigV k w G t b := by
    unfold bigV
    refine le_min ?_ ?_
    · calc ∑ i ∈ Bg, wt k (c i) ≤ ∑ i ∈ Bg, G * (1 / c i) := by
            refine sum_le_sum fun i hi => ?_
            rw [hG]
            exact wt_le_big (by have := (hJ' i (mB i hi).1).2.1; omega) (mB i hi).2.1
        _ = G * ∑ i ∈ Bg, (1 : ℚ) / c i := by rw [mul_sum]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (by linarith) ?_
            rw [hG]; positivity
    · rw [hw (k - 1) (by omega) (by omega), hb, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i hi => wt_le_pred (mB i hi).2.1
  -- the partners of a small arc
  let nT : ℕ → ℕ := fun i => (Tp.filter fun e => ¬ Crossing A i e).card
  let nB : ℕ → ℕ := fun i => (Bg.filter fun e => ¬ Crossing A i e).card
  have hSCne : ∀ i ∈ Sm, ∀ e ∈ C, i ≠ e := fun i hi e he h =>
    (Finset.disjoint_left.1 hdSC) hi (h ▸ he)
  have hSCle : ∀ i ∈ Sm, ∀ e ∈ C, c i < c e := by
    intro i hi e he
    have := (mS i hi).2; have := (mC e he).2; omega
  have hnT : ∀ i ∈ Sm, nT i ≤ aT k (c i) t := by
    intro i hi
    unfold aT
    split_ifs with h
    · exact card_le_card (filter_subset _ _)
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro e he
      rw [not_not]
      by_contra hcr
      have heC : e ∈ C := mem_union_left _ he
      have := hnc i (mS i hi).1 e (mC e heC).1 (hSCne i hi e heC) (hSCle i hi e heC).le hcr
      have := (mT e he).2
      omega
  have hnB : ∀ i ∈ Sm, nB i ≤ aB k (c i) b := by
    intro i hi
    unfold aB
    split_ifs with h
    · exact card_le_card (filter_subset _ _)
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro e he
      rw [not_not]
      by_contra hcr
      have heC : e ∈ C := mem_union_right _ he
      have := hnc i (mS i hi).1 e (mC e heC).1 (hSCne i hi e heC) (hSCle i hi e heC).le hcr
      have := (mB e he).2
      omega
  have hncsum : ∀ i ∈ Sm, t + b - (c i - 1) ≤ nT i + nB i := by
    intro i hi
    let X := C.filter fun e => Crossing A i e
    have hiX : i ∉ X := fun h => hSCne i hi i (mem_filter.1 h).1 rfl
    have h1 : (insert i X).card ≤ c i := by
      refine crossing_card (n := 2 * k + 1) (k := k) (by omega) (insert i X) A ?_ ?_
        (mem_insert_self _ _) ?_
      · refine harc _ ?_
        intro e he
        rcases mem_insert.1 he with rfl | h
        · exact (mS _ hi).1
        · exact (mC e (mem_filter.1 h).1).1
      · intro e he e' he' hne
        rcases mem_insert.1 he with rfl | h <;> rcases mem_insert.1 he' with rfl | h'
        · exact absurd rfl hne
        · exact (mem_filter.1 h').2
        · exact (mem_filter.1 h).2.symm
        · exact hCcross e (mem_filter.1 h).1 e' (mem_filter.1 h').1 hne
      · intro e he
        rcases mem_insert.1 he with rfl | h
        · exact le_rfl
        · exact (hSCle i hi e (mem_filter.1 h).1).le
    rw [card_insert_of_notMem hiX] at h1
    have h2 : X.card + (C.filter fun e => ¬ Crossing A i e).card = C.card :=
      card_filter_add_card_filter_not _
    have h3 : (C.filter fun e => ¬ Crossing A i e).card = nT i + nB i := by
      rw [hC, filter_union, card_union_of_disjoint]
      exact (hdTB.mono_left (filter_subset _ _)).mono_right (filter_subset _ _)
    omega
  -- number of small arcs of a given size
  have hcap : ∀ a, 2 ≤ a → (Sm.filter fun i => c i = a).card ≤ cap k a t b := by
    intro a ha
    set Sa := Sm.filter fun i => c i = a with hSa
    rcases Sa.eq_empty_or_nonempty with he | ⟨i0, hi0⟩
    · rw [he]; simp
    obtain ⟨hi0S, hi0a⟩ := mem_filter.1 hi0
    have htot : Sa.card ≤ 2 * k - t - b := by
      have : Sa.card ≤ Sm.card := card_le_card (filter_subset _ _)
      omega
    have f1 := hncsum i0 hi0S
    have f2 := hnT i0 hi0S
    have f3 := hnB i0 hi0S
    rw [hi0a] at f1 f2 f3
    unfold cap
    rw [ite_eq_right (by omega)]
    split_ifs with hz
    · exact htot
    refine le_min htot ?_
    -- the arcs that must be crossed
    let F := (if 2 * a ≤ k + 1 then ∅ else Tp) ∪
      (if 2 * a + (2 * k + 1) / 3 + 1 ≤ 2 * k + 1 ∨ 2 * a < k then ∅ else Bg)
    have hFC : F ⊆ C := by
      refine union_subset_union ?_ ?_ <;> split_ifs <;> simp
    have hFc : F.card = (t - aT k a t) + (b - aB k a b) := by
      rw [card_union_of_disjoint]
      · congr 1
        · unfold aT; split_ifs <;> simp [ht]
        · unfold aB; split_ifs <;> simp [hb]
      · refine (hdTB.mono_left ?_).mono_right ?_ <;> split_ifs <;> simp
    have hFcr : ∀ i ∈ Sa, ∀ e ∈ F, Crossing A i e := by
      intro i hi e he
      obtain ⟨hiS, hia⟩ := mem_filter.1 hi
      by_contra hcr
      have heC := hFC he
      have h1 := hnc i (mS i hiS).1 e (mC e heC).1 (hSCne i hiS e heC) (hSCle i hiS e heC).le hcr
      rw [hia] at h1
      rcases mem_union.1 he with h | h
      · split_ifs at h with h2
        · simp at h
        · have := (mT e h).2; omega
      · split_ifs at h with h2
        · simp at h
        · have := (mB e h).2; omega
    rw [← hFc]
    have hFne : F.Nonempty := by rw [← card_pos, hFc]; omega
    obtain ⟨e0, he0⟩ := hFne
    have he0J := (mC e0 (hFC he0)).1
    obtain ⟨x, y, hxy⟩ := cross_end (hJ' e0 he0J).1 (by have := (hJ' e0 he0J).2.1; simp only [c] at this; omega)
      (by have := (hJ' e0 he0J).2.2; simp only [c] at this; omega)
    have hhalf : ∀ z : Fin (2 * k + 1), (Sa.filter fun i => z ∈ A i).card ≤ a - F.card := by
      intro z
      set S := Sa.filter fun i => z ∈ A i with hS
      rcases S.eq_empty_or_nonempty with he | ⟨i1, hi1⟩
      · rw [he]; simp
      have hSSa : S ⊆ Sa := filter_subset _ _
      have mSa : ∀ i ∈ S, i ∈ Sm ∧ c i = a ∧ z ∈ A i := by
        intro i hi
        obtain ⟨h1, h2⟩ := mem_filter.1 hi
        obtain ⟨h3, h4⟩ := mem_filter.1 h1
        exact ⟨h3, h4, h2⟩
      have hdSF : Disjoint S F := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hSCne i (mSa i h1).1 i (hFC h2) rfl
      have h1 : (S ∪ F).card ≤ (A i1).card := by
        refine crossing_card (n := 2 * k + 1) (k := k) (by omega) (S ∪ F) A ?_ ?_
          (mem_union_left _ hi1) ?_
        · refine harc _ ?_
          intro e he
          rcases mem_union.1 he with h | h
          · exact (mS _ (mSa e h).1).1
          · exact (mC e (hFC h)).1
        · intro e he e' he' hne
          rcases mem_union.1 he with h | h <;> rcases mem_union.1 he' with h' | h'
          · obtain ⟨p1, p2, p3⟩ := mSa e h
            obtain ⟨q1, q2, q3⟩ := mSa e' h'
            by_contra hcr
            have h5 := hnc e (mS e p1).1 e' (mS e' q1).1 hne (by omega) hcr
            have hnd : ¬ Disjoint (A e) (A e') := fun h => (Finset.disjoint_left.1 h) p3 q3
            have key : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ A i ⊆ A j := by
              intro i hi j hj hij hsub
              obtain ⟨a1, a2, -⟩ := mSa i hi
              obtain ⟨b1, b2, -⟩ := mSa j hj
              have heq : A i = A j := eq_of_subset_of_card_le hsub (by
                change c j ≤ c i; omega)
              rcases before_or (R := A) hij with hb | hb
              · have := hnes i (mS i a1).1 j (mS j b1).1 hb hsub
                change 2 * c i ≤ c j at this; omega
              · have := hnes j (mS j b1).1 i (mS i a1).1 hb heq.ge
                change 2 * c j ≤ c i at this; omega
            exact hcr ⟨hnd, key e h e' h' hne, key e' h' e h hne.symm⟩
          · exact hFcr e (hSSa h) e' h'
          · exact (hFcr e' (hSSa h') e h).symm
          · exact hCcross e (hFC h) e' (hFC h') hne
        · intro e he
          rcases mem_union.1 he with h | h
          · change c i1 ≤ c e
            rw [(mSa i1 hi1).2.1, (mSa e h).2.1]
          · exact (hSCle i1 (mSa i1 hi1).1 e (hFC h)).le
      rw [card_union_of_disjoint hdSF, show (A i1).card = a from (mSa i1 hi1).2.1] at h1
      omega
    have hcov : Sa ⊆ (Sa.filter fun i => x ∈ A i) ∪ (Sa.filter fun i => y ∈ A i) := by
      intro i hi
      have h1 := hFcr i hi e0 he0
      have h2 := hJ' i (mS i (mem_filter.1 hi).1).1
      have := hxy (A i) h2.1 (by have := h2.2.2; simp only [c] at this; omega) h1.1 h1.2.1
      rcases this with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hi, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hi, h⟩)
    have h1 := card_le_card hcov
    have h2 := card_union_le (Sa.filter fun i => x ∈ A i) (Sa.filter fun i => y ∈ A i)
    have h3 := hhalf x
    have h4 := hhalf y
    omega
  -- value of the small arcs
  have hval : ∑ i ∈ Sm, wt k (c i) * (1 - (muT (c i) * nT i + muB (c i) * nB i)) ≤
      ∑ a ∈ Icc 2 ((2 * k + 1) / 3), (cap k a t b : ℚ) * max (val k w muT muB a t b - β) 0 +
        β * (2 * k - t - b : ℕ) := by
    have hcS : ∀ i ∈ Sm, c i ∈ Icc 2 ((2 * k + 1) / 3) := by
      intro i hi
      have := (mS i hi).2; have := (hJ' i (mS i hi).1).2.1
      rw [mem_Icc]; omega
    calc _ ≤ ∑ i ∈ Sm, ((val k w muT muB (c i) t b - β) + β) := by
          refine sum_le_sum fun i hi => ?_
          have h1 := pen_le (hT (c i)) (hB (c i)) (hnT i hi) (hnB i hi) (hncsum i hi)
          have h2 := (hJ' i (mS i hi).1).2
          have h3 := wt_pos (k := k) (a := c i) (by omega)
          unfold val
          rw [hw _ h2.1 h2.2, sub_add_cancel]
          exact mul_le_mul_of_nonneg_left (by linarith) h3.le
      _ = ∑ a ∈ Icc 2 ((2 * k + 1) / 3), ((Sm.filter fun i => c i = a).card : ℚ) *
            (val k w muT muB a t b - β) + β * Sm.card := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (Sm.card : ℚ)]
          congr 1
          rw [← sum_fiberwise_of_maps_to hcS]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine add_le_add (sum_le_sum fun a ha => ?_) ?_
          · have h1 : ((Sm.filter fun i => c i = a).card : ℚ) ≤ cap k a t b := by
              exact_mod_cast hcap a (mem_Icc.1 ha).1
            calc _ ≤ ((Sm.filter fun i => c i = a).card : ℚ) * max (val k w muT muB a t b - β) 0 :=
                  mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
          · refine mul_le_mul_of_nonneg_left ?_ hβ0
            exact_mod_cast (by omega : Sm.card ≤ 2 * k - t - b)
  -- the penalties
  have hlam0 : ∀ a e, 2 ≤ a → a ≤ k → 0 ≤ lamP k w muT muB a e := by
    intro a e h1 h2
    unfold lamP
    split_ifs
    · rw [hw a h1 h2]; exact mul_nonneg (wt_pos (by omega)).le (hT a)
    · rw [hw a h1 h2]; exact mul_nonneg (wt_pos (by omega)).le (hB a)
    · exact le_rfl
  have hpen : ∑ i ∈ Sm, wt k (c i) * (muT (c i) * nT i + muB (c i) * nB i) ≤
      ∑ q ∈ (J ×ˢ J).filter (fun q => before A q.1 q.2 ∧ Disjoint (A q.1) (A q.2)),
        lamP k w muT muB (A q.1).card (A q.2).card +
      ∑ q ∈ (J ×ˢ J).filter (fun q => before A q.1 q.2 ∧ A q.1 ⊆ A q.2),
        lamP k w muT muB (A q.1).card (A q.2).card := by
    set Q1 := (J ×ˢ J).filter (fun q => before A q.1 q.2 ∧ Disjoint (A q.1) (A q.2)) with hQ1
    set Q2 := (J ×ˢ J).filter (fun q => before A q.1 q.2 ∧ A q.1 ⊆ A q.2) with hQ2
    have hd12 : Disjoint Q1 Q2 := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [hQ1, hQ2, mem_filter, mem_product] at h1 h2
      have h5 := disjoint_self_iff_empty _ |>.1 (h1.2.2.mono_right h2.2.2)
      have := (hA _ h1.1.1).2.1
      rw [h5] at this; simp at this
    rw [← sum_union hd12]
    have h1 : ∑ i ∈ Sm, wt k (c i) * (muT (c i) * nT i + muB (c i) * nB i) =
        ∑ q ∈ (Sm ×ˢ C).filter (fun q => ¬ Crossing A q.1 q.2),
          lamP k w muT muB (A q.1).card (A q.2).card := by
      rw [sum_filter (fun q : ℕ × ℕ => ¬ Crossing A q.1 q.2), sum_product]
      refine sum_congr rfl fun i hi => ?_
      have h2 := (hJ' i (mS i hi).1).2
      have h3 := (mS i hi).2
      rw [hC, sum_union hdTB, ← sum_filter, ← sum_filter]
      have e1 : ∀ e ∈ Tp.filter (fun e => ¬ Crossing A i e),
          lamP k w muT muB (A i).card (A e).card = wt k (c i) * muT (c i) := by
        intro e he
        have h4 := (mT e (mem_filter.1 he).1).2
        change lamP k w muT muB (c i) (c e) = _
        unfold lamP
        rw [ite_eq_left ⟨h3, by omega⟩, ite_eq_left h4, hw _ h2.1 h2.2]
      have e2 : ∀ e ∈ Bg.filter (fun e => ¬ Crossing A i e),
          lamP k w muT muB (A i).card (A e).card = wt k (c i) * muB (c i) := by
        intro e he
        have h4 := (mB e (mem_filter.1 he).1).2
        change lamP k w muT muB (c i) (c e) = _
        unfold lamP
        rw [ite_eq_left ⟨h3, h4.2⟩, ite_eq_right (by omega), hw _ h2.1 h2.2]
      rw [sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      simp only [nT, nB]
      ring
    rw [h1]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · rintro ⟨i, e⟩ hq
      simp only [mem_filter, mem_product] at hq
      obtain ⟨⟨hi, he⟩, hcr⟩ := hq
      have hlt := hSCle i hi e he
      have hbe : before A i e := Or.inl hlt
      have hns : ¬ A e ⊆ A i := fun h => by
        have := card_le_card h; simp only [c] at hlt; omega
      have hor : Disjoint (A i) (A e) ∨ A i ⊆ A e := by
        unfold Crossing at hcr; tauto
      simp only [hQ1, hQ2, mem_union, mem_filter, mem_product]
      have := (mS i hi).1; have := (mC e he).1
      tauto
    · intro q hq _
      have h1 : q.1 ∈ J := by
        rcases mem_union.1 hq with h | h
        · exact (mem_product.1 (mem_filter.1 h).1).1
        · exact (mem_product.1 (mem_filter.1 h).1).1
      exact hlam0 _ _ (hA _ h1).2.1 (hA _ h1).2.2
  -- conclusion
  have hsplit : ∑ j ∈ J with (A j).card < k, wt k (A j).card =
      ∑ i ∈ Bg, wt k (c i) + ∑ i ∈ Sm, wt k (c i) := by
    have hd : Disjoint Bg Sm := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (mB i h1).2; have := (mS i h2).2; omega
    rw [← sum_union hd]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [hBg, hSm, mem_union, mem_filter]
    change i ∈ J ∧ c i < k ↔ _
    have : 3 * c i ≤ 2 * k + 1 → c i < k := by omega
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge (2 * k + 1) (3 * c i) with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, this h2⟩
  have htopsum : ∑ j ∈ J with (A j).card = k, wt k k = t * (B / k) := by
    rw [sum_const, nsmul_eq_mul, wt_top (by omega), hBB]
  rw [hsplit, htopsum, ← hBB, add_assoc (g * B)]
  have hvs : ∑ i ∈ Sm, wt k (c i) = ∑ i ∈ Sm, wt k (c i) * (1 - (muT (c i) * nT i + muB (c i) * nB i)) +
      ∑ i ∈ Sm, wt k (c i) * (muT (c i) * nT i + muB (c i) * nB i) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have hlast : g * B * (1 - (t : ℚ) / k) = g * B - g * (t * (B / k)) := by ring
  rw [hlast] at hchk
  linarith

end ArStar
