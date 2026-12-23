module

public import ArStar.Contract
public import ArStar.Count
public import ArStar.CZ
public import ArStar.EvenNum

@[expose] public section

/-! The bound for `2m - 1` points implies the bound for `2m` points. -/

namespace ArStar

open Finset

/-- Colouring of the residues given by a function of the size of a set. -/
lemma residues {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℕ) (hs : ∀ s, 1 ≤ s → s < m → g (m - s) = g s)
    (ht : ∀ s t, 1 ≤ s → 1 ≤ t → s + t < m →
      g s = g t ∨ g (s + t) = g s ∨ g (s + t) = g t) :
    ((Icc 1 (m - 1)).image g).card ≤ cZ m := by
  have : NeZero m := ⟨by omega⟩
  let φ : ZMod m → ℕ := fun x => g x.val
  have hv : ∀ x : ZMod m, x ≠ 0 → 1 ≤ x.val ∧ x.val < m := fun x hx =>
    ⟨Nat.one_le_iff_ne_zero.2 (by simpa [ZMod.val_eq_zero] using hx), x.val_lt⟩
  have hfree : ¬ HasRainbowZeroSum φ := by
    refine free_of_triples ?_ ?_
    · intro x hx
      have hn : (-x).val = m - x.val := by
        have : NeZero x := ⟨hx⟩
        exact ZMod.val_neg_of_ne_zero x
      simp only [φ, hn]
      exact hs _ (hv x hx).1 (hv x hx).2
    · intro x y hx hy hxy
      obtain ⟨x1, x2⟩ := hv x hx
      obtain ⟨y1, y2⟩ := hv y hy
      obtain ⟨z1, z2⟩ := hv _ hxy
      simp only [φ]
      have hz : (x + y).val = (x.val + y.val) % m := ZMod.val_add x y
      rcases Nat.lt_or_ge (x.val + y.val) m with h | h
      · rw [hz, Nat.mod_eq_of_lt h]; exact ht _ _ x1 y1 h
      · have hz' : (x + y).val = x.val + y.val - m := by
          rw [hz, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
        have h3 := ht (m - x.val) (m - y.val) (by omega) (by omega) (by omega)
        rw [hs _ x1 x2, hs _ y1 y2] at h3
        have h4 := hs _ z1 z2
        rw [show m - x.val + (m - y.val) = m - (x + y).val by omega, h4] at h3
        exact h3
  refine le_trans ?_ (le_cZ (by omega) hfree)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro i hi
  simp only [coe_image, Set.mem_image, mem_coe, mem_Icc] at hi
  obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := hi
  exact ⟨(s : ZMod m), cast_ne_zero' (by omega) (by omega),
    by simp only [φ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]⟩

set_option maxHeartbeats 1600000 in
theorem even_step {m : ℕ} (hm : 3 ≤ m) (hB : Bound (2 * m - 1)) : Bound (2 * m) := by
  classical
  intro f hf
  by_contra hcon
  have hW : Fintype.card (Fin (2 * m)) = 2 * m := Fintype.card_fin _
  rw [show (2 * m + 1) / 2 = m by omega] at hcon
  set B := (2 * m - 1).choose m with hBdef
  set c := cZ m with hc
  have hN : B + c + 1 ≤ (colours f).card := by omega
  have hc1 : c ≤ m / 2 := cZ_le_half (by omega)
  have hc6 : 6 ≤ m → c ≤ m / 2 - 1 := cZ_le_half_sub
  -- top and low colours
  let isTop : ℕ → Prop := fun i => ∀ S : Finset (Fin (2 * m)), S ≠ ∅ → S ≠ univ → f S = i → S.card = m
  set Top := (colours f).filter isTop with hTop
  set Low := (colours f).filter fun i => ¬ isTop i with hLow
  have hTL : Top.card + Low.card = (colours f).card := card_filter_add_card_filter_not _
  set Mid := powersetCard m (univ : Finset (Fin (2 * m))) with hMid
  have hMidmem : ∀ M, M ∈ Mid ↔ M.card = m := by intro M; simp [hMid, mem_powersetCard]
  have hne0 : ∀ M ∈ Mid, M ≠ ∅ := by
    intro M hM h; rw [hMidmem, h] at hM; simp at hM; omega
  have hne1 : ∀ M ∈ Mid, M ≠ univ := by
    intro M hM h; rw [hMidmem, h, card_univ, hW] at hM; omega
  have hMidc : ∀ M ∈ Mid, Mᶜ ∈ Mid := by
    intro M hM; rw [hMidmem] at hM ⊢; rw [card_compl, hW, hM]; omega
  have hMcol : ∀ M ∈ Mid, f M ∈ colours f := fun M hM => mem_colours.2 ⟨M, hne0 M hM, hne1 M hM, rfl⟩
  have hMidcard : Mid.card = 2 * B := by
    rw [hMid, card_powersetCard, card_univ, hW, hBdef]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ, Nat.add_sub_cancel,
      Nat.succ_eq_add_one, Nat.choose_symm_half]; ring
  set bad := Mid.filter fun M => f M ∈ Low with hbad
  have hbadc : ∀ M ∈ bad, Mᶜ ∈ bad := by
    intro M hM
    rw [hbad, mem_filter] at hM ⊢
    exact ⟨hMidc M hM.1, by rw [hf.compl M (hne0 M hM.1) (hne1 M hM.1)]; exact hM.2⟩
  have hgood : ∀ M ∈ Mid, M ∉ bad → isTop (f M) := by
    intro M hM hMb
    by_contra h
    exact hMb (mem_filter.2 ⟨hM, mem_filter.2 ⟨hMcol M hM, h⟩⟩)
  have h2Top : 2 * Top.card + bad.card ≤ 2 * B := by
    have h1 : 2 * Top.card ≤ (Mid.filter fun M => ¬ f M ∈ Low).card := by
      have hmaps : ∀ M ∈ (Mid.filter fun M => ¬ f M ∈ Low), f M ∈ Top := by
        intro M hM
        rw [mem_filter] at hM
        exact mem_filter.2 ⟨hMcol M hM.1, hgood M hM.1 (by simp [hbad, hM.2])⟩
      rw [card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ ?_
      intro i hi
      obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
      obtain ⟨S, h0, h1, rfl⟩ := mem_colours.1 hi1
      have hS : S ∈ Mid := (hMidmem S).2 (hi2 S h0 h1 rfl)
      have hnl : f S ∉ Low := by simp only [hLow, mem_filter, not_and, not_not]; exact fun _ => hi2
      have hSS : S ≠ Sᶜ := by
        intro h
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h0
        have : x ∈ Sᶜ := h ▸ hx
        exact (mem_compl.1 this) hx
      refine (card_pair hSS).ge.trans (card_le_card ?_)
      intro M hM
      rw [mem_insert, mem_singleton] at hM
      rw [mem_filter, mem_filter]
      rcases hM with rfl | rfl
      · exact ⟨⟨hS, hnl⟩, rfl⟩
      · have := hf.compl S h0 h1
        exact ⟨⟨hMidc S hS, by rw [this]; exact hnl⟩, this⟩
    have h2 : bad.card + (Mid.filter fun M => ¬ f M ∈ Low).card = Mid.card :=
      card_filter_add_card_filter_not _
    rw [hMidcard] at h2
    omega
  obtain ⟨b, hb⟩ : ∃ b, Top.card + b = B := ⟨B - Top.card, by omega⟩
  have hbad2 : bad.card ≤ 2 * b := by omega
  have hK : b + c + 1 ≤ Low.card := by omega
  -- a set of bad `m`-sets not containing a set and its complement has at most `b` members
  have hhalf : ∀ (P : Finset (Fin (2 * m)) → Prop) [DecidablePred P],
      (∀ M ∈ bad, P M → ¬ P Mᶜ) → (bad.filter P).card ≤ b := by
    intro P _ hP
    have := half_card bad hbadc P hP
    omega
  have hsup : ∀ R : Finset (Fin (2 * m)), R ≠ ∅ → (bad.filter fun M => R ⊆ M).card ≤ b := by
    intro R hR
    refine hhalf _ fun M _ h h' => ?_
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hR
    exact (mem_compl.1 (h' hx)) (h hx)
  -- splitting good sets
  have hsplit : ∀ M ∈ Mid, M ∉ bad → ∀ A D, A ≠ ∅ → D ≠ ∅ → Disjoint A D → A ∪ D = M →
      f A = f D := by
    intro M hM hMb A D hA hD hd hu
    have ht := hgood M hM hMb
    have hMc := (hMidmem M).1 hM
    have hcu := card_union_of_disjoint hd
    rw [hu, hMc] at hcu
    have hA' := card_pos.2 (nonempty_iff_ne_empty.2 hA)
    have hD' := card_pos.2 (nonempty_iff_ne_empty.2 hD)
    have hAu : A ≠ univ := by intro h; rw [h, card_univ, hW] at hcu; omega
    have hDu : D ≠ univ := by intro h; rw [h, card_univ, hW] at hcu; omega
    refine hf.split hA hD hd (by rw [hu]; exact hne1 M hM) ?_ ?_
    · rw [hu]; intro h; have := ht A hA hAu h.symm; omega
    · rw [hu]; intro h; have := ht D hD hDu h.symm; omega
  -- constant colour on `a`-sets
  have hconst : ∀ a, 1 ≤ a → a < m → 2 * b < (2 * m - a - 1).choose (m - a) →
      ∀ A A' : Finset (Fin (2 * m)), A.card = a → A'.card = a → f A = f A' := by
    intro a ha ham hnum A A' hA hA'
    refine exchange_const f univ a ?_ A A' (subset_univ _) (subset_univ _) hA hA'
    intro U x x' hU hx hx' hxx _ _
    by_contra hne
    set Z := (insert x' (insert x U))ᶜ with hZ
    have hZc : Z.card = 2 * m - a - 1 := by
      rw [hZ, card_compl, hW, card_insert_of_notMem (by simp [hxx.symm, hx']),
        card_insert_of_notMem hx]; omega
    have hdis : ∀ y, y = x ∨ y = x' → ∀ C ∈ powersetCard (m - a) Z, Disjoint (insert y U) C := by
      intro y hy C hC
      have h1 : Disjoint (insert x' (insert x U)) C :=
        (disjoint_compl_right (a := insert x' (insert x U))).mono_right (mem_powersetCard.1 hC).1
      refine h1.mono_left ?_
      intro z hz
      rw [mem_insert] at hz
      rcases hz with rfl | hz
      · rcases hy with rfl | rfl <;> simp
      · simp [hz]
    have hbnd : ∀ y, y = x ∨ y = x' →
        ((powersetCard (m - a) Z).filter fun C => insert y U ∪ C ∈ bad).card ≤ b := by
      intro y hy
      refine le_trans ?_ (hsup (insert y U) (insert_ne_empty _ _))
      refine card_le_card_of_injOn (fun C => insert y U ∪ C) ?_ ?_
      · intro C hC
        rw [mem_coe, mem_filter] at hC
        rw [mem_coe, mem_filter]
        exact ⟨hC.2, subset_union_left⟩
      · intro C hC C' hC' h
        rw [mem_coe, mem_filter] at hC hC'
        have h' : insert y U ∪ C = insert y U ∪ C' := h
        rw [← union_sdiff_cancel_left (hdis y hy C hC.1), h',
          union_sdiff_cancel_left (hdis y hy C' hC'.1)]
    have hcov : powersetCard (m - a) Z ⊆
        ((powersetCard (m - a) Z).filter fun C => insert x U ∪ C ∈ bad) ∪
        ((powersetCard (m - a) Z).filter fun C => insert x' U ∪ C ∈ bad) := by
      intro C hC
      by_cases hCx : insert x U ∪ C ∈ bad
      · exact mem_union_left _ (mem_filter.2 ⟨hC, hCx⟩)
      by_cases hCx' : insert x' U ∪ C ∈ bad
      · exact mem_union_right _ (mem_filter.2 ⟨hC, hCx'⟩)
      exfalso
      have hCc := (mem_powersetCard.1 hC).2
      have hC0 : C ≠ ∅ := by intro h; rw [h, card_empty] at hCc; omega
      have hM : ∀ y, y = x ∨ y = x' → insert y U ∪ C ∈ Mid := by
        intro y hy
        have hyU : y ∉ U := by rcases hy with rfl | rfl <;> assumption
        rw [hMidmem, card_union_of_disjoint (hdis y hy C hC), card_insert_of_notMem hyU, hCc]
        omega
      have e1 := hsplit _ (hM x (Or.inl rfl)) hCx _ _ (insert_ne_empty _ _) hC0
        (hdis x (Or.inl rfl) C hC) rfl
      have e2 := hsplit _ (hM x' (Or.inr rfl)) hCx' _ _ (insert_ne_empty _ _) hC0
        (hdis x' (Or.inr rfl) C hC) rfl
      exact hne (e1.trans e2.symm)
    have h1 := card_le_card hcov
    have h2 := card_union_le
      ((powersetCard (m - a) Z).filter fun C => insert x U ∪ C ∈ bad)
      ((powersetCard (m - a) Z).filter fun C => insert x' U ∪ C ∈ bad)
    have h3 := hbnd x (Or.inl rfl)
    have h4 := hbnd x' (Or.inr rfl)
    rw [card_powersetCard, hZc] at h1
    omega
  -- averaging over contracted pairs
  have hnp : ∀ S : Finset (Fin (2 * m)), S ≠ ∅ → S ≠ univ →
      (2 * m ^ 2 - 2 * m + 2 * (m - S.card) ^ 2 : ℤ) ≤ npairs f (f S) := by
    intro S h0 h1
    have h := npairs_ge (f := f) h0 h1
    rw [hW] at h
    have p1 := card_pos.2 (nonempty_iff_ne_empty.2 h0)
    have p2 : S.card < 2 * m := by
      have := card_lt_card (ssubset_univ_iff.2 h1)
      rwa [card_univ, hW] at this
    obtain ⟨a, ha⟩ : ∃ a, S.card = a + 1 := ⟨S.card - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, 2 * m = S.card + d + 1 := ⟨2 * m - S.card - 1, by omega⟩
    rw [show 2 * m - S.card = d + 1 by omega, ha, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
    have h' : ((a + 1) * a + (d + 1) * d : ℤ) ≤ npairs f (f S) := by exact_mod_cast h
    have hd' : (d : ℤ) = 2 * m - a - 2 := by
      have : (2 * m : ℤ) = (a + 1 : ℕ) + d + 1 := by rw [← ha]; exact_mod_cast hd
      push_cast at this; linarith
    rw [ha]; push_cast
    rw [hd'] at h'
    nlinarith [h']
  have hex0 : ∀ i ∈ colours f, (0 : ℤ) ≤ npairs f i - (2 * m ^ 2 - 2 * m) := by
    intro i hi
    obtain ⟨S, h0, h1, rfl⟩ := mem_colours.1 hi
    nlinarith [hnp S h0 h1, sq_nonneg ((m : ℤ) - S.card)]
  have hlowS : ∀ i ∈ Low, ∃ S : Finset (Fin (2 * m)), S ≠ ∅ ∧ S ≠ univ ∧ f S = i ∧ S.card < m := by
    intro i hi
    obtain ⟨-, hi2⟩ := mem_filter.1 hi
    simp only [isTop] at hi2
    push Not at hi2
    obtain ⟨S, h0, h1, hS, hne⟩ := hi2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨S, h0.ne_empty, h1, hS, h⟩
    · refine ⟨Sᶜ, fun h => h1 ((compl_eq_empty_iff _).1 h),
        fun h => h0.ne_empty ((compl_eq_univ_iff _).1 h), ?_, ?_⟩
      · rw [hf.compl S h0.ne_empty h1, hS]
      · rw [card_compl, hW]; omega
  have hex1 : ∀ i ∈ Low, (2 : ℤ) ≤ npairs f i - (2 * m ^ 2 - 2 * m) := by
    intro i hi
    obtain ⟨S, h0, h1, rfl, hlt⟩ := hlowS i hi
    have h := hnp S h0 h1
    have : (1 : ℤ) ≤ m - S.card := by have : (S.card : ℤ) < m := by exact_mod_cast hlt
                                      linarith
    nlinarith
  have hsum : ∑ i ∈ colours f, ((npairs f i : ℤ) - (2 * (m : ℤ) ^ 2 - 2 * (m : ℤ))) ≤
      2 * ((c : ℤ) - 1) * (m : ℤ) ^ 2 + 2 * (m : ℤ) := by
    have h1 := sum_npairs_le hB (by rw [hW]; omega) hf
    rw [show 2 * m - 1 + 1 = 2 * m by omega, show 2 * m / 2 = m by omega,
      show 2 * m - 1 - 1 = 2 * m - 2 by omega] at h1
    have h2 : (2 * m - 2).choose m * (2 * m - 1) = B * (m - 1) := by
      have := Nat.choose_mul_succ_eq (2 * m - 2) m
      rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega, show 2 * m - 1 - m = m - 1 by omega] at this
      exact this
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h3 : ∑ i ∈ colours f, npairs f i ≤ 2 * m * (B * (m - 1) + (2 * m - 1) * c) := by
      calc _ ≤ _ := h1
        _ = 2 * m * ((2 * m - 2).choose m * (2 * m - 1) + (2 * m - 1) * c) := by ring
        _ = _ := by rw [h2]
    rw [show m - 1 = n by omega, show 2 * m - 1 = 2 * n + 1 by omega] at h3
    have h4 : (∑ i ∈ colours f, (npairs f i : ℤ)) ≤ 2 * m * (B * n + (2 * n + 1) * c) := by
      exact_mod_cast h3
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have h5 : (B + c + 1 : ℤ) ≤ (colours f).card := by exact_mod_cast hN
    have hmz : (m : ℤ) = n + 1 := by exact_mod_cast hn
    have hpos : (0 : ℤ) ≤ 2 * m ^ 2 - 2 * m := by
      have : (1 : ℤ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 hpos
    rw [hmz] at h4 h6 ⊢
    linarith [h4, h6]
  have hone : ∀ i₁ ∈ Low, ((npairs f i₁ : ℤ) - (2 * m ^ 2 - 2 * m)) + 2 * (Low.card - 1) ≤
      2 * (c - 1) * m ^ 2 + 2 * m := by
    intro i₁ hi
    refine le_trans ?_ hsum
    have hsub : Low ⊆ colours f := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hex0 i hi)
    rw [← add_sum_erase _ _ hi]
    have : ((Low.erase i₁).card • (2 : ℤ)) ≤
        ∑ i ∈ Low.erase i₁, ((npairs f i : ℤ) - (2 * m ^ 2 - 2 * m)) :=
      card_nsmul_le_sum _ _ _ fun i hi => hex1 i (mem_of_mem_erase hi)
    rw [card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub (card_pos.2 ⟨_, hi⟩)] at this
    push_cast at this
    linarith
  -- singletons
  let z₀ : Fin (2 * m) := ⟨0, by omega⟩
  have hz1 : ({z₀} : Finset (Fin (2 * m))) ≠ univ := by
    intro h; have := congrArg card h; rw [card_singleton, card_univ, hW] at this; omega
  have hzlow : f {z₀} ∈ Low := by
    refine mem_filter.2 ⟨mem_colours.2 ⟨_, singleton_ne_empty _, hz1, rfl⟩, ?_⟩
    intro h
    have := h {z₀} (singleton_ne_empty _) hz1 rfl
    rw [card_singleton] at this; omega
  have hKz : (b + c + 1 : ℤ) ≤ Low.card := by exact_mod_cast hK
  have hsing : ∀ A A' : Finset (Fin (2 * m)), A.card = 1 → A'.card = 1 → f A = f A' := by
    refine hconst 1 le_rfl (by omega) (num_one hm hc1 hc6 ?_)
    have h1 := hone _ hzlow
    have h2 := hnp _ (singleton_ne_empty z₀) hz1
    rw [card_singleton] at h2
    push_cast at h2
    nlinarith
  have hb2 : (b : ℤ) ≤ (c - 2) * m ^ 2 + m - c := by
    have h1 := hone _ hzlow
    have h2 : npairs f (f {z₀}) = 2 * m * (2 * m - 1) := by
      have : (univ : Finset (Fin (2 * m))).offDiag.card = 2 * m * (2 * m - 1) := by
        rw [offDiag_card, card_univ, hW, Nat.mul_sub_one]
      rw [← this, npairs]
      congr 1
      refine filter_true_of_mem ?_
      rintro ⟨x, y⟩ -
      obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w ∉ ({x, y} : Finset (Fin (2 * m))) := by
        by_contra h
        push Not at h
        have h1 := card_le_card (fun w _ => h w : univ ⊆ ({x, y} : Finset (Fin (2 * m))))
        have h2 := card_le_two (a := x) (b := y)
        rw [card_univ, hW] at h1; omega
      simp only [mem_insert, mem_singleton, not_or] at hw
      simp only [vis, mem_image, mem_filter, mem_proper]
      refine ⟨{w}, ⟨⟨singleton_ne_empty _, ?_⟩, ?_⟩, hsing _ _ (card_singleton _) (card_singleton _)⟩
      · intro h; have := congrArg card h; rw [card_singleton, card_univ, hW] at this; omega
      · simp [Ne.symm hw.1, Ne.symm hw.2]
    have h3 : (npairs f (f {z₀}) : ℤ) = 2 * m * (2 * m - 1) := by
      rw [h2]; push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)]; ring
    rw [h3] at h1
    nlinarith
  have hcs : ∀ a, 1 ≤ a → 2 * a ≤ m → ∀ A A' : Finset (Fin (2 * m)), A.card = a → A'.card = a →
      f A = f A' := fun a ha h2a =>
    hconst a ha (by omega) (num_half hm hc1 hc6 hb2 ha h2a)
  -- a good set exists
  have hbB : b < B := by
    have h1 := num_half hm hc1 hc6 hb2 le_rfl (by omega : 2 * 1 ≤ m)
    have h2 : (2 * m - 1 - 1).choose (m - 1) ≤ 2 * B := by
      have e : 2 * B = (2 * m).choose m := by rw [← hMidcard, hMid, card_powersetCard, card_univ, hW]
      have h3 : (2 * m - 1 - 1).choose (m - 1) ≤ B := by
        rw [hBdef]
        have := Nat.choose_symm_half (m - 1)
        rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at this
        rw [this]
        exact Nat.choose_le_choose _ (by omega)
      omega
    have h3 : (2 * m - 1 - 1).choose (m - 1) ≤ B := by
      rw [hBdef]
      have := Nat.choose_symm_half (m - 1)
      rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at this
      rw [this]
      exact Nat.choose_le_choose _ (by omega)
    omega
  obtain ⟨M₀, hM₀, hM₀b⟩ : ∃ M ∈ Mid, M ∉ bad := by
    by_contra h
    push Not at h
    have := card_le_card (h : Mid ⊆ bad)
    omega
  have hM₀c := (hMidmem M₀).1 hM₀
  -- the colour of a set of size `a`
  let δ : ℕ → ℕ := fun a => if h : ∃ A ⊆ M₀, A.card = a then f h.choose else 0
  have hδ : ∀ A ⊆ M₀, 1 ≤ A.card → A.card < m → f A = δ A.card := by
    intro A hA h1 h2
    have hex : ∃ A' ⊆ M₀, A'.card = A.card := ⟨A, hA, rfl⟩
    have hs := hex.choose_spec
    have hval : δ A.card = f hex.choose := by simp only [δ]; rw [dif_pos hex]
    rw [hval]
    rcases Nat.lt_or_ge m (2 * A.card) with h | h
    · have hsp : ∀ A' ⊆ M₀, A'.card = A.card → f A' = f (M₀ \ A') := by
        intro A' hA' hc'
        refine hsplit M₀ hM₀ hM₀b _ _ ?_ ?_ disjoint_sdiff (union_sdiff_of_subset hA')
        · intro h; rw [h, card_empty] at hc'; omega
        · intro h; have := card_sdiff_of_subset hA'; rw [h, card_empty] at this; omega
      rw [hsp A hA rfl, hsp _ hs.1 hs.2]
      refine hcs (m - A.card) (by omega) (by omega) _ _ ?_ ?_
      · rw [card_sdiff_of_subset hA, hM₀c]
      · rw [card_sdiff_of_subset hs.1, hM₀c, hs.2]
    · exact hcs A.card h1 (by omega) _ _ rfl hs.2
  have hsubex : ∀ s, s ≤ m → ∃ A ⊆ M₀, A.card = s := fun s hs =>
    exists_subset_card_eq (by omega)
  have hΔ : ((Icc 1 (m - 1)).image δ).card ≤ c := by
    refine residues (by omega) δ ?_ ?_
    · intro s h1 h2
      obtain ⟨A, hA, hAc⟩ := hsubex s h2.le
      have h3 : (M₀ \ A).card = m - s := by rw [card_sdiff_of_subset hA, hM₀c, hAc]
      rw [← h3, ← hδ _ sdiff_subset (by omega) (by omega), ← hAc, ← hδ A hA (by omega) (by omega)]
      refine (hsplit M₀ hM₀ hM₀b _ _ ?_ ?_ disjoint_sdiff (union_sdiff_of_subset hA)).symm
      · intro h; rw [h, card_empty] at hAc; omega
      · intro h; rw [h, card_empty] at h3; omega
    · intro s t h1 h2 hst
      obtain ⟨U, hU, hUc⟩ := hsubex (s + t) hst.le
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (show s ≤ U.card by omega)
      have h3 : (U \ A).card = t := by rw [card_sdiff_of_subset hA, hUc, hAc]; omega
      have e1 := hδ A (hA.trans hU) (by omega) (by omega)
      have e2 := hδ (U \ A) (sdiff_subset.trans hU) (by omega) (by omega)
      have e3 := hδ U hU (by omega) (by omega)
      rw [hAc] at e1; rw [h3] at e2; rw [hUc] at e3
      by_cases h : f A = f (U \ A)
      · left; rw [← e1, ← e2, h]
      · right
        have := hf.tri A (U \ A) (by intro h; rw [h, card_empty] at hAc; omega)
          (by intro h; rw [h, card_empty] at h3; omega) disjoint_sdiff
          (by rw [union_sdiff_of_subset hA]; intro h; rw [h, card_univ, hW] at hUc; omega) h
        rw [union_sdiff_of_subset hA] at this
        rwa [e1, e2, e3] at this
  -- the remaining low colours
  set Rem := Low \ (Icc 1 (m - 1)).image δ with hRem
  have hRemc : b + 1 ≤ Rem.card := by
    have : Low.card - ((Icc 1 (m - 1)).image δ).card ≤ Rem.card := le_card_sdiff _ _
    omega
  have hrep : ∀ i ∈ Rem, ∃ R : Finset (Fin (2 * m)), R ≠ ∅ ∧ R ≠ univ ∧ f R = i ∧ R.card < m ∧
      ∀ S : Finset (Fin (2 * m)), S ≠ ∅ → S ≠ univ → f S = i → R.card ≤ S.card := by
    intro i hi
    obtain ⟨S, h0, h1, hS, hlt⟩ := hlowS i (mem_sdiff.1 hi).1
    obtain ⟨R, hR, hmin⟩ := exists_min_image ((proper (Fin (2 * m))).filter fun S => f S = i) card
      ⟨S, by simp [h0, h1, hS]⟩
    rw [mem_filter, mem_proper] at hR
    have hm2 : ∀ S : Finset (Fin (2 * m)), S ≠ ∅ → S ≠ univ → f S = i → R.card ≤ S.card :=
      fun S a b c => hmin S (by simp [a, b, c])
    exact ⟨R, hR.1.1, hR.1.2, hR.2, (hm2 S h0 h1 hS).trans_lt hlt, hm2⟩
  choose! R hR0 hR1 hRf hRm hRmin using hrep
  have hRpos : ∀ i ∈ Rem, 1 ≤ (R i).card := fun i hi =>
    card_pos.2 (nonempty_iff_ne_empty.2 (hR0 i hi))
  have hRbig : ∀ i ∈ Rem, m < 2 * (R i).card := by
    intro i hi
    by_contra h
    obtain ⟨A, hA, hAc⟩ := hsubex (R i).card (hRm i hi).le
    have h1 := hcs _ (hRpos i hi) (by omega) (R i) A rfl hAc
    rw [hδ A hA (by rw [hAc]; exact hRpos i hi) (by rw [hAc]; exact hRm i hi), hAc, hRf i hi] at h1
    refine (mem_sdiff.1 hi).2 (mem_image.2 ⟨(R i).card, mem_Icc.2 ⟨hRpos i hi, ?_⟩, h1.symm⟩)
    have := hRm i hi; omega
  have hRbad : ∀ i ∈ Rem, ∀ M ∈ Mid, R i ⊆ M → M ∈ bad := by
    intro i hi M hM hsub
    by_contra hMb
    have hMc := (hMidmem M).1 hM
    have hcd := card_sdiff_of_subset hsub
    have h1 := hRm i hi
    have h2 := hRbig i hi
    have h0 : M \ R i ≠ ∅ := by intro h; rw [h, card_empty] at hcd; omega
    have h3 := hsplit M hM hMb _ _ (hR0 i hi) h0 disjoint_sdiff (union_sdiff_of_subset hsub)
    have h4 := hRmin i hi (M \ R i) h0 (by intro h; rw [h, card_univ, hW] at hcd; omega)
      (by rw [← h3, hRf i hi])
    omega
  have hRcount : ∀ i ∈ Rem, (2 * m - (R i).card).choose (m - (R i).card) ≤
      (bad.filter fun M => R i ⊆ M).card := by
    intro i hi
    have h1 := card_supersets_ge (R i) (hRm i hi).le
    rw [hW] at h1
    refine h1.trans (card_le_card ?_)
    intro M hM
    rw [mem_filter] at hM ⊢
    exact ⟨hRbad i hi M hM.1 hM.2, hM.2⟩
  have hR3 : ∀ i ∈ Rem, 2 * m < 3 * (R i).card := by
    intro i hi
    by_contra h
    have h1 := num_third hm hc1 hc6 hb2 (hRbig i hi) (by omega)
    have h2 := hRcount i hi
    have h3 := hsup (R i) (hR0 i hi)
    omega
  have hint : ∀ i ∈ Rem, ∀ j ∈ Rem, i ≠ j → ¬ Disjoint (R i) (R j) := by
    have key : ∀ i ∈ Rem, ∀ j ∈ Rem, i ≠ j → (R i).card ≤ (R j).card → ¬ Disjoint (R i) (R j) := by
      intro i hi j hj hij hle hd
      have hcu := card_union_of_disjoint hd
      have h1 := hRm i hi
      have h2 := hRm j hj
      have h3 := hR3 i hi
      have hu : R i ∪ R j ≠ univ := by
        intro h; rw [h, card_univ, hW] at hcu; omega
      have hu0 : R i ∪ R j ≠ ∅ := fun h => hR0 i hi (union_eq_empty.1 h).1
      have hE0 : (R i ∪ R j)ᶜ ≠ ∅ := fun h => hu ((compl_eq_empty_iff _).1 h)
      have hE1 : (R i ∪ R j)ᶜ ≠ univ := fun h => hu0 ((compl_eq_univ_iff _).1 h)
      have hEc : (R i ∪ R j)ᶜ.card = 2 * m - ((R i).card + (R j).card) := by
        rw [card_compl, hW, hcu]
      have hcol := hf.compl _ hu0 hu
      rcases hf.tri _ _ (hR0 i hi) (hR0 j hj) hd hu (by rw [hRf i hi, hRf j hj]; exact hij) with h | h
      · have := hRmin i hi _ hE0 hE1 (by rw [hcol, h, hRf i hi]); omega
      · have := hRmin j hj _ hE0 hE1 (by rw [hcol, h, hRf j hj]); omega
    intro i hi j hj hij hd
    rcases le_total (R i).card (R j).card with h | h
    · exact key i hi j hj hij h hd
    · exact key j hj i hi hij.symm h hd.symm
  have hanti : ∀ i ∈ Rem, ∀ j ∈ Rem, i ≠ j → ¬ R i ⊆ R j := by
    intro i hi j hj hij hsub
    have h1 := hRm j hj
    have h2 := hRbig i hi
    have h5 := hRpos i hi
    have hcd := card_sdiff_of_subset hsub
    have hle := card_le_card hsub
    have h0 : R j \ R i ≠ ∅ := by
      intro h
      have : R i = R j := subset_antisymm hsub (sdiff_eq_empty_iff_subset.1 h)
      exact hij (by rw [← hRf i hi, ← hRf j hj, this])
    have hD1 : R j \ R i ≠ univ := by intro h; rw [h, card_univ, hW] at hcd; omega
    have hun := union_sdiff_of_subset hsub
    by_cases he : f (R i) = f (R j \ R i)
    · have := hRmin i hi _ h0 hD1 (by rw [← he, hRf i hi]); omega
    · rcases hf.tri _ _ (hR0 i hi) h0 disjoint_sdiff (by rw [hun]; exact hR1 j hj) he with h | h
      · rw [hun, hRf i hi, hRf j hj] at h; exact hij h.symm
      · rw [hun] at h
        have := hRmin j hj _ h0 hD1 (by rw [← h, hRf j hj]); omega
  -- weighted double count
  set bad' := bad.filter fun M => ∃ i ∈ Rem, R i ⊆ M with hbad'
  have hb' : bad'.card ≤ b := by
    refine hhalf _ ?_
    rintro M - ⟨i, hi, hiM⟩ ⟨j, hj, hjM⟩
    have hd : Disjoint (R i) (R j) := (disjoint_compl_right (a := M)).mono hiM hjM
    by_cases hij : i = j
    · subst hij
      exact hR0 i hi (disjoint_self_iff_empty _ |>.1 hd)
    · exact hint i hi j hj hij hd
  let w : ℕ → ℚ := fun i => (((2 * m - (R i).card).choose (m - (R i).card) : ℕ) : ℚ)⁻¹
  have hwpos : ∀ i ∈ Rem, (0 : ℚ) < ((2 * m - (R i).card).choose (m - (R i).card) : ℕ) := by
    intro i hi
    exact_mod_cast Nat.choose_pos (by omega)
  have h1 : (Rem.card : ℚ) ≤ ∑ i ∈ Rem, ∑ M ∈ bad' with R i ⊆ M, w i := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_const, nsmul_eq_mul, Nat.cast_one]
    have hsame : (bad'.filter fun M => R i ⊆ M) = bad.filter fun M => R i ⊆ M := by
      ext M; simp only [hbad', mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, i, hi, h.2⟩, h.2⟩⟩
    rw [hsame]
    have h2 : (((2 * m - (R i).card).choose (m - (R i).card) : ℕ) : ℚ) ≤
        ((bad.filter fun M => R i ⊆ M).card : ℚ) := by exact_mod_cast hRcount i hi
    calc (1 : ℚ) = _ * w i := (mul_inv_cancel₀ (hwpos i hi).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (hwpos i hi).le)
  have h2 : ∑ i ∈ Rem, ∑ M ∈ bad' with R i ⊆ M, w i = ∑ M ∈ bad', ∑ i ∈ Rem with R i ⊆ M, w i := by
    simp only [sum_filter]; exact sum_comm
  have h3 : ∑ M ∈ bad', ∑ i ∈ Rem with R i ⊆ M, w i ≤ ∑ M ∈ bad', (1 : ℚ) := by
    refine sum_le_sum fun M hM => ?_
    have hMc : M.card = m := (hMidmem M).1 (mem_filter.1 (mem_filter.1 hM).1).1
    have hl := lym_in (Rem.filter fun i => R i ⊆ M) R M (fun i hi => (mem_filter.1 hi).2)
      (fun i hi j hj hij => hanti i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij)
    refine le_trans (sum_le_sum fun i hi => ?_) hl
    have hi' := (mem_filter.1 hi).1
    have hlt := hRm i hi'
    refine inv_anti₀ (by rw [hMc]; exact_mod_cast Nat.choose_pos hlt.le) ?_
    rw [hMc, ← Nat.choose_symm hlt.le]
    exact_mod_cast Nat.choose_le_choose _ (by omega)
  rw [sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 : (Rem.card : ℚ) ≤ b := by
    calc (Rem.card : ℚ) ≤ _ := h1
      _ ≤ _ := h2 ▸ h3
      _ ≤ b := by exact_mod_cast hb'
  have h5 : Rem.card ≤ b := by exact_mod_cast h4
  omega

end ArStar
