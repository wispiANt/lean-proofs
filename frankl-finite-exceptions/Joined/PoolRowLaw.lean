module

public import Joined.PoolRowEncoding

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

theorem pool_row_law {M k L : ℕ} (p : Row M → ℝ) (hp : IsFiniteLaw (slice M k) p)
    (hkL : k ≤ L) (hL : L ≤ M) {t R : ℝ} (ht : 4 ≤ t) (hR : R = t^4)
    (hcap : R*k ≤ L) (hlog : 4 ≤ Real.log R) :
    Nonempty (FinitePoolLaw (slice M k) (poolRowPair M k L) (slice M L) Prod.fst
      (fun a b => ((sdiff a b.2).card : ℝ)) p R (8 + max 0 poolTailConstant)) := by
  classical
  let S := slice M k
  let A := (univ : Finset (Fin M → Bool)).filter (fun x => membershipCount x = k)
  let G := poolLevelSlice M k L
  let B := poolRowPair M k L
  let pm (x : Fin M → Bool) : ℝ := if x ∈ A then p (membershipRow x) else 0
  have he (a : Row M) : membershipRow (rowMembership a) = a :=
    (membershipEquiv M).apply_symm_apply a
  have ha (a : Row M) (h : a ∈ S) : rowMembership a ∈ A := by
    simp only [A, mem_filter, mem_univ, true_and]
    rw [← membership_row_card, he]
    exact (mem_powersetCard.mp h).2
  have hpm : IsFiniteLaw (univ : Finset (Fin M → Bool)) pm := by
    refine ⟨fun x _ => ?_, ?_⟩
    · by_cases h : x ∈ A
      · exact (show pm x = _ from ite_eq_left h).symm ▸
          hp.1 _ (mem_powersetCard.mpr ⟨subset_univ _, (membership_row_card x).trans (mem_filter.mp h).2⟩)
      · simp [pm,h]
    · simp only [pm, ← sum_filter]
      simp only [A, mem_filter, mem_univ, true_and]
      rw [← row_slice_sum (k := k) (fun x => p (membershipRow x))]
      simpa only [he] using hp.2
  have hRank (x : Fin M → Bool) (hx : pm x ≠ 0) : membershipCount x = k := by
    by_cases h : x ∈ A
    · exact (mem_filter.mp h).2
    · simp [pm,h] at hx
  have hD : relativeEntropy univ pm (poolUniformPattern M k) = cost S p := by
    have hSa : (S.card : ℝ) = M.choose k := by simp [S,slice,card_powersetCard]
    rw [relativeEntropy, ← sum_filter_add_sum_filter_not (s := univ) (p := fun x => membershipCount x = k)]
    change (∑ x ∈ A, _) + _ = _
    have hzero : (∑ x ∈ univ.filter (fun x => ¬ membershipCount x = k),
        pm x * Real.log (pm x / poolUniformPattern M k x)) = 0 := by
      exact sum_eq_zero fun x hx => by simp [pm, A, (mem_filter.mp hx).2]
    rw [hzero, add_zero, ← row_slice_sum, cost]
    apply sum_congr rfl
    intro a han
    have h := ha a han
    simp [pm,h,he, poolUniformPattern,(mem_filter.mp h).2, hSa, div_inv_eq_mul]
  obtain ⟨w,hw,hr,hx,hq,hmiss,hent⟩ := pool_pattern_coupling pm hpm hRank hkL hL ht hR hcap hlog
  let W (a : Row M) (b : Row M × Row M) := w (assembleOutcome (rowMembership a) (rowsLevel b))
  have hA0 (x : Fin M → Bool) (g : Fin M → PoolLevel) (hx : x ∉ A) :
      w (assembleOutcome x g) = 0 := by
    by_contra hh
    exact hx (mem_filter.mpr ⟨mem_univ _, (hr _ hh).1⟩)
  have hG0 (x : Fin M → Bool) (g : Fin M → PoolLevel) (hg : g ∉ G) :
      w (assembleOutcome x g) = 0 := by
    by_contra hh
    have h := (hr _ hh).2
    exact hg (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hs (a : Row M) : (∑ b ∈ B, W a b) = pm (rowMembership a) := by
    unfold W B
    rw [level_slice_sum (fun g => w (assembleOutcome (rowMembership a) g))]
    change ∑ g ∈ G, w (assembleOutcome (rowMembership a) g) = _
    rw [← hx, pool_original_projection]
    exact sum_subset (subset_univ G) fun g _ hg => hG0 _ _ hg
  have hy (b : Row M × Row M) :
      (∑ a ∈ S, W a b) = ∑ h, if Prod.snd ∘ h = rowsLevel b then w h else 0 := by
    unfold W S
    rw [row_slice_sum (fun x => w (assembleOutcome x (rowsLevel b))), pool_level_projection]
    exact sum_subset (subset_univ A) fun x _ hx => hA0 _ _ hx
  refine ⟨{
    joint := fun z => W z.1 z.2
    law := ⟨fun z _ => hw.1 _ (mem_univ _), ?_⟩
    input := ?_
    pool := ?_
    misses := ?_
    output := ?_
  }⟩
  · rw [sum_product, sum_congr rfl (fun a _ => hs a)]
    exact (sum_congr rfl (fun a ha' => by simp [pm, ha a ha', he])).trans hp.2
  · exact fun a han => (hs a).trans (by simp [pm, ha a han, he])
  · intro Q hQ
    have hQcard : Q.card = L := (mem_powersetCard.mp hQ).2
    have hQn : membershipCount (rowMembership Q) = L := by rw [← membership_row_card, he, hQcard]
    change (∑ a ∈ S, ∑ b ∈ B.filter (fun b => b.1 = Q), W a b) = _
    rw [sum_comm]
    simp_rw [hy]
    have hl : (∑ b ∈ B.filter (fun b => b.1 = Q),
        ∑ h, if Prod.snd ∘ h = rowsLevel b then w h else 0) =
        ∑ h, if poolMembership ∘ h = rowMembership Q then w h else 0 := by
      rw [sum_filter]
      have hdis (b : Row M × Row M) :
          (if b.1 = Q then ∑ h, if Prod.snd ∘ h = rowsLevel b then w h else 0 else 0) =
            ∑ h, if b.1 = Q ∧ Prod.snd ∘ h = rowsLevel b then w h else 0 := by
        by_cases h : b.1 = Q <;> simp [h]
      simp_rw [hdis]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      by_cases hw' : w h = 0
      · simp [hw']
      have hlev := hr h hw'
      have hb : levelRows (Prod.snd ∘ h) ∈ B :=
        (level_rows_mem _).mpr (mem_filter.mpr ⟨mem_univ _,hlev.2⟩)
      have heq (b : Row M × Row M) (hh : b ∈ B) :
          (Prod.snd ∘ h = rowsLevel b) ↔ levelRows (Prod.snd ∘ h) = b := by
        constructor
        · intro h
          rw [h, rows_level_inverse b (mem_filter.mp hh).2]
        · intro h
          rw [← h, level_rows_inverse]
      have hobs : (levelRows (Prod.snd ∘ h)).1 = Q ↔ poolMembership ∘ h = rowMembership Q := by
        have hEquiv := (membershipEquiv M).apply_eq_iff_eq
          (x := poolMembership ∘ h) (y := rowMembership Q)
        change membershipRow (poolMembership ∘ h) = membershipRow (rowMembership Q) ↔ _ at hEquiv
        rwa [he Q] at hEquiv
      simp only [← hobs]
      exact (sum_eq_single_of_mem _ hb (fun b hb' hne => by simp [heq b hb', Ne.symm hne])).trans (by
        simp [level_rows_inverse])
    rw [hl, hq, poolUniformPattern, hQn]
    simp [slice, card_powersetCard]
  · rw [← hD]
    refine le_trans (le_of_eq ?_) hmiss
    rw [← Equiv.sum_comp (outcomeEquiv M), Fintype.sum_prod_type, sum_product]
    change (∑ a ∈ S, ∑ b ∈ B, W a b * ((sdiff a b.2).card : ℝ)) =
      ∑ x, ∑ g, w (assembleOutcome x g) * (membershipCount (isPoolMiss ∘ assembleOutcome x g) : ℝ)
    simp only [outcome_miss_card]
    calc
      _ = ∑ x ∈ A, ∑ g ∈ G, w (assembleOutcome x g) * ((sdiff (membershipRow x) (levelRows g).2).card : ℝ) := by
        rw [← row_slice_sum]
        apply sum_congr rfl
        intro a _
        rw [← level_slice_sum]
        exact sum_congr rfl fun b hb => by rw [he, rows_level_inverse b (mem_filter.mp hb).2]
      _ = _ := by
        apply (sum_subset (subset_univ A) _).trans
        · apply sum_congr rfl
          intro x _
          exact sum_subset (subset_univ G) fun g _ hg => by simp [hG0 x g hg]
        · intro x _ hx
          exact sum_eq_zero fun g _ => by simp [hA0 x g hx]
  · rw [← hD]
    refine le_trans (le_of_eq ?_) hent
    have hzero (g : Fin M → PoolLevel) (hg : g ∉ G) :
        (∑ h, if Prod.snd ∘ h = g then w h else 0) = 0 := by
      rw [pool_level_projection]
      exact sum_eq_zero fun x _ => hG0 x g hg
    rw [relativeEntropy, ← sum_filter_add_sum_filter_not (s := univ)
      (p := fun g => membershipCount (selectedMembership ∘ g) = k ∧ membershipCount (levelIsPool ∘ g) = L)]
    have hsum : (∑ g ∈ univ.filter (fun g : Fin M → PoolLevel => ¬
        (membershipCount (selectedMembership ∘ g) = k ∧ membershipCount (levelIsPool ∘ g) = L)),
        (∑ h, if Prod.snd ∘ h = g then w h else 0) *
        Real.log ((∑ h, if Prod.snd ∘ h = g then w h else 0) /
          (if membershipCount (selectedMembership ∘ g) = k ∧ membershipCount (levelIsPool ∘ g) = L
            then ((M.choose L : ℝ) * L.choose k)⁻¹ else 0))) = 0 := by
      exact sum_eq_zero fun g hg => by simp [hzero g (by simpa [G, poolLevelSlice] using (mem_filter.mp hg).2)]
    rw [hsum, add_zero]
    change _ = ∑ g ∈ G, _
    rw [← level_slice_sum]
    apply sum_congr rfl
    intro b hb
    have hg : rowsLevel b ∈ G := (level_rows_mem _).mp (by rwa [rows_level_inverse b (mem_filter.mp hb).2])
    have hcard : (B.card : ℝ) = (M.choose L : ℝ) * L.choose k := by
      rw [pool_row_pair_card, Nat.cast_mul]
    change (∑ a ∈ S, W a b) * Real.log ((∑ a ∈ S, W a b) * B.card) = _
    rw [hy, hcard, ite_eq_left (mem_filter.mp hg).2, div_inv_eq_mul]

end WindowCompare
