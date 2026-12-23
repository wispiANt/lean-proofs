module

public import ArStar.Odd
public import ArStar.Cascade

@[expose] public section

/-! The data attached to a colouring of `2k+1` points, and finer counts used for small `k`. -/

namespace ArStar

open Finset

/-- Representatives, the family of top representatives, a point of at least average degree. -/
structure Conf (k : ℕ) (f : Finset (Fin (2 * k + 1)) → ℕ) (R : ℕ → Finset (Fin (2 * k + 1)))
    (v : Fin (2 * k + 1)) (b : ℕ) (F : Finset (Finset (Fin (2 * k + 1)))) (T L1 L2 : Finset ℕ) :
    Prop where
  hf : Good f
  hR : IsRep f R
  hF : ∀ S ∈ F, S.card = k ∧ ∀ E : Finset (Fin (2 * k + 1)), E ≠ ∅ → E ≠ univ → f E = f S → k ≤ E.card
  hint : ∀ S ∈ F, ∀ S' ∈ F, ¬ Disjoint S S'
  hb : F.card + b = (2 * k).choose (k - 1)
  hv : k * F.card ≤ (2 * k + 1) * (F.filter fun S => v ∈ S).card
  hFT : ∀ S ∈ F, f S ∈ T
  hTF : T.card = F.card
  hT : ∀ i ∈ T, i ∈ colours f ∧ (R i).card = k
  h1 : ∀ i ∈ L1, i ∈ colours f ∧ (R i).card = 1
  h1' : ∀ x, f {x} ∈ L1
  h2 : ∀ i ∈ L2, i ∈ colours f ∧ 2 ≤ (R i).card ∧ (R i).card < k
  htot : (colours f).card ≤ T.card + (L1.card + L2.card)

theorem bound_of_conf {k : ℕ} (hk : 3 ≤ k)
    (h : ∀ f R v b F T L1 L2, Conf k f R v b F T L1 L2 → L1.card + L2.card ≤ b + cZ (k + 1)) :
    Bound (2 * k + 1) := by
  classical
  intro f hf
  rw [show 2 * k + 1 - 1 = 2 * k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  obtain ⟨R, hR⟩ := exists_rep f
  have hBB : (2 * k).choose (k + 1) = (2 * k).choose (k - 1) := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ 2 * k)]; congr 1; omega
  rw [hBB]
  let T := (colours f).filter fun i => (R i).card = k
  let L1 := (colours f).filter fun i => (R i).card = 1
  let L2 := (colours f).filter fun i => 2 ≤ (R i).card ∧ (R i).card < k
  have hle : ∀ i ∈ colours f, 1 ≤ (R i).card ∧ (R i).card ≤ k := by
    intro i hi
    have := rep_card_le hf hR hi; have := rep_pos hR hi; rw [hW] at *; omega
  have htot : (colours f).card ≤ T.card + (L1.card + L2.card) := by
    have : colours f ⊆ T ∪ (L1 ∪ L2) := by
      intro i hi
      have := hle i hi
      simp only [T, L1, L2, mem_union, mem_filter]
      have : (R i).card = k ∨ (R i).card = 1 ∨ 2 ≤ (R i).card ∧ (R i).card < k := by omega
      tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  let F := T.image R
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
  have hFB := ekr_card hk hF1 hint hv
  have := h f R v ((2 * k).choose (k - 1) - F.card) F T L1 L2
    { hf := hf, hR := hR, hF := hF, hint := hint, hb := by omega, hv := hv
      hFT := by
        intro S hS
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
        rw [(hR i (mT i hi).1).2.2.1]; exact hi
      hTF := hFc.symm, hT := mT
      h1 := fun i hi => mem_filter.1 hi
      h1' := by
        intro x
        have hx : f {x} ∈ colours f := mem_colours.2 ⟨{x}, singleton_ne_empty x, fun h => by
          have := congrArg card h; rw [card_singleton, card_univ, hW] at this; omega, rfl⟩
        refine mem_filter.2 ⟨hx, ?_⟩
        have h1 := (hR _ hx).2.2.2 {x} (singleton_ne_empty x) (fun h => by
          have := congrArg card h; rw [card_singleton, card_univ, hW] at this; omega) rfl
        have := (hle _ hx).1
        rw [card_singleton] at h1; omega
      h2 := fun i hi => mem_filter.1 hi
      htot := htot }
  omega

section
variable {k : ℕ} {f : Finset (Fin (2 * k + 1)) → ℕ} {R : ℕ → Finset (Fin (2 * k + 1))}
  {v : Fin (2 * k + 1)} {b : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))} {T L1 L2 : Finset ℕ}

/-- Averaging, in terms of the deficiency. -/
theorem Conf.avg (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {tot : ℕ} {g : ℚ} {lam nu : ℕ → ℕ → ℚ} {c : ℕ → ℚ}
    (hg : 0 ≤ g) (hlam : ∀ a e, 0 ≤ lam a e) (hnu : ∀ a e, 0 ≤ nu a e)
    (hP : PerCycleW tot k g c lam nu) (hc : ∀ a, 0 ≤ c a) (htot : 2 * k ≤ tot + L1.card ∨ 2 * k ≤ tot + 2 ∧ L1.card ≤ 1)
    (z : ℕ → ℕ → ℚ) (hz : ∀ u a, 0 ≤ z u a) (hcr : ∀ a, 2 ≤ a → a < k → 1 ≤ c a + z a a)
    (hz1 : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      lam a e * pr k a e ≤ z (2 * k + 1 - a - e) a ∧
      (e < k → lam a e * pr k a e ≤ z (2 * k + 1 - a - e) e))
    (hz2 : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k → nu a e * pr k a (2 * k + 1 - e) ≤ z (e - a) a)
    (I : Finset ℕ) (hI : I ⊆ L2) :
    (I.card : ℚ) ≤ g * b +
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), z D.card (R (f D)).card := by
  classical
  have h := average_w C.hf C.hR (by omega) hg hlam hnu hc hP I T L1
    (fun i hi => (C.h2 i (hI hi)).1) (fun i hi => (C.hT i hi).1) (fun i hi => (C.h1 i hi).1)
    (fun i hi => (C.h1 i hi).2)
    (htot.imp id fun h => ⟨h.1, f {⟨0, by omega⟩}, fun x => card_le_one.1 h.2 _ (C.h1' x) _ (C.h1' _)⟩) (fun i hi => (C.h2 i (hI hi)).2) (fun i hi => (C.hT i hi).2)
    z hz hz1 hz2
  have hBB : (2 * k).choose (k + 1) = (2 * k).choose (k - 1) := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ 2 * k)]; congr 1; omega
  rw [hBB, C.hTF, ← C.hb] at h
  push_cast at h
  have hR1 : ∀ i ∈ I, f (R i) = i ∧ R i ∈ proper (Fin (2 * k + 1)) := by
    intro i hi
    obtain ⟨a1, a2, a3, -⟩ := C.hR i (C.h2 i (hI hi)).1
    exact ⟨a3, mem_proper.2 ⟨a1, a2⟩⟩
  have hinj : Set.InjOn R (I : Set ℕ) := fun i hi j hj h => by
    rw [← (hR1 i hi).1, h, (hR1 j hj).1]
  have h1 : (I.card : ℚ) ≤ ∑ i ∈ I, c (R i).card + ∑ i ∈ I, z (R i).card (R i).card := by
    rw [← sum_add_distrib, ← nsmul_one, ← sum_const]
    exact sum_le_sum fun i hi => hcr _ (C.h2 i (hI hi)).2.1 (C.h2 i (hI hi)).2.2
  have h2 : ∑ i ∈ I, z (R i).card (R i).card =
      ∑ D ∈ I.image R, z D.card (R (f D)).card := by
    rw [sum_image hinj]
    exact sum_congr rfl fun i hi => by rw [(hR1 i hi).1]
  have h3 : ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I ∧ D ≠ R (f D)),
      z D.card (R (f D)).card + ∑ D ∈ I.image R, z D.card (R (f D)).card ≤
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), z D.card (R (f D)).card := by
    rw [← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hz _ _
      intro D hD
      rcases mem_union.1 hD with hD | hD
      · rw [mem_filter] at hD ⊢; exact ⟨hD.1, hD.2.1⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hD
        rw [mem_filter, (hR1 i hi).1]; exact ⟨(hR1 i hi).2, hi⟩
    · rw [Finset.disjoint_left]
      intro D hD hD'
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hD'
      exact (mem_filter.1 hD).2.2 (by rw [(hR1 i hi).1])
  linarith

lemma sum_by_size (I : Finset ℕ) (z : ℕ → ℕ → ℚ) (y : ℕ → ℚ)
    (h : ∀ u, 1 ≤ u → u ≤ 2 * k →
      ∑ D ∈ (powersetCard u (univ : Finset (Fin (2 * k + 1)))).filter (fun D => f D ∈ I),
        z u (R (f D)).card ≤ y u) :
    ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), z D.card (R (f D)).card ≤
      ∑ u ∈ Icc 1 (2 * k), y u := by
  have hm : ∀ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), D.card ∈ Icc 1 (2 * k) := by
    intro D hD
    obtain ⟨h1, -⟩ := mem_filter.1 hD
    obtain ⟨h2, h3⟩ := mem_proper.1 h1
    have h4 := card_pos.2 (nonempty_iff_ne_empty.2 h2)
    have h5 := card_lt_card (ssubset_univ_iff.2 h3)
    rw [card_univ, Fintype.card_fin] at h5
    rw [mem_Icc]; omega
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun u hu => ?_
  rw [mem_Icc] at hu
  refine le_trans (le_of_eq ?_) (h u hu.1 hu.2)
  refine sum_congr ?_ fun D hD => ?_
  · ext D
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_proper]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨⟨?_, ?_⟩, h2⟩, h1⟩
      · rintro rfl; simp at h1; omega
      · rintro rfl; rw [card_univ, Fintype.card_fin] at h1; omega
  · rw [(mem_powersetCard.1 (mem_filter.1 hD).1).2]

/-- Lower bounds for the iterated shadows. -/
def shd (k N : ℕ) : ℕ → ℕ
  | 0 => N
  | j + 1 => ksh (2 * k + 1) (k - j) (shd k N j)

/-- Lower bounds for the number of sets of size `u` whose colour is restricted. -/
def shl (k N u : ℕ) : ℕ :=
  if u < k then shd k N (k - u) else if u ≤ k + 1 then N + ksh (2 * k + 1) (k + 1) N
  else shd k N (u - k - 1)

lemma shd_le {F : Finset (Finset (Fin (2 * k + 1)))} (hF : ∀ S ∈ F, S.card = k) {N : ℕ}
    (hN : N ≤ F.card) : ∀ j, j ≤ k → shd k N j ≤
      ((powersetCard (k - j) (univ : Finset (Fin (2 * k + 1)))).filter fun D => ∃ S ∈ F, D ⊆ S).card := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine hN.trans (card_le_card fun S hS => ?_)
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hF S hS⟩, S, hS, Subset.rfl⟩
  | succ j ih =>
    intro hj
    refine ksh_le (n := 2 * k + 1) (by omega) (k - j) (shd k N j) (Fin (2 * k + 1)) (Fintype.card_fin _)
      _ _ (fun A hA => (mem_powersetCard.1 (mem_filter.1 hA).1).2) ?_ (ih (by omega))
    intro A hA x hx
    obtain ⟨h1, S, hS, h2⟩ := mem_filter.1 hA
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, S, hS, (erase_subset _ _).trans h2⟩
    rw [card_erase_of_mem hx, (mem_powersetCard.1 h1).2]; omega

theorem Conf.excluded (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {N : ℕ} (hN : N ≤ F.card) {u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2 * k) :
    ∃ Ex ⊆ powersetCard u (univ : Finset (Fin (2 * k + 1))), shl k N u ≤ Ex.card ∧
      ∀ D ∈ Ex, f D ∈ L2 → (R (f D)).card + min u (2 * k + 1 - u) ≤ k := by
  classical
  have hF1 : ∀ S ∈ F, S.card = k := fun S hS => (C.hF S hS).1
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have hne0 : ∀ D : Finset (Fin (2 * k + 1)), 1 ≤ D.card → D ≠ ∅ := by
    rintro D h rfl; simp at h
  have hneu : ∀ D : Finset (Fin (2 * k + 1)), D.card ≤ 2 * k → D ≠ univ := by
    rintro D h rfl; rw [card_univ, hW] at h; omega
  have hT1 : ∀ i ∈ T, i ∉ L1 ∧ i ∉ L2 := by
    intro i hi
    have := (C.hT i hi).2
    exact ⟨fun h => by have := (C.h1 i h).2; omega, fun h => by have := (C.h2 i h).2; omega⟩
  -- complements
  have hflip : ∀ (w : ℕ) (Ex : Finset (Finset (Fin (2 * k + 1)))), 1 ≤ w → w ≤ 2 * k →
      Ex ⊆ powersetCard w univ → (∀ D ∈ Ex, f D ∈ L2 → (R (f D)).card + min w (2 * k + 1 - w) ≤ k) →
      (Ex.image compl) ⊆ powersetCard (2 * k + 1 - w) univ ∧ (Ex.image compl).card = Ex.card ∧
      ∀ D ∈ Ex.image compl, f D ∈ L2 →
        (R (f D)).card + min (2 * k + 1 - w) (2 * k + 1 - (2 * k + 1 - w)) ≤ k := by
    intro w Ex hw1 hw2 h1 h2
    refine ⟨?_, card_image_of_injective _ compl_injective, ?_⟩
    · intro D hD
      obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
      refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
      rw [card_compl, hW, (mem_powersetCard.1 (h1 hE)).2]
    · intro D hD
      obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
      have hc := (mem_powersetCard.1 (h1 hE)).2
      rw [C.hf.compl E (hne0 E (by omega)) (hneu E (by omega))]
      intro h
      have := h2 E hE h; omega
  -- small sets
  have hsmall : ∀ w, 1 ≤ w → w < k → ∃ Ex ⊆ powersetCard w (univ : Finset (Fin (2 * k + 1))),
      shd k N (k - w) ≤ Ex.card ∧
      ∀ D ∈ Ex, f D ∈ L2 → (R (f D)).card + min w (2 * k + 1 - w) ≤ k := by
    intro w hw1 hw2
    have h := shd_le hF1 hN (k - w) (by omega)
    rw [show k - (k - w) = w by omega] at h
    refine ⟨_, filter_subset _ _, h, ?_⟩
    intro D hD hD2
    obtain ⟨h1, S, hS, h2⟩ := mem_filter.1 hD
    have hc := (mem_powersetCard.1 h1).2
    have hSc := hF1 S hS
    have h3 : (S \ D).card = k - w := by rw [card_sdiff_of_subset h2]; omega
    have hu : D ∪ S \ D = S := union_sdiff_of_subset h2
    have hs := (C.hF S hS).2
    have h4 : f D = f (S \ D) := by
      refine C.hf.split (hne0 D (by omega)) (hne0 _ (by omega)) disjoint_sdiff (by rw [hu]; exact hneu S (by omega))
        ?_ ?_
      · rw [hu]; intro h
        have := hs D (hne0 D (by omega)) (hneu D (by omega)) h.symm; omega
      · rw [hu]; intro h
        have := hs _ (hne0 (S \ D) (by omega)) (hneu _ (by omega)) h.symm; omega
    have h5 := (C.hR _ (C.h2 _ hD2).1).2.2.2 (S \ D) (hne0 _ (by omega)) (hneu _ (by omega)) h4.symm
    omega
  -- sets of size k
  have hmid : ∃ Ex ⊆ powersetCard k (univ : Finset (Fin (2 * k + 1))),
      N + ksh (2 * k + 1) (k + 1) N ≤ Ex.card ∧
      ∀ D ∈ Ex, f D ∈ L2 → (R (f D)).card + min k (2 * k + 1 - k) ≤ k := by
    let nd := (powersetCard k (univ : Finset (Fin (2 * k + 1)))).filter fun D => ∃ S ∈ F, Disjoint D S
    have h1 : ksh (2 * k + 1) (k + 1) N ≤ nd.card := by
      refine ksh_le (n := 2 * k + 1) (by omega) (k + 1) N (Fin (2 * k + 1)) hW (F.image compl) nd ?_ ?_
        (by rw [card_image_of_injective _ compl_injective]; exact hN)
      · intro A hA
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hA
        rw [card_compl, hW, hF1 S hS]; omega
      · intro A hA x hx
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hA
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, S, hS, ?_⟩
        · rw [card_erase_of_mem hx, card_compl, hW, hF1 S hS]; omega
        · exact disjoint_compl_left.mono_left (erase_subset _ _)
    have h2 : Disjoint F nd := by
      rw [Finset.disjoint_left]; intro S hS h
      obtain ⟨-, S', hS', h3⟩ := mem_filter.1 h
      exact C.hint S hS S' hS' h3
    refine ⟨F ∪ nd, ?_, by rw [card_union_of_disjoint h2]; omega, ?_⟩
    · intro D hD
      rcases mem_union.1 hD with h | h
      · exact mem_powersetCard.2 ⟨subset_univ _, hF1 D h⟩
      · exact (mem_filter.1 h).1
    · intro D hD hD2
      exfalso
      rcases mem_union.1 hD with h | h
      · exact (hT1 _ (C.hFT D h)).2 hD2
      · obtain ⟨h3, S, hS, h4⟩ := mem_filter.1 h
        have hc := (mem_powersetCard.1 h3).2
        have hSc := hF1 S hS
        have h5 : (D ∪ S)ᶜ.card = 1 := by rw [card_compl, card_union_of_disjoint h4, hW]; omega
        obtain ⟨x, hx⟩ := card_eq_one.1 h5
        have hx' : x ∉ D ∪ S := by rw [← mem_compl, hx]; simp
        rw [mem_union] at hx'
        have h6 : D ∪ {x} = Sᶜ := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            rw [mem_compl]
            rcases mem_union.1 hy with hy | hy
            · exact Finset.disjoint_left.1 h4 hy
            · rw [mem_singleton] at hy; subst hy; tauto
          · rw [card_compl, hW, hSc, card_union_of_disjoint (disjoint_singleton_right.2 (by tauto)), hc,
              card_singleton]; omega
        have h7 : f D ≠ f {x} := by
          intro h
          have a1 := (C.h1 _ (C.h1' x)).2
          have a2 := (C.h2 _ hD2).2.1
          rw [h] at a2; omega
        have h8 := C.hf.tri D {x} (hne0 D (by omega)) (singleton_ne_empty x)
          (disjoint_singleton_right.2 (by tauto))
          (by rw [h6]; exact hneu _ (by rw [card_compl, hW]; omega)) h7
        rw [h6, C.hf.compl S (hne0 S (by omega)) (hneu S (by omega))] at h8
        have h9 := hT1 _ (C.hFT S hS)
        rcases h8 with h8 | h8
        · rw [h8] at h9; exact h9.2 hD2
        · rw [h8] at h9; exact h9.1 (C.h1' x)
  unfold shl
  split_ifs with c1 c2
  · exact hsmall u hu1 c1
  · rcases Nat.lt_or_ge k u with h | h
    · obtain rfl : u = k + 1 := by omega
      obtain ⟨Ex, a1, a2, a3⟩ := hmid
      obtain ⟨b1, b2, b3⟩ := hflip k Ex (by omega) (by omega) a1 a3
      rw [show 2 * k + 1 - k = k + 1 by omega] at b1 b3
      exact ⟨_, b1, by rw [b2]; exact a2, b3⟩
    · obtain rfl : u = k := by omega
      exact hmid
  · obtain ⟨Ex, a1, a2, a3⟩ := hsmall (2 * k + 1 - u) (by omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := hflip _ Ex (by omega) (by omega) a1 a3
    rw [show 2 * k + 1 - (2 * k + 1 - u) = u by omega] at b1 b3
    rw [show k - (2 * k + 1 - u) = u - k - 1 by omega] at a2
    exact ⟨_, b1, by rw [b2]; exact a2, b3⟩

/-- Cost of a set of size `u` for a colour whose smallest sets have size `a`. -/
def zz (k : ℕ) (z0 z1 : ℕ → ℚ) (u a : ℕ) : ℚ := if a + min u (2 * k + 1 - u) ≤ k then z1 u else z0 u

theorem Conf.far_low (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {tot : ℕ} {g : ℚ} {lam nu : ℕ → ℕ → ℚ} {c : ℕ → ℚ}
    (hg : 0 ≤ g) (hlam : ∀ a e, 0 ≤ lam a e) (hnu : ∀ a e, 0 ≤ nu a e)
    (hP : PerCycleW tot k g c lam nu) (hc : ∀ a, 0 ≤ c a) (htot : 2 * k ≤ tot + L1.card ∨ 2 * k ≤ tot + 2 ∧ L1.card ≤ 1)
    (z0 z1 : ℕ → ℚ) (h1 : ∀ u, 0 ≤ z1 u) (h0 : ∀ u, z1 u ≤ z0 u)
    (hcr : ∀ a, 2 ≤ a → a < k → 1 ≤ c a + zz k z0 z1 a a)
    (hz1 : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      lam a e * pr k a e ≤ zz k z0 z1 (2 * k + 1 - a - e) a ∧
      (e < k → lam a e * pr k a e ≤ zz k z0 z1 (2 * k + 1 - a - e) e))
    (hz2 : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k → nu a e * pr k a (2 * k + 1 - e) ≤ zz k z0 z1 (e - a) a)
    {N : ℕ} (hN : N ≤ F.card) :
    (L2.card : ℚ) ≤ g * b + ∑ u ∈ Icc 1 (2 * k),
      (z0 u * (2 * k + 1).choose u - (z0 u - z1 u) * shl k N u) := by
  classical
  have hz : ∀ u a, 0 ≤ zz k z0 z1 u a := by
    intro u a; unfold zz; split_ifs
    · exact h1 u
    · exact (h1 u).trans (h0 u)
  refine (C.avg hk hg hlam hnu hP hc htot (zz k z0 z1) hz hcr hz1 hz2 L2 Subset.rfl).trans ?_
  refine add_le_add le_rfl (sum_by_size L2 (zz k z0 z1) _ fun u hu1 hu2 => ?_)
  obtain ⟨Ex, a1, a2, a3⟩ := C.excluded hk hN hu1 hu2
  have hs : ∑ D ∈ (powersetCard u (univ : Finset (Fin (2 * k + 1)))).filter (fun D => f D ∈ L2),
      zz k z0 z1 u (R (f D)).card ≤
      ∑ D ∈ powersetCard u (univ : Finset (Fin (2 * k + 1))), (z0 u - if D ∈ Ex then z0 u - z1 u else 0) := by
    refine (sum_le_sum fun D hD => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ => ?_)
    · have h2 := (mem_filter.1 hD).2
      by_cases hE : D ∈ Ex
      · unfold zz
        rw [ite_eq_left (a3 D hE h2), ite_eq_left hE]; linarith
      · rw [ite_eq_right hE]
        unfold zz; split_ifs
        · linarith [h0 u]
        · linarith
    · have := h0 u; have := h1 u
      split_ifs <;> linarith
  refine hs.trans ?_
  rw [sum_sub_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_eq_right.2 a1]
  have h3 : (shl k N u : ℚ) ≤ Ex.card := by exact_mod_cast a2
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 (h0 u))
  linarith

/-- The count near a star. -/
theorem Conf.near_low (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {tot : ℕ} {g : ℚ} {lam nu : ℕ → ℕ → ℚ} {c : ℕ → ℚ}
    (hg : 0 ≤ g) (hlam : ∀ a e, 0 ≤ lam a e) (hnu : ∀ a e, 0 ≤ nu a e)
    (hP : PerCycleW tot k g c lam nu) (hc : ∀ a, 0 ≤ c a) (htot : 2 * k ≤ tot + L1.card ∨ 2 * k ≤ tot + 2 ∧ L1.card ≤ 1)
    (z : ℕ → ℚ) (hz : ∀ u, 0 ≤ z u) (hcr : ∀ a, 2 ≤ a → a < k → 1 ≤ c a + z a)
    (hz1 : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      lam a e * pr k a e ≤ z (2 * k + 1 - a - e))
    (hz2 : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k → nu a e * pr k a (2 * k + 1 - e) ≤ z (e - a))
    (hnr : 6 * (badAt k F v).card < (2 * k).choose (k - 1)) :
    ∃ m : ℕ, L1.card + L2.card ≤ cZ (k + 1) + m ∧ (m : ℚ) ≤ g * b +
      2 * (badAt k F v).card / (2 * k).choose (k - 1) *
        ∑ u ∈ Icc 1 (2 * k), (2 * k + 1).choose u * z u := by
  classical
  obtain ⟨Δ, hΔ1, hΔ2, hΔ3⟩ := near_count hk C.hf C.hR v F C.hF hnr
  have hBpos : (0 : ℚ) < (2 * k).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ 2 * k)
  have hL1Δ : L1 ⊆ Δ := by
    intro i hi
    obtain ⟨h1, h2⟩ := C.h1 i hi
    obtain ⟨x, hx⟩ := card_eq_one.1 h2
    have := hΔ2 x
    rwa [← hx, (C.hR i h1).2.2.1] at this
  refine ⟨(L2 \ Δ).card, ?_, ?_⟩
  · have : L1 ∪ L2 ⊆ Δ ∪ (L2 \ Δ) := by
      intro i hi
      rw [mem_union, mem_sdiff]
      rcases mem_union.1 hi with h | h
      · exact Or.inl (hL1Δ h)
      · by_cases h' : i ∈ Δ
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    have h1 := (card_le_card this).trans (card_union_le _ _)
    have h2 : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (C.h1 i h1).2; have := (C.h2 i h2).2; omega
    rw [card_union_of_disjoint h2] at h1
    omega
  · refine (C.avg hk hg hlam hnu hP hc htot (fun u _ => z u) (fun u _ => hz u) hcr
      (fun a e a1 a2 a3 a4 a5 => ⟨hz1 a e a1 a2 a3 a4 a5, fun _ => hz1 a e a1 a2 a3 a4 a5⟩) hz2
      (L2 \ Δ) sdiff_subset).trans ?_
    refine add_le_add le_rfl ?_
    rw [mul_sum]
    refine sum_by_size (R := R) (L2 \ Δ) (fun u _ => z u) _ fun u hu1 hu2 => ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hz u)
    have := hΔ3 (L2 \ Δ) (sdiff_subset.trans fun i hi => (C.h2 i hi).1) sdiff_disjoint
      (fun i hi => (C.h2 i (mem_sdiff.1 hi).1).2.2) u hu1 hu2
    rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
    exact this

end

end ArStar
