module

public import CancellativeFive.Triples
public import CancellativeFive.Hessian

@[expose] public section

/-! Common links over missing four-sets (support reduction, "A second weighted bound").
Off-diagonal terms of `∑_T x(T)d(T)²` come from distinct edges `G = P∪T`,
`F = Q∪T` with `D = P∪Q` a missing four-set of the support; the diagonal
terms are at most `10s²λ`. With the Hessian bound this gives
`100λ ≤ e₃ (10s² + 160 M)` where `M ≤ e₄ − 5tλ` is the missing weight. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Triples completing a set to an edge. -/
def link (H : Finset (Finset V)) (P : Finset V) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard 3).filter (fun T => Disjoint T P ∧ P ∪ T ∈ H)

/-- Common link of a split `P, D∖P`. -/
def common (H : Finset (Finset V)) (P D : Finset V) : Finset (Finset V) :=
  link H P ∩ link H (D \ P)

/-- Four-sets of the support lying in no edge. -/
noncomputable def Miss (H : Finset (Finset V)) (x : V → ℝ) : Finset (Finset V) :=
  ((supp x).powersetCard 4).filter (fun D => ¬ ∃ G ∈ H, D ⊆ G)

theorem flatten3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Fintype β] [Fintype γ] (A : Finset α) (B : α → Finset β) (C : α → β → Finset γ)
    (f : α → β → γ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C a b, f a b c
      = ∑ q ∈ (A ×ˢ ((univ : Finset β) ×ˢ (univ : Finset γ))).filter
          (fun q => q.2.1 ∈ B q.1 ∧ q.2.2 ∈ C q.1 q.2.1), f q.1 q.2.1 q.2.2 := by
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro a _
  rw [sum_product]
  have : ∀ b ∈ (univ : Finset β), ∑ c ∈ (univ : Finset γ),
      (if b ∈ B a ∧ c ∈ C a b then f a b c else 0)
      = if b ∈ B a then ∑ c ∈ C a b, f a b c else 0 := by
    intro b _
    split_ifs with hb
    · simp only [hb, true_and]
      rw [sum_ite_mem, univ_inter]
    · simp [hb]
  rw [sum_congr rfl this, sum_ite_mem, univ_inter]

/-- Missing weight: `∑_{D missing} x(D) + 5tλ ≤ e₄`. -/
theorem missing_le {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x) :
    ∑ D ∈ Miss H x, ∏ k ∈ D, x k + 5 * (supp x).card * poly H x ≤ esym (supp x) 4 x := by
  have := shadow_in hc hx
  unfold esym Miss
  rw [← sum_filter_add_sum_filter_not ((supp x).powersetCard 4) (fun D => ∃ G ∈ H, D ⊆ G)]
  linarith

theorem link_le_pdeg (H : Finset (Finset V)) {x : V → ℝ} (x0 : ∀ i, 0 ≤ x i) (P : Finset V) :
    ∑ T ∈ link H P, ∏ k ∈ T, x k ≤ pdeg H x P := by
  unfold pdeg
  have inj : Set.InjOn (fun T => P ∪ T) (link H P) := by
    intro T hT T' hT' e
    simp only [coe_filter, link, Set.mem_ofPred_eq] at hT hT'
    have := congrArg (· \ P) e
    simp only at this
    rwa [union_sdiff_cancel_left hT.2.1.symm, union_sdiff_cancel_left hT'.2.1.symm] at this
  calc ∑ T ∈ link H P, ∏ k ∈ T, x k = ∑ T ∈ link H P, ∏ k ∈ (P ∪ T) \ P, x k := by
        apply sum_congr rfl
        intro T hT
        simp only [link, mem_filter] at hT
        rw [union_sdiff_cancel_left hT.2.1.symm]
    _ = ∑ E ∈ (link H P).image (fun T => P ∪ T), ∏ k ∈ E \ P, x k :=
        (sum_image (f := fun E => ∏ k ∈ E \ P, x k) inj).symm
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro E hE
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hE
          simp only [link, mem_filter] at hT
          exact mem_filter.mpr ⟨hT.2.2, subset_union_left⟩
        · intro E _ _
          exact prod_nonneg fun k _ => x0 k

/-- Off-diagonal triple terms embed into common links of missing four-sets. -/
theorem offdiag {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x) :
    ∑ G ∈ H, (∏ k ∈ G, x k) * ∑ T ∈ G.powersetCard 3,
        ∑ F ∈ (H.filter (T ⊆ ·)).erase G, ∏ k ∈ F \ T, x k
      ≤ ∑ D ∈ Miss H x, ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D,
          (∏ k ∈ D, x k) * ∏ k ∈ T, x k := by
  set S := supp x
  have x0 := hx.1.1.1
  have cov : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ G ∈ H, i ∈ G ∧ j ∈ G :=
    fun i hi j hj hij => IsCovMax.pair hx hij hi hj
  simp_rw [mul_sum]
  rw [flatten3 H (fun G => G.powersetCard 3) (fun G T => (H.filter (T ⊆ ·)).erase G)
      (fun G T F => (∏ k ∈ G, x k) * ∏ k ∈ F \ T, x k),
    flatten3 (Miss H x) (fun D => D.powersetCard 2) (fun D P => common H P D)
      (fun D _ T => (∏ k ∈ D, x k) * ∏ k ∈ T, x k)]
  set I := (H ×ˢ ((univ : Finset (Finset V)) ×ˢ (univ : Finset (Finset V)))).filter
    (fun q => q.2.1 ∈ q.1.powersetCard 3 ∧ q.2.2 ∈ (H.filter (q.2.1 ⊆ ·)).erase q.1)
  set J := (Miss H x ×ˢ ((univ : Finset (Finset V)) ×ˢ (univ : Finset (Finset V)))).filter
    (fun q => q.2.1 ∈ q.1.powersetCard 2 ∧ q.2.2 ∈ common H q.2.1 q.1)
  have hI : ∀ q ∈ I, q.1 ∈ H ∧ q.2.1 ⊆ q.1 ∧ q.2.1.card = 3 ∧ q.2.2 ∈ H ∧ q.2.1 ⊆ q.2.2
      ∧ q.2.2 ≠ q.1 := by
    intro q hq
    simp only [I, mem_filter, mem_product, mem_powersetCard, mem_erase] at hq
    exact ⟨hq.1.1, hq.2.1.1, hq.2.1.2, hq.2.2.2.1, hq.2.2.2.2, hq.2.2.1⟩
  have drop : ∑ q ∈ I.filter (fun q => q.1 ⊆ S ∧ q.2.2 ⊆ S),
      (∏ k ∈ q.1, x k) * ∏ k ∈ q.2.2 \ q.2.1, x k
      = ∑ q ∈ I, (∏ k ∈ q.1, x k) * ∏ k ∈ q.2.2 \ q.2.1, x k := by
    apply sum_filter_of_ne
    intro q hq hne
    obtain ⟨-, hT, -, -, -, -⟩ := hI q hq
    by_contra h
    apply hne
    rcases not_and_or.mp h with h | h
    · obtain ⟨k, hk, hkS⟩ := not_subset.mp h
      rw [prod_eq_zero hk (by simpa [S, supp] using hkS), zero_mul]
    · obtain ⟨k, hk, hkS⟩ := not_subset.mp h
      have xk : x k = 0 := by simpa [S, supp] using hkS
      by_cases kT : k ∈ q.2.1
      · rw [prod_eq_zero (hT kT) xk, zero_mul]
      · rw [prod_eq_zero (mem_sdiff.mpr ⟨hk, kT⟩) xk, mul_zero]
  rw [← drop]
  set φ : Finset V × Finset V × Finset V → Finset V × Finset V × Finset V :=
    fun q => ((q.1 \ q.2.1) ∪ (q.2.2 \ q.2.1), (q.1 \ q.2.1, q.2.1))
  -- facts on the nonzero part
  have key : ∀ q ∈ I.filter (fun q => q.1 ⊆ S ∧ q.2.2 ⊆ S),
      Disjoint (q.1 \ q.2.1) (q.2.2 \ q.2.1) := by
    intro q hq
    rw [mem_filter] at hq
    obtain ⟨hG, hTG, hT3, hF, hTF, hne⟩ := hI q hq.1
    rw [disjoint_left]
    intro k hkG hkF
    apply hne
    rw [mem_sdiff] at hkG hkF
    have c4 : (insert k q.2.1).card = 4 := by rw [card_insert_of_notMem hkF.2, hT3]
    have sub : insert k q.2.1 ⊆ q.2.2 ∩ q.1 := by
      intro a ha
      rw [mem_insert] at ha
      rcases ha with rfl | ha
      · exact mem_inter.mpr ⟨hkF.1, hkG.1⟩
      · exact mem_inter.mpr ⟨hTF ha, hTG ha⟩
    exact four_unique hc cov hF hG hq.2.2 hq.2.1 (c4 ▸ card_le_card sub)
  have inj : Set.InjOn φ (I.filter (fun q => q.1 ⊆ S ∧ q.2.2 ⊆ S)) := by
    intro q hq q' hq' e
    have dq := key q hq
    have dq' := key q' hq'
    simp only [coe_filter, Set.mem_ofPred_eq] at hq hq'
    obtain ⟨-, hTG, -, -, hTF, -⟩ := hI q hq.1
    obtain ⟨-, hTG', -, -, hTF', -⟩ := hI q' hq'.1
    simp only [φ, Prod.mk.injEq] at e
    obtain ⟨eD, eP, eT⟩ := e
    have eG : q.1 = q'.1 := by
      rw [← sdiff_union_of_subset hTG, ← sdiff_union_of_subset hTG', eP, eT]
    have eQ : q.2.2 \ q.2.1 = q'.2.2 \ q'.2.1 := by
      have h1 := union_sdiff_cancel_left dq
      have h2 := union_sdiff_cancel_left dq'
      rw [← h1, ← h2, eD, eP]
    have eF : q.2.2 = q'.2.2 := by
      rw [← sdiff_union_of_subset hTF, ← sdiff_union_of_subset hTF', eQ, eT]
    exact Prod.ext eG (Prod.ext eT eF)
  have val : ∀ q ∈ I.filter (fun q => q.1 ⊆ S ∧ q.2.2 ⊆ S),
      (∏ k ∈ q.1, x k) * ∏ k ∈ q.2.2 \ q.2.1, x k
        = (∏ k ∈ (φ q).1, x k) * ∏ k ∈ (φ q).2.2, x k := by
    intro q hq
    have dq := key q hq
    obtain ⟨-, hTG, -, -, -, -⟩ := hI q (mem_filter.mp hq).1
    simp only [φ]
    rw [prod_union dq, ← prod_sdiff hTG]
    ring
  rw [sum_congr rfl val, ← sum_image (f := fun q => (∏ k ∈ q.1, x k) * ∏ k ∈ q.2.2, x k) inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    have dq := key q hq
    rw [mem_filter] at hq
    obtain ⟨hG, hTG, hT3, hF, hTF, hne⟩ := hI q hq.1
    have c5G := hc.1 _ hG
    have c5F := hc.1 _ hF
    have cP : (q.1 \ q.2.1).card = 2 := by rw [card_sdiff_of_subset hTG, c5G, hT3]
    have cQ : (q.2.2 \ q.2.1).card = 2 := by rw [card_sdiff_of_subset hTF, c5F, hT3]
    have DP : ((q.1 \ q.2.1) ∪ (q.2.2 \ q.2.1)) \ (q.1 \ q.2.1) = q.2.2 \ q.2.1 :=
      union_sdiff_cancel_left dq
    simp only [J, φ, mem_filter, mem_product, mem_univ, and_true, Miss,
      mem_powersetCard, common, mem_inter, link, DP]
    refine ⟨⟨⟨union_subset (sdiff_subset.trans hq.2.1) (sdiff_subset.trans hq.2.2),
      by rw [card_union_of_disjoint dq, cP, cQ]⟩, ?_⟩, ⟨subset_union_left, cP⟩,
      ⟨⟨subset_univ _, hT3⟩, disjoint_sdiff, by rw [sdiff_union_of_subset hTG]; exact hG⟩,
      ⟨⟨subset_univ _, hT3⟩, disjoint_sdiff, by rw [sdiff_union_of_subset hTF]; exact hF⟩⟩
    rintro ⟨G', hG', hDG'⟩
    apply hne
    apply hc.2 G' hG' q.2.2 hF q.1 hG
    have hP : q.1 \ q.2.1 ⊆ G' := subset_union_left.trans hDG'
    have hQ : q.2.2 \ q.2.1 ⊆ G' := subset_union_right.trans hDG'
    have h1 : G' ∪ q.1 = G' ∪ q.2.1 := by
      ext a
      simp only [mem_union]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases ha : a ∈ q.2.1
          · exact Or.inr ha
          · exact Or.inl (hP (mem_sdiff.mpr ⟨h, ha⟩))
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (hTG h)
    have h2 : G' ∪ q.2.2 = G' ∪ q.2.1 := by
      ext a
      simp only [mem_union]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases ha : a ∈ q.2.1
          · exact Or.inr ha
          · exact Or.inl (hQ (mem_sdiff.mpr ⟨h, ha⟩))
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (hTF h)
    rw [h1, h2]
  · intro r _ _
    exact mul_nonneg (prod_nonneg fun k _ => x0 k) (prod_nonneg fun k _ => x0 k)

/-- Diagonal triple terms: `∑_G x(G) e₂(G) ≤ 10s²λ`. -/
theorem diag {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ} (hx : IsMax H x) :
    ∑ G ∈ H, (∏ k ∈ G, x k) * esym G 2 x ≤ 10 * (∑ i, x i ^ 2) ^ 2 * poly H x := by
  have vm := var_moment h5 hx
  have m2 := edge_moment h5 hx (fun i => x i ^ 2)
  have e2 : ∑ i, x i ^ 2 * x i = ∑ i, x i ^ 3 := sum_congr rfl fun i _ => by ring
  rw [e2] at m2
  have pt : ∀ G ∈ H, (∏ k ∈ G, x k) * esym G 2 x
      = 1 / 2 * ((∏ k ∈ G, x k) * (∑ i ∈ G, x i) ^ 2 - (∏ k ∈ G, x k) * ∑ i ∈ G, x i ^ 2) := by
    intro G _
    have := (newton G x).2.1
    linear_combination (∏ k ∈ G, x k) / 2 * this
  rw [sum_congr rfl pt, ← mul_sum, sum_sub_distrib, m2]
  linarith

/-- **Common-link bound.** If every missing four-set has total common-link
weight at most `η`, then `100λ² ≤ e₃ (10s²λ + η M)`. -/
theorem link_bound {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (η : ℝ) (hη : ∀ D ∈ Miss H x, ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D,
      ∏ k ∈ T, x k ≤ η) :
    100 * poly H x ^ 2 ≤ esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2 * poly H x
      + η * ∑ D ∈ Miss H x, ∏ k ∈ D, x k) := by
  have h5 := hc.1
  have x0 := hx.1.1.1
  have A := tsum_first h5 x
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul ((univ : Finset V).powersetCard 3)
    (r := fun T => (∏ k ∈ T, x k) * tdeg H x T) (f := fun T => ∏ k ∈ T, x k)
    (g := fun T => (∏ k ∈ T, x k) * tdeg H x T ^ 2)
    (fun T _ => prod_nonneg fun k _ => x0 k)
    (fun T _ => mul_nonneg (prod_nonneg fun k _ => x0 k) (sq_nonneg _))
    (fun T _ => le_of_eq (by ring))
  rw [A, tsum_sq] at cs
  have e3 : ∑ T ∈ (univ : Finset V).powersetCard 3, ∏ k ∈ T, x k = esym univ 3 x := rfl
  rw [e3] at cs
  have e30 : 0 ≤ esym univ 3 x := sum_nonneg fun T _ => prod_nonneg fun k _ => x0 k
  have split : ∀ G ∈ H, (∏ k ∈ G, x k) * ∑ T ∈ G.powersetCard 3, tdeg H x T
      = (∏ k ∈ G, x k) * esym G 2 x + (∏ k ∈ G, x k) * ∑ T ∈ G.powersetCard 3,
          ∑ F ∈ (H.filter (T ⊆ ·)).erase G, ∏ k ∈ F \ T, x k := by
    intro G hG
    rw [sum_congr rfl (fun T hT => tdeg_split hG (mem_powersetCard.mp hT).1 x), sum_add_distrib,
      inside (h5 G hG), mul_add]
  rw [sum_congr rfl split, sum_add_distrib] at cs
  have d := diag h5 hx.1
  have o := offdiag hc hx
  have o2 : ∑ D ∈ Miss H x, ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D,
      (∏ k ∈ D, x k) * ∏ k ∈ T, x k ≤ η * ∑ D ∈ Miss H x, ∏ k ∈ D, x k := by
    rw [mul_sum]
    apply sum_le_sum
    intro D hD
    simp_rw [← mul_sum]
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_left (hη D hD) (prod_nonneg fun k _ => x0 k)
  have tot := add_le_add d (o.trans o2)
  have := mul_le_mul_of_nonneg_left tot e30
  nlinarith

/-- **Bound for `t = 17, 18`.** `100λ ≤ e₃ (10s² + 160(e₄ − 5tλ))`. -/
theorem link_main {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hpos : 0 < poly H x) :
    100 * poly H x ≤ esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2
      + 160 * (esym (supp x) 4 x - 5 * (supp x).card * poly H x)) := by
  have x0 := hx.1.1.1
  have lb := link_bound hc hx (160 * poly H x) (by
    intro D hD
    simp only [Miss, mem_filter, mem_powersetCard] at hD
    calc ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D, ∏ k ∈ T, x k
        ≤ ∑ P ∈ D.powersetCard 2, pdeg H x P := by
          apply sum_le_sum
          intro P _
          refine le_trans ?_ (link_le_pdeg H x0 P)
          exact sum_le_sum_of_subset_of_nonneg inter_subset_left
            fun T _ _ => prod_nonneg fun k _ => x0 k
      _ ≤ 160 * poly H x := hessian hc.1 hx.1 hD.1.1 hD.1.2)
  have ml := missing_le hc hx
  have e30 : 0 ≤ esym univ 3 x := sum_nonneg fun T _ => prod_nonneg fun k _ => x0 k
  have : 100 * poly H x ^ 2 ≤ poly H x * (esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2
      + 160 * (esym (supp x) 4 x - 5 * (supp x).card * poly H x))) := by
    have h := mul_le_mul_of_nonneg_left (show 160 * poly H x * ∑ D ∈ Miss H x, ∏ k ∈ D, x k
      ≤ 160 * poly H x * (esym (supp x) 4 x - 5 * (supp x).card * poly H x) by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith) e30
    nlinarith
  have h2 : 100 * poly H x * poly H x ≤ (esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2
      + 160 * (esym (supp x) 4 x - 5 * (supp x).card * poly H x))) * poly H x := by nlinarith
  exact le_of_mul_le_mul_right h2 hpos

end CancellativeFive.Weighted
