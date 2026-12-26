module

public import CancellativeFive.LocalMoments
public import CancellativeFive.Barrier
public import CancellativeFive.Close

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

omit [DecidableEq V] in
private theorem full_supp (pos : ∀ i, 0 < x i) : supp x = univ := by
  ext i
  simp [supp, (pos i).ne']

/-- The local variance inequality bounds a quadratic statistic for any
vertex labels. For labels x this controls the diagonal terms. For
reciprocal labels supported on a four-set it gives the Hessian bound. -/
theorem local_pair_moment (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    (b : V → ℝ) (c : ℝ) (hmean : ∑ i, x i * b i = c) :
    ∑ E ∈ H, (∏ i ∈ E, x i) * esym E 2 b ≤ 10 * c^2 * poly H x := by
  let a := fun i => b i - c
  have ha : ∑ i, x i * a i = 0 := by
    simp only [a, mul_sub, sum_sub_distrib, ← sum_mul, hx.2, hmean, one_mul, sub_self]
  have hv := avgE_variance hc hx pos hp hm a ha
  rw [← avgE_edge_sum hc hx pos hp hm (fun i => (a i)^2)] at hv
  have h1 := avgE_edge_sum hc hx pos hp hm b
  rw [hmean] at h1
  have he : avgE H x (fun E => (∑ i ∈ E, a i)^2 - ∑ i ∈ E, (a i)^2) =
      avgE H x (fun E => 2 * esym E 2 b - 8*c * ∑ i ∈ E, b i + 20*c^2) := by
    apply avgE_congr
    intro E hE
    have eq (i : V) : a i ^ 2 = b i ^ 2 - 2*c*b i + c^2 := by unfold a; ring
    simp only [eq,a,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul, hc.1 E hE, ← mul_sum]
    push_cast
    linarith only [(newton E b).2.1]
  rw [avgE_sub, avgE_add, avgE_const hp, avgE_sub, avgE_mul_left, avgE_mul_left, h1] at he
  have le : avgE H x (fun E => esym E 2 b) ≤ 10*c^2 := by linarith only [hv, he]
  exact (div_le_iff₀ hp).mp le

theorem local_hessian (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    {D : Finset V} (hD : D.card = 4) :
    ∑ P ∈ D.powersetCard 2, pdeg H x P ≤ 160 * poly H x := by
  let b : V → ℝ := fun i => if i ∈ D then 1 / x i else 0
  have hmean : ∑ i, x i * b i = 4 := by
    have e (i : V) : x i * b i = if i ∈ D then 1 else 0 := by
      unfold b; split_ifs
      · exact mul_one_div_cancel (pos i).ne'
      · exact mul_zero _
    simp only [e, sum_ite_mem, univ_inter, sum_const, hD, nsmul_eq_mul]
    norm_num
  have he (E : Finset V) : (∏ i ∈ E, x i) * esym E 2 b =
      ∑ P ∈ (E.filter (· ∈ D)).powersetCard 2, ∏ k ∈ E \ P, x k := by
    have eq : (E.filter (· ∈ D)).powersetCard 2 = (E.powersetCard 2).filter (· ⊆ D) := by
      ext P
      simp only [mem_powersetCard, mem_filter, subset_iff]
      grind
    rw [eq, sum_filter, esym, mul_sum]
    refine sum_congr rfl fun P hP => ?_
    split_ifs with h
    · rw [prod_congr rfl (show ∀ i ∈ P, b i = 1 / x i from fun i hi => ite_eq_left (h hi))]
      exact prod_inv_cancel (mem_powersetCard.mp hP).1 (fun i _ => (pos i).ne')
    · obtain ⟨i,hi,hn⟩ := not_subset.mp h
      rw [prod_eq_zero hi (show b i = 0 from ite_eq_right hn), mul_zero]
  have v := local_pair_moment hc hx pos hp hm b 4 hmean
  simp_rw [he] at v
  have sw1 : ∑ E ∈ H, ∑ P ∈ (E.filter (· ∈ D)).powersetCard 2, ∏ k ∈ E \ P, x k
      = ∑ P ∈ D.powersetCard 2, pdeg H x P := by
    unfold pdeg
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro E _
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext P
    simp only [mem_powersetCard, mem_filter, subset_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun a ha => (h1 ha).2, h2⟩, fun a ha => (h1 ha).1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun a ha => ⟨h3 ha, h1 ha⟩, h2⟩
  rw [sw1] at v
  norm_num at v
  exact v

/-- The missing weight is bounded by subtracting the covered shadow.
The injection is the one used in Eventual.sum_dpoly_le. -/
theorem local_missing_le (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hm : IsLocalMaxOn (poly H) (Simplex V) x) :
    ∑ D ∈ Miss H x, ∏ k ∈ D, x k + 5 * Fintype.card V * poly H x ≤ esym univ 4 x := by
  unfold esym Miss
  rw [full_supp pos, ← sum_filter_add_sum_filter_not (univ.powersetCard 4)
    (fun D => ∃ G ∈ H, D ⊆ G), add_comm]
  apply add_le_add_left
  have hsum : 5 * Fintype.card V * poly H x = ∑ i, dpoly H x i := by
    simp only [local_stationary hc hx pos hm, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  unfold dpoly
  set P := (univ ×ˢ H).filter (fun p : V × Finset V => p.1 ∈ p.2)
  have e2 : ∑ i, ∑ E ∈ H.filter (i ∈ ·), ∏ k ∈ E.erase i, x k
      = ∑ p ∈ P, ∏ k ∈ p.2.erase p.1, x k := by
    rw [sum_filter, sum_product' (f := fun (i : V) (E : Finset V) =>
      if i ∈ E then ∏ k ∈ E.erase i, x k else 0)]
    simp_rw [sum_filter]
  rw [e2]
  have hP : ∀ p ∈ P, p.2 ∈ H ∧ p.1 ∈ p.2 := by
    intro p hp
    simp only [P, mem_filter, mem_product] at hp
    exact ⟨hp.1.2, hp.2⟩
  set g : V × Finset V → Finset V := fun p => p.2.erase p.1
  have inj : Set.InjOn g P := by
    intro p hp q hq hpq
    obtain ⟨hpH, hpi⟩ := hP p hp
    obtain ⟨hqH, hqi⟩ := hP q hq
    have sub : g p ⊆ p.2 ∩ q.2 := by
      intro a ha
      refine mem_inter.mpr ⟨mem_of_mem_erase ha, ?_⟩
      rw [hpq] at ha
      exact mem_of_mem_erase ha
    have c4 : (g p).card = 4 := by simp only [g]; rw [card_erase_of_mem hpi, hc.1 _ hpH]
    have EF : p.2 = q.2 := hu _ hpH _ hqH (c4 ▸ card_le_card sub)
    have ij : p.1 = q.1 := by
      by_contra hne
      have : p.1 ∈ g q := mem_erase.mpr ⟨hne, EF ▸ hpi⟩
      rw [← hpq] at this
      exact (notMem_erase _ _) this
    exact Prod.ext ij EF
  rw [← sum_image (g := g) (f := fun T => ∏ k ∈ T, x k) inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    obtain ⟨hpH, hpi⟩ := hP p hp
    rw [mem_filter,mem_powersetCard]
    exact ⟨⟨subset_univ _, by simp only [g]; rw [card_erase_of_mem hpi, hc.1 _ hpH]⟩,
      p.2, hpH, erase_subset _ _⟩
  · intro T _ _
    exact prod_nonneg fun k _ => hx.1 k

/-- The off-diagonal injection of Links.offdiag with four-set uniqueness given directly. -/
private theorem local_offdiag (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i) :
    ∑ G ∈ H, (∏ k ∈ G, x k) * ∑ T ∈ G.powersetCard 3,
        ∑ F ∈ (H.filter (T ⊆ ·)).erase G, ∏ k ∈ F \ T, x k
      ≤ ∑ D ∈ Miss H x, ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D,
          (∏ k ∈ D, x k) * ∏ k ∈ T, x k := by
  have x0 := hx.1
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
  set φ : Finset V × Finset V × Finset V → Finset V × Finset V × Finset V :=
    fun q => ((q.1 \ q.2.1) ∪ (q.2.2 \ q.2.1), (q.1 \ q.2.1, q.2.1))
  -- Four-set uniqueness forces disjoint complementary pairs.
  have key : ∀ q ∈ I,
      Disjoint (q.1 \ q.2.1) (q.2.2 \ q.2.1) := by
    intro q hq
    obtain ⟨hG, hTG, hT3, hF, hTF, hne⟩ := hI q hq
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
    exact hu _ hF _ hG (c4 ▸ card_le_card sub)
  have inj : Set.InjOn φ I := by
    intro q hq q' hq' e
    have dq := key q hq
    have dq' := key q' hq'
    obtain ⟨-, hTG, -, -, hTF, -⟩ := hI q hq
    obtain ⟨-, hTG', -, -, hTF', -⟩ := hI q' hq'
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
  have val : ∀ q ∈ I,
      (∏ k ∈ q.1, x k) * ∏ k ∈ q.2.2 \ q.2.1, x k
        = (∏ k ∈ (φ q).1, x k) * ∏ k ∈ (φ q).2.2, x k := by
    intro q hq
    have dq := key q hq
    obtain ⟨-, hTG, -, -, -, -⟩ := hI q hq
    simp only [φ]
    rw [prod_union dq, ← prod_sdiff hTG]
    ring
  rw [sum_congr rfl val, ← sum_image (f := fun q => (∏ k ∈ q.1, x k) * ∏ k ∈ q.2.2, x k) inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    have dq := key q hq
    obtain ⟨hG, hTG, hT3, hF, hTF, hne⟩ := hI q hq
    have c5G := hc.1 _ hG
    have c5F := hc.1 _ hF
    have cP : (q.1 \ q.2.1).card = 2 := by rw [card_sdiff_of_subset hTG, c5G, hT3]
    have cQ : (q.2.2 \ q.2.1).card = 2 := by rw [card_sdiff_of_subset hTF, c5F, hT3]
    have DP : ((q.1 \ q.2.1) ∪ (q.2.2 \ q.2.1)) \ (q.1 \ q.2.1) = q.2.2 \ q.2.1 :=
      union_sdiff_cancel_left dq
    simp only [J, φ, mem_filter, mem_product, mem_univ, and_true, Miss,
      mem_powersetCard, common, mem_inter, link, DP]
    refine ⟨⟨⟨by rw [full_supp pos]; exact subset_univ _,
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

private theorem local_link_bound (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    (η : ℝ) (hη : ∀ D ∈ Miss H x, ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D,
      ∏ k ∈ T, x k ≤ η) :
    100 * poly H x ^ 2 ≤ esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2 * poly H x
      + η * ∑ D ∈ Miss H x, ∏ k ∈ D, x k) := by
  have h5 := hc.1
  have x0 := hx.1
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
  have d := local_pair_moment hc hx pos hp hm x (∑ i, x i ^ 2) (by simp only [pow_two])
  have o := local_offdiag hc hu hx pos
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

/-- **Bound for `positive local maxima`.** `100λ ≤ e₃ (10s² + 160(e₄ − 5tλ))`. -/
theorem local_link_main (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    :
    100 * poly H x ≤ esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2
      + 160 * (esym univ 4 x - 5 * Fintype.card V * poly H x)) := by
  have x0 := hx.1
  have lb := local_link_bound hc hu hx pos hp hm (160 * poly H x) (by
    intro D hD
    simp only [Miss, mem_filter, mem_powersetCard] at hD
    calc ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D, ∏ k ∈ T, x k
        ≤ ∑ P ∈ D.powersetCard 2, pdeg H x P := by
          apply sum_le_sum
          intro P _
          refine le_trans ?_ (link_le_pdeg H x0 P)
          exact sum_le_sum_of_subset_of_nonneg inter_subset_left
            fun T _ _ => prod_nonneg fun k _ => x0 k
      _ ≤ 160 * poly H x := local_hessian hc hx pos hp hm hD.1.2)
  have ml := local_missing_le hc hu hx pos hm
  have e30 : 0 ≤ esym univ 3 x := sum_nonneg fun T _ => prod_nonneg fun k _ => x0 k
  have : 100 * poly H x ^ 2 ≤ poly H x * (esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2
      + 160 * (esym univ 4 x - 5 * Fintype.card V * poly H x))) := by
    have h := mul_le_mul_of_nonneg_left (show 160 * poly H x * ∑ D ∈ Miss H x, ∏ k ∈ D, x k
      ≤ 160 * poly H x * (esym univ 4 x - 5 * Fintype.card V * poly H x) by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith) e30
    nlinarith
  have h2 : 100 * poly H x * poly H x ≤ (esym univ 3 x * (10 * (∑ i, x i ^ 2) ^ 2
      + 160 * (esym univ 4 x - 5 * Fintype.card V * poly H x))) * poly H x := by nlinarith
  exact le_of_mul_le_mul_right h2 hp

omit [DecidableEq V] in
/-- The padded cube bound from Close.cube_pad needs only the cap. -/
theorem cube_pad_of_cap (hx : x ∈ Simplex V) (cp : ∀ i, x i ≤ 1/5) (c : ℝ) :
    ∑ i, x i^3 ≤ 2*c * ∑ i, x i^2 - c^2 +
      (∑ i, x i^2 - 2*c + Fintype.card V * c^2)/5 := by
  have le : ∑ i, x i * (x i - c)^2 ≤ (1/5) * ∑ i, (x i - c)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cp i) (sq_nonneg _)
  have e (i : V) : x i * (x i - c)^2 = x i^3 - 2*c*x i^2 + c^2*x i := by ring
  have f (i : V) : (x i - c)^2 = x i^2 - 2*c*x i + c^2 := by ring
  simp only [e] at le
  simp only [f,sum_add_distrib,sum_sub_distrib,← mul_sum,hx.2,sum_const,card_univ,
    nsmul_eq_mul] at le
  linarith only [le]

/-- The weaker estimates e₃ ≤ 1/6 and ∑ xᵢ⁴ ≥ 0 already suffice once
the cap is combined with the padded cube bound in Newton's identity. -/
private theorem missing_numeric {s r t lam e4 : ℝ}
    (ht : t = 18 ∨ t = 19) (hs : 1 ≤ t*s) (hs' : s ≤ 1/5)
    (hl : 19/20 ≤ 3125*lam)
    (he4 : 24*e4 ≤ 1 - 6*s + 3*s^2 + 8*r)
    (hr : r ≤ 2*(1/19)*s - (1/19)^2 + (s-2*(1/19)+t*(1/19)^2)/5)
    (hk : 600*lam ≤ 10*s^2 + 160*(e4-5*t*lam)) :
    t = 18 ∧ s < 68/1000 := by
  rcases ht with rfl|rfl
  · refine ⟨rfl,?_⟩
    by_contra! h
    linarith only [hl,he4,hr,hk,h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs')]
  · have h : 1/19 ≤ s := by linarith only [hs]
    exfalso
    linarith only [hl,he4,hr,hk,h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs')]

theorem local_eighteen (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V)
    (pos : ∀ i, 0 < x i) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    (hl : 19/20 ≤ 3125 * poly H x) (ht : 18 ≤ Fintype.card V) :
    Fintype.card V = 18 ∧ (∑ i, x i^2) < 68/1000 := by
  have hp : 0 < poly H x := by linarith only [hl]
  have ht' := local_card_le_19 hc hu hx pos hm hl
  have hcard : (Fintype.card V : ℝ) = 18 ∨ (Fintype.card V : ℝ) = 19 := by
    exact_mod_cast (show Fintype.card V = 18 ∨ Fintype.card V = 19 by omega)
  have cp := local_cap hc hx pos hp hm
  have hs := sq_ge hx
  rw [full_supp pos,card_univ] at hs
  have hs' : (∑ i, x i^2) ≤ 1/5 := by
    calc
      _ ≤ ∑ i, x i * (1/5) := sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (cp i) (hx.1 i)
      _ = _ := by rw [← sum_mul,hx.2,one_mul]
  have he := newton4 univ x
  rw [hx.2] at he
  have he4 : 24 * esym univ 4 x ≤ 1 - 6 * (∑ i, x i^2) + 3 * (∑ i, x i^2)^2 +
      8 * ∑ i, x i^3 := by
    have q : 0 ≤ ∑ i, x i^4 := sum_nonneg fun i _ => by positivity
    linarith only [he,q]
  have he3 := outside_esym_bound univ 3 hx
  rw [hx.2] at he3
  norm_num [Nat.factorial] at he3
  have h3 : 0 ≤ esym univ 3 x := sum_nonneg fun T _ => prod_nonneg fun i _ => hx.1 i
  have h := local_link_main hc hu hx pos hp hm
  let B := 10 * (∑ i, x i^2)^2 + 160*(esym univ 4 x - 5*Fintype.card V*poly H x)
  have hB : 0 ≤ B := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonneg_of_nonpos h3 hn.le
    unfold B at hneg
    linarith only [hp,h,hneg]
  have hk : 600 * poly H x ≤ B := by
    have hn := h.trans (mul_le_mul_of_nonneg_right he3 hB)
    change 100 * poly H x ≤ _ * B at hn
    linarith only [hn]
  obtain ⟨h18,hs18⟩ := missing_numeric hcard hs hs' hl he4 (cube_pad_of_cap hx cp _) hk
  exact ⟨by exact_mod_cast h18,hs18⟩

end CancellativeFive.Weighted
