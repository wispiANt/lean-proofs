module

public import CancellativeFive.Variation
public import CancellativeFive.Newton

@[expose] public section

/-! Cauchy on triples (support reduction, first step). At a minimal-support
maximiser of a cancellative 5-graph, with `d(T) = ∑_{G⊇T} x(G∖T)`,
`100λ² ≤ e₃ ∑_T x(T) d(T)²`, and for each edge `G` the triples of `G`
have total degree at most `e₂(G) + e₂(Gᶜ)`. Hence
`600λ ≤ (1−3s+2r)(1/2−11s/2+20s²+5r)`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Triple degree `d(T) = ∑_{G ⊇ T} x(G∖T)`. -/
def tdeg (H : Finset (Finset V)) (x : V → ℝ) (T : Finset V) : ℝ :=
  ∑ G ∈ H.filter (T ⊆ ·), ∏ k ∈ G \ T, x k

theorem swap3 (H : Finset (Finset V)) (F : Finset V → Finset V → ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard 3, ∑ G ∈ H.filter (T ⊆ ·), F T G
      = ∑ G ∈ H, ∑ T ∈ G.powersetCard 3, F T G := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro G _
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext T
  simp [mem_powersetCard, and_comm]

theorem tsum_first {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) (x : V → ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard 3, (∏ k ∈ T, x k) * tdeg H x T = 10 * poly H x := by
  unfold tdeg
  simp_rw [mul_sum]
  rw [swap3 H (fun T G => (∏ k ∈ T, x k) * ∏ k ∈ G \ T, x k), poly, mul_sum]
  apply sum_congr rfl
  intro G hG
  have : ∀ T ∈ G.powersetCard 3, (∏ k ∈ T, x k) * ∏ k ∈ G \ T, x k = ∏ k ∈ G, x k := by
    intro T hT
    rw [mul_comm, prod_sdiff (mem_powersetCard.mp hT).1]
  rw [sum_congr rfl this, sum_const, card_powersetCard, h5 G hG, nsmul_eq_mul]
  norm_num [Nat.choose]

theorem tsum_sq (H : Finset (Finset V)) (x : V → ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard 3, (∏ k ∈ T, x k) * tdeg H x T ^ 2
      = ∑ G ∈ H, (∏ k ∈ G, x k) * ∑ T ∈ G.powersetCard 3, tdeg H x T := by
  have key : ∀ T ∈ (univ : Finset V).powersetCard 3, (∏ k ∈ T, x k) * tdeg H x T ^ 2
      = ∑ G ∈ H.filter (T ⊆ ·), tdeg H x T * ∏ k ∈ G, x k := by
    intro T _
    have e : (∏ k ∈ T, x k) * tdeg H x T = ∑ G ∈ H.filter (T ⊆ ·), ∏ k ∈ G, x k := by
      unfold tdeg
      rw [mul_sum]
      apply sum_congr rfl
      intro G hG
      rw [mul_comm, prod_sdiff (mem_filter.mp hG).2]
    rw [← mul_sum, ← e]
    ring
  rw [sum_congr rfl key, swap3 H (fun T G => tdeg H x T * ∏ k ∈ G, x k)]
  apply sum_congr rfl
  intro G _
  rw [← sum_mul]
  ring

/-- The triples of an edge, through the edge itself: `∑_T x(G∖T) = e₂(G)`. -/
theorem inside {G : Finset V} (hG : G.card = 5) (x : V → ℝ) :
    ∑ T ∈ G.powersetCard 3, ∏ k ∈ G \ T, x k = esym G 2 x := by
  unfold esym
  refine sum_nbij' (fun T => G \ T) (fun Q => G \ Q) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_powersetCard] at *
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hT.1, hG, hT.2]⟩
  · intro Q hQ
    rw [mem_powersetCard] at *
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hQ.1, hG, hQ.2]⟩
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hT).1
  · intro Q hQ
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hQ).1
  · intro T _
    rfl

/-- Through any other edge a triple of `G` reaches a pair outside `G`, and
cancellation makes that pair determine the triple. -/
theorem outside {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    {G : Finset V} (hG : G ∈ H) (hGS : G ⊆ supp x) :
    ∑ T ∈ G.powersetCard 3, ∑ F ∈ (H.filter (T ⊆ ·)).erase G, ∏ k ∈ F \ T, x k
      ≤ esym (univ \ G) 2 x := by
  set S := supp x
  have x0 := hx.1.1.1
  have cov : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ G ∈ H, i ∈ G ∧ j ∈ G :=
    fun i hi j hj hij => IsCovMax.pair hx hij hi hj
  set P := (G.powersetCard 3 ×ˢ H).filter (fun p : Finset V × Finset V => p.1 ⊆ p.2 ∧ p.2 ≠ G)
  have e : ∑ T ∈ G.powersetCard 3, ∑ F ∈ (H.filter (T ⊆ ·)).erase G, ∏ k ∈ F \ T, x k
      = ∑ p ∈ P, ∏ k ∈ p.2 \ p.1, x k := by
    rw [sum_filter, sum_product' (f := fun (T F : Finset V) =>
      if T ⊆ F ∧ F ≠ G then ∏ k ∈ F \ T, x k else 0)]
    apply sum_congr rfl
    intro T _
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext F
    simp only [mem_erase, mem_filter]
    tauto
  rw [e]
  have hP : ∀ p ∈ P, p.1 ⊆ G ∧ p.1.card = 3 ∧ p.2 ∈ H ∧ p.1 ⊆ p.2 ∧ p.2 ≠ G := by
    intro p hp
    simp only [P, mem_filter, mem_product, mem_powersetCard] at hp
    exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2.1, hp.2.2⟩
  have drop : ∑ p ∈ P.filter (fun p => p.2 ⊆ S), ∏ k ∈ p.2 \ p.1, x k
      = ∑ p ∈ P, ∏ k ∈ p.2 \ p.1, x k := by
    apply sum_filter_of_ne
    intro p hp hne k hk
    by_contra hkS
    apply hne
    apply prod_eq_zero (i := k)
    · exact mem_sdiff.mpr ⟨hk, fun h => hkS (hGS ((hP p hp).1 h))⟩
    · simpa [S, supp] using hkS
  rw [← drop]
  set g : Finset V × Finset V → Finset V := fun p => p.2 \ p.1
  have inj : Set.InjOn g (P.filter (fun p => p.2 ⊆ S)) := by
    intro p hp q hq hpq
    simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
    obtain ⟨pG, -, pH, pF, -⟩ := hP p hp.1
    obtain ⟨qG, -, qH, qF, -⟩ := hP q hq.1
    have up : ∀ p : Finset V × Finset V, p.1 ⊆ G → G ∪ p.2 = G ∪ g p := by
      intro p h
      ext a
      simp only [g, mem_union, mem_sdiff]
      by_cases ha : a ∈ p.1
      · have := h ha; tauto
      · tauto
    have e2 : p.2 = q.2 := hc.2 G hG p.2 pH q.2 qH (by rw [up p pG, up q qG, hpq])
    have e1 : p.1 = q.1 := by
      rw [← Finset.sdiff_sdiff_eq_self pF, ← Finset.sdiff_sdiff_eq_self qF]
      exact congrArg₂ (· \ ·) e2 hpq
    exact Prod.ext e1 e2
  rw [← sum_image (g := g) (f := fun Q => ∏ k ∈ Q, x k) inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    rw [mem_filter] at hp
    obtain ⟨pG, p3, pH, pF, pne⟩ := hP p hp.1
    rw [mem_powersetCard]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [mem_sdiff] at hk ⊢
      refine ⟨mem_univ _, fun kG => pne ?_⟩
      have c4 : (insert k p.1).card = 4 := by rw [card_insert_of_notMem hk.2, p3]
      have sub : insert k p.1 ⊆ p.2 ∩ G := by
        intro a ha
        rw [mem_insert] at ha
        rcases ha with rfl | ha
        · exact mem_inter.mpr ⟨hk.1, kG⟩
        · exact mem_inter.mpr ⟨pF ha, pG ha⟩
      exact four_unique hc cov pH hG hp.2 hGS (c4 ▸ card_le_card sub)
    · simp only [g]
      rw [card_sdiff_of_subset pF, hc.1 _ pH, p3]
  · intro Q _ _
    exact prod_nonneg fun k _ => x0 k

theorem tdeg_split {H : Finset (Finset V)} {G : Finset V} (hG : G ∈ H) {T : Finset V}
    (hT : T ⊆ G) (x : V → ℝ) :
    tdeg H x T = ∏ k ∈ G \ T, x k + ∑ F ∈ (H.filter (T ⊆ ·)).erase G, ∏ k ∈ F \ T, x k := by
  unfold tdeg
  exact (add_sum_erase _ _ (mem_filter.mpr ⟨hG, hT⟩)).symm

theorem edge_triples {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    {G : Finset V} (hG : G ∈ H) (hGS : G ⊆ supp x) :
    ∑ T ∈ G.powersetCard 3, tdeg H x T ≤ esym G 2 x + esym (univ \ G) 2 x := by
  rw [sum_congr rfl (fun T hT => tdeg_split hG (mem_powersetCard.mp hT).1 x), sum_add_distrib,
    inside (hc.1 G hG)]
  linarith [outside hc hx hG hGS]

theorem pair_split (x : V → ℝ) (hx1 : ∑ i, x i = 1) (G : Finset V) :
    esym G 2 x + esym (univ \ G) 2 x
      = (1 - ∑ i, x i ^ 2) / 2 - ∑ i ∈ G, x i + (∑ i ∈ G, x i) ^ 2 := by
  have a := (newton G x).2.1
  have b := (newton (univ \ G) x).2.1
  have s1 := sum_sdiff (subset_univ G) (f := x)
  have s2 := sum_sdiff (subset_univ G) (f := fun i => x i ^ 2)
  rw [hx1] at s1
  have c1 : ∑ i ∈ univ \ G, x i = 1 - ∑ i ∈ G, x i := by linarith
  have c2 : ∑ i ∈ univ \ G, x i ^ 2 = ∑ i, x i ^ 2 - ∑ i ∈ G, x i ^ 2 := by linarith
  rw [c1, c2] at b
  linear_combination (a + b) / 2

/-- **Moment inequality.** `600λ ≤ (1−3s+2r)(1/2−11s/2+20s²+5r)`. -/
theorem moment_ineq {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hpos : 0 < poly H x) :
    600 * poly H x ≤ Replay.lin (∑ i, x i ^ 2) (∑ i, x i ^ 3)
      * Replay.qd (∑ i, x i ^ 2) (∑ i, x i ^ 3) := by
  set s := ∑ i, x i ^ 2
  set r := ∑ i, x i ^ 3
  set lam := poly H x
  have h5 := hc.1
  have x0 := hx.1.1.1
  have hx1 := hx.1.1.2
  have A := tsum_first h5 x
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul ((univ : Finset V).powersetCard 3)
    (r := fun T => (∏ k ∈ T, x k) * tdeg H x T) (f := fun T => ∏ k ∈ T, x k)
    (g := fun T => (∏ k ∈ T, x k) * tdeg H x T ^ 2)
    (fun T _ => prod_nonneg fun k _ => x0 k)
    (fun T _ => mul_nonneg (prod_nonneg fun k _ => x0 k) (sq_nonneg _))
    (fun T _ => le_of_eq (by ring))
  rw [A, tsum_sq] at cs
  have e3 : ∑ T ∈ (univ : Finset V).powersetCard 3, ∏ k ∈ T, x k = Replay.lin s r / 6 := by
    have := (newton univ x).2.2
    rw [hx1] at this
    unfold esym at this
    unfold Replay.lin
    linarith
  rw [e3] at cs
  have lin0 : 0 ≤ Replay.lin s r := by
    have := sum_nonneg fun T (_ : T ∈ (univ : Finset V).powersetCard 3) =>
      prod_nonneg fun k (_ : k ∈ T) => x0 k
    rw [e3] at this
    linarith
  have B : ∑ G ∈ H, (∏ k ∈ G, x k) * ∑ T ∈ G.powersetCard 3, tdeg H x T
      ≤ ∑ G ∈ H, ((1 - s) / 2 * (∏ k ∈ G, x k) - (∏ k ∈ G, x k) * ∑ i ∈ G, x i
          + (∏ k ∈ G, x k) * (∑ i ∈ G, x i) ^ 2) := by
    apply sum_le_sum
    intro G hG
    by_cases hGS : G ⊆ supp x
    · have := (edge_triples hc hx hG hGS).trans_eq (pair_split x hx1 G)
      have w0 : 0 ≤ ∏ k ∈ G, x k := prod_nonneg fun k _ => x0 k
      have := mul_le_mul_of_nonneg_left this w0
      linarith
    · obtain ⟨k, hk, hkS⟩ := not_subset.mp hGS
      have : ∏ k ∈ G, x k = 0 := prod_eq_zero hk (by simpa [supp] using hkS)
      simp [this]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at B
  have m1 := edge_moment h5 hx.1 x
  have vm := var_moment h5 hx.1
  have e1 : ∑ i, x i * x i = s := by
    simp only [s]; exact sum_congr rfl fun i _ => (pow_two (x i)).symm
  rw [e1] at m1
  have hl : ∑ G ∈ H, ∏ k ∈ G, x k = lam := rfl
  rw [m1, hl] at B
  have Bq : ∑ G ∈ H, (∏ k ∈ G, x k) * ∑ T ∈ G.powersetCard 3, tdeg H x T
      ≤ lam * Replay.qd s r := by
    unfold Replay.qd; nlinarith
  have := mul_le_mul_of_nonneg_left Bq (by linarith : 0 ≤ Replay.lin s r / 6)
  have h600 : 600 * lam * lam ≤ Replay.lin s r * Replay.qd s r * lam := by nlinarith
  exact le_of_mul_le_mul_right h600 hpos

end CancellativeFive.Weighted
