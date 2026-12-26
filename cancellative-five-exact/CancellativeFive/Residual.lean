module

public import CancellativeFive.Close

@[expose] public section

/-! Residual case `t = 17`, `s < 1/17 + 7/5000` (support reduction, last step).
Common links of a missing four-set `D` are linear triple systems on
`S ∖ D`, so each vertex lies in at most `(t−5)/2` of them; AM–GM then
bounds the common-link weight by `(t−5)/6 ∑_{v∉D} x_v³`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem amgm3 {T : Finset V} (hT : T.card = 3) {x : V → ℝ} (x0 : ∀ i, 0 ≤ x i) :
    ∏ k ∈ T, x k ≤ (1/3) * ∑ k ∈ T, x k ^ 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  rw [prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton,
    sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
  have := x0 a; have := x0 b; have := x0 c
  nlinarith [sq_nonneg (x a - x b), sq_nonneg (x b - x c), sq_nonneg (x a - x c),
    mul_nonneg (add_nonneg (add_nonneg (x0 a) (x0 b)) (x0 c))
      (add_nonneg (add_nonneg (sq_nonneg (x a - x b)) (sq_nonneg (x b - x c)))
        (sq_nonneg (x a - x c)))]

/-- A family of triples through `v` meeting pairwise only in `v`, inside `U`, has at
most `(|U| − 1)/2` members. -/
theorem star_card {F : Finset (Finset V)} {U : Finset V} {v : V} (hv : ∀ T ∈ F, v ∈ T)
    (h3 : ∀ T ∈ F, T.card = 3) (hU : ∀ T ∈ F, T ⊆ U)
    (hdis : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (T.erase v) (T'.erase v)) :
    2 * F.card ≤ (U.erase v).card := by
  have inj : Set.InjOn (fun T : Finset V => T.erase v) ↑F := by
    intro T hT T' hT' e
    simp only at e
    rw [← insert_erase (hv T hT), ← insert_erase (hv T' hT'), e]
  have c := card_biUnion (s := F.image (fun T => T.erase v)) (t := id) (by
    intro A hA B hB hAB
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
    obtain ⟨T', hT', rfl⟩ := mem_image.mp hB
    exact hdis T hT T' hT' (fun h => hAB (h ▸ rfl)))
  rw [sum_image inj] at c
  simp only [id] at c
  have e2 : ∀ T ∈ F, (T.erase v).card = 2 := fun T hT => by
    rw [card_erase_of_mem (hv T hT), h3 T hT]
  rw [sum_congr rfl e2, sum_const, smul_eq_mul] at c
  have sub : (F.image (fun T => T.erase v)).biUnion id ⊆ U.erase v := by
    intro a ha
    obtain ⟨A, hA, haA⟩ := mem_biUnion.mp ha
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
    exact mem_erase.mpr ⟨ne_of_mem_erase haA, hU T hT (mem_of_mem_erase haA)⟩
  have := card_le_card sub
  linarith

/-- **Common-link bound.** For a missing four-set `D` and `P ⊂ D` of size 2,
`3 h(P,D) ≤ ((t−5)/2) ∑_{v ∈ S∖D} x_v³`. -/
theorem common_cube {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    {D : Finset V} (hD : D ∈ Miss H x) {P : Finset V} (hP : P ∈ D.powersetCard 2) :
    6 * ∑ T ∈ common H P D, ∏ k ∈ T, x k
      ≤ ((supp x).card - 5) * ∑ v ∈ supp x \ D, x v ^ 3 := by
  set S := supp x
  have x0 := hx.1.1.1
  have cov : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ G ∈ H, i ∈ G ∧ j ∈ G :=
    fun i hi j hj hij => IsCovMax.pair hx hij hi hj
  simp only [Miss, mem_filter, mem_powersetCard] at hD
  obtain ⟨⟨hDS, hD4⟩, -⟩ := hD
  obtain ⟨hPD, hP2⟩ := mem_powersetCard.mp hP
  set C := (common H P D).filter (· ⊆ S)
  have hC : ∀ T ∈ C, T.card = 3 ∧ Disjoint T P ∧ P ∪ T ∈ H ∧ Disjoint T (D \ P)
      ∧ T ⊆ S := by
    intro T hT
    simp only [C, common, link, mem_filter, mem_inter, mem_powersetCard] at hT
    exact ⟨hT.1.1.1.2, hT.1.1.2.1, hT.1.1.2.2, hT.1.2.2.1, hT.2⟩
  have hCD : ∀ T ∈ C, T ⊆ S \ D := by
    intro T hT a ha
    obtain ⟨-, d1, -, d2, TS⟩ := hC T hT
    refine mem_sdiff.mpr ⟨TS ha, fun aD => ?_⟩
    by_cases aP : a ∈ P
    · exact disjoint_left.mp d1 ha aP
    · exact disjoint_left.mp d2 ha (mem_sdiff.mpr ⟨aD, aP⟩)
  -- drop triples leaving the support
  have drop : ∑ T ∈ common H P D, ∏ k ∈ T, x k = ∑ T ∈ C, ∏ k ∈ T, x k := by
    symm
    apply sum_filter_of_ne
    intro T _ hne
    by_contra h
    obtain ⟨k, hk, hkS⟩ := not_subset.mp h
    exact hne (prod_eq_zero hk (by simpa [S, supp] using hkS))
  rw [drop]
  -- AM–GM
  have am : ∑ T ∈ C, ∏ k ∈ T, x k ≤ (1/3) * ∑ T ∈ C, ∑ k ∈ T, x k ^ 3 := by
    rw [mul_sum]
    exact sum_le_sum fun T hT => amgm3 (hC T hT).1 x0
  -- exchange to vertex degrees
  have ex : ∑ T ∈ C, ∑ k ∈ T, x k ^ 3
      = ∑ v ∈ S \ D, ((C.filter (v ∈ ·)).card : ℝ) * x v ^ 3 := by
    have : ∀ T ∈ C, ∑ k ∈ T, x k ^ 3 = ∑ v ∈ S \ D, if v ∈ T then x v ^ 3 else 0 := by
      intro T hT
      rw [sum_ite_mem, inter_eq_right.mpr (hCD T hT)]
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  -- degree bound
  have deg : ∀ v ∈ S \ D, 2 * ((C.filter (v ∈ ·)).card : ℝ) ≤ (S.card : ℝ) - 5 := by
    intro v hv
    have sc := star_card (F := C.filter (v ∈ ·)) (U := S \ D) (v := v)
      (fun T hT => (mem_filter.mp hT).2) (fun T hT => (hC T (mem_filter.mp hT).1).1)
      (fun T hT => hCD T (mem_filter.mp hT).1) (by
        intro T hT T' hT' hne
        rw [mem_filter] at hT hT'
        obtain ⟨c3, d1, e1, -, TS⟩ := hC T hT.1
        obtain ⟨c3', d1', e1', -, TS'⟩ := hC T' hT'.1
        rw [disjoint_left]
        intro w hw hw'
        apply hne
        have wv : w ≠ v := ne_of_mem_erase hw
        have vP : v ∉ P := fun h => disjoint_left.mp d1 hT.2 h
        have wP : w ∉ P := fun h => disjoint_left.mp d1 (mem_of_mem_erase hw) h
        have c4 : (insert v (insert w P)).card = 4 := by
          rw [card_insert_of_notMem (by simp [wv.symm, vP]), card_insert_of_notMem wP, hP2]
        have sub : insert v (insert w P) ⊆ (P ∪ T) ∩ (P ∪ T') := by
          intro a ha
          simp only [mem_insert] at ha
          rcases ha with rfl | rfl | ha
          · exact mem_inter.mpr ⟨mem_union_right _ hT.2, mem_union_right _ hT'.2⟩
          · exact mem_inter.mpr ⟨mem_union_right _ (mem_of_mem_erase hw),
              mem_union_right _ (mem_of_mem_erase hw')⟩
          · exact mem_inter.mpr ⟨mem_union_left _ ha, mem_union_left _ ha⟩
        have PS : P ⊆ S := hPD.trans hDS
        have eq := four_unique hc cov e1 e1' (union_subset PS TS) (union_subset PS TS')
          (c4 ▸ card_le_card sub)
        have h1 : (P ∪ T) \ P = (P ∪ T') \ P := by rw [eq]
        rwa [union_sdiff_cancel_left d1.symm, union_sdiff_cancel_left d1'.symm] at h1)
    have cU : ((S \ D).erase v).card = S.card - 5 := by
      rw [card_erase_of_mem hv, card_sdiff_of_subset hDS, hD4]; simp only [S]; omega
    rw [cU] at sc
    have hS5 : 5 ≤ S.card := by
      have := card_le_card (show insert v D ⊆ S from
        insert_subset (mem_sdiff.mp hv).1 hDS)
      rw [card_insert_of_notMem (mem_sdiff.mp hv).2, hD4] at this
      exact this
    have : (2 * (C.filter (v ∈ ·)).card : ℝ) ≤ ((S.card - 5 : ℕ) : ℝ) := by exact_mod_cast sc
    rw [Nat.cast_sub hS5] at this
    push_cast at this ⊢
    linarith
  have fin : ∑ v ∈ S \ D, ((C.filter (v ∈ ·)).card : ℝ) * x v ^ 3
      ≤ ∑ v ∈ S \ D, ((S.card : ℝ) - 5) / 2 * x v ^ 3 :=
    sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (by linarith [deg v hv])
      (pow_nonneg (x0 v) 3)
  rw [← mul_sum] at fin
  rw [ex] at am
  linarith

/-- Near-uniform cube bound at `t = 17`: outside a four-set `D` of the support,
`∑ x_v³ ≤ 13/17³ + 6(3/80)/17² + (3/17 + 3/80)(7/5000)` when `s < 1/17 + 7/5000`. -/
theorem cube_out {x : V → ℝ} (hx : x ∈ Simplex V) (ht : (supp x).card = 17)
    (hs : ∑ i, x i ^ 2 < 1/17 + 7/5000) {D : Finset V} (hDS : D ⊆ supp x) (hD4 : D.card = 4) :
    ∑ v ∈ supp x \ D, x v ^ 3
      ≤ 13/17^3 + 6*(3/80)/17^2 + (3/17 + 3/80)*(7/5000) := by
  set S := supp x
  set c : ℝ := 1/17
  have S1 : ∑ i ∈ S, x i = 1 := by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.2]
  have S2 : ∑ i ∈ S, x i ^ 2 = ∑ i, x i ^ 2 := sum_supp x (fun v => v ^ 2) (by norm_num)
  set w := ∑ i ∈ S, (x i - c) ^ 2
  have hw : w = ∑ i, x i ^ 2 - c := by
    have : ∀ i ∈ S, (x i - c) ^ 2 = x i ^ 2 - 2 * c * x i + c ^ 2 := fun i _ => by ring
    simp only [w]
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, S1, S2, sum_const,
      nsmul_eq_mul, ht]
    simp only [c]; push_cast; ring
  have w1 : w < 7/5000 := by rw [hw]; simp only [c]; linarith
  have one : ∀ i ∈ S, (x i - c) ^ 2 ≤ w := fun i hi =>
    single_le_sum (f := fun j => (x j - c) ^ 2) (fun j _ => sq_nonneg _) hi
  have small : ∀ i ∈ S, x i - c ≤ 3/80 := fun i hi => by
    nlinarith [one i hi, sq_nonneg (x i - c - 3/80)]
  have s0 : ∑ i ∈ S, (x i - c) = 0 := by
    rw [sum_sub_distrib, S1, sum_const, ht]; simp only [c]; norm_num
  have sd := sum_sdiff (f := fun i => x i - c) hDS
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul D (r := fun i => x i - c)
    (f := fun _ => (1 : ℝ)) (g := fun i => (x i - c) ^ 2) (fun _ _ => zero_le_one)
    (fun i _ => sq_nonneg _) (fun i _ => le_of_eq (by ring))
  rw [sum_const, hD4, nsmul_eq_mul, mul_one] at cs
  have wD : ∑ i ∈ D, (x i - c) ^ 2 ≤ w :=
    sum_le_sum_of_subset_of_nonneg hDS fun j _ _ => sq_nonneg _
  have lin : ∑ i ∈ S \ D, (x i - c) ≤ 6/80 := by
    have : (∑ i ∈ D, (x i - c)) ^ 2 < (6/80) ^ 2 := by push_cast at cs; nlinarith
    nlinarith [sq_nonneg (∑ i ∈ D, (x i - c) + 6/80)]
  have quad : ∑ i ∈ S \ D, (x i - c) ^ 2 ≤ w :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun j _ _ => sq_nonneg _
  have cub : ∀ i ∈ S \ D, x i ^ 3 ≤ c ^ 3 + 3 * c ^ 2 * (x i - c) + (3 * c + 3/80) * (x i - c) ^ 2 := by
    intro i hi
    have := small i (mem_sdiff.mp hi).1
    nlinarith [sq_nonneg (x i - c), mul_nonneg (sq_nonneg (x i - c)) (sub_nonneg.mpr this)]
  have cD : (S \ D).card = 13 := by rw [card_sdiff_of_subset hDS, ht, hD4]
  calc ∑ v ∈ S \ D, x v ^ 3
      ≤ ∑ v ∈ S \ D, (c ^ 3 + 3 * c ^ 2 * (x v - c) + (3 * c + 3/80) * (x v - c) ^ 2) :=
        sum_le_sum cub
    _ = 13 * c ^ 3 + 3 * c ^ 2 * ∑ v ∈ S \ D, (x v - c)
          + (3 * c + 3/80) * ∑ v ∈ S \ D, (x v - c) ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, cD, ← mul_sum, ← mul_sum]; simp
    _ ≤ _ := by
        simp only [c] at *
        nlinarith

/-- **Support size 17 is impossible.** -/
theorem not17 {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 17) : False := by
  have hpos : 0 < poly H x := by linarith
  have x0 := hx.1.1.1
  have hs := near17 hc hx hl ht
  set K : ℝ := 13/17^3 + 6*(3/80)/17^2 + (3/17 + 3/80)*(7/5000)
  have hη : ∀ D ∈ Miss H x, ∑ P ∈ D.powersetCard 2, ∑ T ∈ common H P D, ∏ k ∈ T, x k
      ≤ 6 * (2 * K) := by
    intro D hD
    have hD' := hD
    simp only [Miss, mem_filter, mem_powersetCard] at hD'
    have co := cube_out hx.1.1 ht hs hD'.1.1 hD'.1.2
    calc _ ≤ ∑ P ∈ D.powersetCard 2, 2 * K := by
          apply sum_le_sum
          intro P hP
          have := common_cube hc hx hD hP
          rw [ht] at this
          norm_num at this
          have h2 : ∑ T ∈ common H P D, ∏ k ∈ T, x k ≤ 2 * ∑ v ∈ supp x \ D, x v ^ 3 := by
            linarith
          refine h2.trans ?_
          have : ∑ v ∈ supp x \ D, x v ^ 3 ≤ K := co
          linarith
      _ = 6 * (2 * K) := by rw [sum_const, card_powersetCard, hD'.1.2]; norm_num [Nat.choose]
  have lb := link_bound hc hx _ hη
  have ml := missing_le hc hx
  have m4 := maclaurin_on (supp x) 4 (fun i _ => x0 i) (by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.1.1.2])
  have m3 := maclaurin_on (supp x) 3 (fun i _ => x0 i) (by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.1.1.2])
  have e3 : esym univ 3 x = esym (supp x) 3 x := by
    have a := (newton univ x).2.2
    have b := (newton (supp x) x).2.2
    have S1 : ∑ i ∈ supp x, x i = ∑ i, x i := by
      have := sum_supp x id rfl; simpa using this
    rw [S1, sum_supp x (fun v => v ^ 2) (by norm_num),
      sum_supp x (fun v => v ^ 3) (by norm_num)] at b
    linarith
  rw [ht] at m3 m4 ml
  rw [e3] at lb
  push_cast at m3 m4 ml
  norm_num [Nat.choose] at m3 m4
  set L := poly H x
  set E := esym (supp x) 3 x
  set M := ∑ D ∈ Miss H x, ∏ k ∈ D, x k
  have E0 : 0 ≤ E := sum_nonneg fun T _ => prod_nonneg fun k _ => x0 k
  have M0 : 0 ≤ M := sum_nonneg fun T _ => prod_nonneg fun k _ => x0 k
  have s0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have ss : (∑ i, x i ^ 2) ^ 2 ≤ (1/17 + 7/5000) ^ 2 := by nlinarith
  have M1 : M ≤ 2380/83521 - 85 * L := by linarith
  have G : 10 * (∑ i, x i ^ 2) ^ 2 * L + 6 * (2 * K) * M
      ≤ 10 * (1/17 + 7/5000) ^ 2 * L + 6 * (2 * K) * (2380/83521 - 85 * L) := by
    have : 0 ≤ 6 * (2 * K) := by norm_num [K]
    nlinarith
  have EG := mul_le_mul_of_nonneg_left G E0
  set η := 6 * (2 * K)
  have ηv : η = 6 * (2 * (13/17^3 + 6*(3/80)/17^2 + (3/17 + 3/80)*(7/5000))) := rfl
  set g := 10 * (1/17 + 7/5000) ^ 2 * L + η * (2380/83521 - 85 * L)
  have Lp : 0 < L := hpos
  by_cases hg : g ≤ 0
  · have : E * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos E0 hg
    nlinarith
  · have g0 : 0 ≤ g := le_of_lt (not_le.mp hg)
    have : E * g ≤ 680/4913 * g := mul_le_mul_of_nonneg_right (m3.trans (by norm_num : (40:ℝ)/289 ≤ 680/4913)) g0
    have L0 : 0 ≤ L - 1/3125 := by linarith
    have ge : g = -1359152857/361250000 * L + 153692553/120687845000 := by
      simp only [g, ηv]; ring
    have key : 100 * L ^ 2 ≤ 680/4913 * (-1359152857/361250000 * L + 153692553/120687845000) := by
      rw [← ge]; linarith
    nlinarith [mul_nonneg L0 Lp.le]

/-- **Support reduction.** A minimal-support maximiser of a cancellative 5-graph
with `3125λ ≥ 1` has support size 15 or 16, or satisfies `∑xᵢ² = 1/5`. -/
theorem supp_cases {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) :
    (supp x).card = 15 ∨ (supp x).card = 16 ∨ ∑ i, x i ^ 2 = 1/5 := by
  have h18 := supp_le_18 hc hx hl
  by_cases h14 : (supp x).card ≤ 14
  · exact Or.inr (Or.inr (small_supp hc hx hl h14))
  · have : (supp x).card = 15 ∨ (supp x).card = 16 ∨ (supp x).card = 17
        ∨ (supp x).card = 18 := by omega
    rcases this with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (not17 hc hx hl h).elim
    · exact (not18 hc hx hl h).elim

end CancellativeFive.Weighted
