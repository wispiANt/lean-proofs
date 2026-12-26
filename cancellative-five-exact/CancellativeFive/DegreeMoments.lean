module

public import CancellativeFive.EightCount
public import CancellativeFive.AvgAPI

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

private theorem deg_pos_on (hx : ∀ i, 0 < x i) {E : Finset V} (he : E ∈ H)
    {T : Finset V} (ht : T ⊆ E) : 0 < deg H x T := by
  exact sum_pos (fun _ _ => prod_pos fun i _ => hx i) ⟨E, mem_filter.mpr ⟨he, ht⟩⟩

variable [Fintype V]

theorem deg_three_half (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (x : V → ℝ) {T : Finset V} (ht : T.card = 3) :
    2 * deg H x T ≤ ∑ i, x i ^ 2 := by
  let L := H.filter (T ⊆ ·)
  have hd : (L : Set (Finset V)).PairwiseDisjoint (fun E => E \ T) := by
    intro E he F hf hne
    obtain ⟨heH, hte⟩ := mem_filter.mp he
    obtain ⟨hfH, htf⟩ := mem_filter.mp hf
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hie, hit⟩ := mem_sdiff.mp hi
    have sub : insert i T ⊆ E ∩ F :=
      insert_subset (mem_inter.mpr ⟨hie, (mem_sdiff.mp hj).1⟩) (subset_inter hte htf)
    apply hne (hu E heH F hfH _)
    simpa [card_insert_of_notMem hit, ht] using card_le_card sub
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (L.biUnion fun E => E \ T)) (fun i _ _ => sq_nonneg (x i)))
  rw [sum_biUnion hd, deg, mul_sum]
  refine sum_le_sum fun E he => ?_
  obtain ⟨heH, hte⟩ := mem_filter.mp he
  have c : (E \ T).card = 2 := by rw [card_sdiff_of_subset hte, hc.1 E heH, ht]
  obtain ⟨i, j, hij, heq⟩ := card_eq_two.mp c
  rw [heq]
  simp [hij]
  nlinarith [sq_nonneg (x i - x j)]

theorem Adeg_three_le (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (x : V → ℝ) {E : Finset V} (he : E ∈ H) :
    Adeg H x 3 E ≤ 5 * ∑ i, x i ^ 2 := by
  have hh := sum_le_sum (s := E.powersetCard 3) fun T ht =>
    deg_three_half hc hu x (mem_powersetCard.mp ht).2
  rw [← mul_sum, sum_const, card_powersetCard, hc.1 E he, nsmul_eq_mul] at hh
  norm_num [Nat.choose] at hh
  unfold Adeg
  linarith

theorem Adeg_three_outside (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hx : ∀ i, 0 ≤ x i) {E : Finset V} (he : E ∈ H) :
    Adeg H x 3 E ≤ esym E 2 x + esym (univ \ E) 2 x := by
  rw [Adeg_eq_sum, ← add_sum_erase _ _ he,
    degPart_eq x (show (E ∩ E).card = 3 + 2 by rw [inter_self, hc.1 E he]),
    inter_self, (show E \ E = ∅ by simp), prod_empty, one_mul]
  refine add_le_add le_rfl ?_
  let L := (H.erase E).filter (fun F => (E ∩ F).card = 3)
  have drop : (∑ F ∈ L, degPart x 3 E F) = ∑ F ∈ H.erase E, degPart x 3 E F := by
    apply sum_filter_of_ne
    intro F hf hn
    obtain ⟨hne, hfH⟩ := mem_erase.mp hf
    have hi : (E ∩ F).card < 4 := lt_of_not_ge fun h => hne (hu E he F hfH h).symm
    by_contra h
    apply hn
    rw [degPart, powersetCard_eq_empty.mpr (by omega), sum_empty]
  have inj : Set.InjOn (fun F => F \ E) ↑L := by
    intro F hf G hg hfg
    apply hc.2 E he F (mem_erase.mp (mem_filter.mp hf).1).2
      G (mem_erase.mp (mem_filter.mp hg).1).2
    change F \ E = G \ E at hfg
    rw [union_comm E F, union_comm E G, ← sdiff_union_self_eq_union, hfg,
      sdiff_union_self_eq_union]
  have sub : L.image (fun F => F \ E) ⊆ (univ \ E).powersetCard 2 := by
    intro Q hq
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hq
    obtain ⟨hfe, hi⟩ := mem_filter.mp hf
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ F) (Subset.refl E), ?_⟩
    have := card_sdiff_add_card_inter F E
    rw [inter_comm F E, hi, hc.1 F (mem_erase.mp hfe).2] at this
    omega
  rw [← drop]
  unfold esym
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => prod_nonneg fun i _ => hx i))
  rw [sum_image inj]
  refine sum_le_sum fun F hf => ?_
  rw [degPart_eq x (show (E ∩ F).card = 3 + 0 from (mem_filter.mp hf).2),
    esym_zero, mul_one]

private theorem reciprocal_bound (hx : ∀ i, 0 < x i) (hp : 0 < poly H x) (j : ℕ) :
    avgE H x (fun E => ∑ T ∈ E.powersetCard j, (deg H x T)⁻¹) ≤
      esym univ j x / poly H x := by
  refine div_le_div_of_nonneg_right ?_ hp.le
  have swap : ∀ E : Finset V, (∏ i ∈ E, x i) * (∑ T ∈ E.powersetCard j, (deg H x T)⁻¹) =
      ∑ T ∈ (univ : Finset V).powersetCard j,
        if T ⊆ E then (∏ i ∈ E, x i) * (deg H x T)⁻¹ else 0 := by
    intro E
    rw [mul_sum, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext T
    simp [mem_powersetCard, and_comm]
  rw [sum_congr rfl fun E _ => swap E, sum_comm]
  refine sum_le_sum fun T _ => ?_
  rw [← sum_filter]
  have e : ∀ E ∈ H.filter (T ⊆ ·), (∏ i ∈ E, x i) * (deg H x T)⁻¹ =
      (∏ i ∈ E \ T, x i) * ((∏ i ∈ T, x i) * (deg H x T)⁻¹) := by
    intro E he
    rw [← mul_assoc, prod_sdiff (mem_filter.mp he).2]
  rw [sum_congr rfl e, ← sum_mul]
  change deg H x T * _ ≤ _
  by_cases h : deg H x T = 0
  · rw [h, zero_mul]
    exact prod_nonneg fun i _ => (hx i).le
  rw [mul_left_comm, mul_inv_cancel₀ h, mul_one]

/-- Complete a square for each subset before averaging. -/
private theorem young_degree {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (a y : ℝ) :
    2 * a * (h - y) - h * a ^ 2 * d⁻¹ ≤ (h - 2 * y) * d + (y ^ 2 / h) * d := by
  field_simp
  nlinarith [sq_nonneg ((h - y) * d - h * a)]

private theorem degree_weighted (hc : Canc H) (hx : ∀ i, 0 < x i)
    (hp : 0 < poly H x) {j : ℕ} (hj : Nat.choose 5 j = 10)
    {h : ℝ} (hh : 0 < h) (Y : Finset V → ℝ) (hy : avgE H x Y = 0) :
    100 * h * poly H x / esym univ j x ≤
      avgE H x (fun E => (h - 2 * Y E) * Adeg H x j E + (Y E ^ 2 / h) * Adeg H x j E) := by
  let a := 10 * poly H x / esym univ j x
  let R := fun E : Finset V => ∑ T ∈ E.powersetCard j, (deg H x T)⁻¹
  have pt : ∀ E ∈ H, 20 * a * (h - Y E) - h * a ^ 2 * R E ≤
      (h - 2 * Y E) * Adeg H x j E + (Y E ^ 2 / h) * Adeg H x j E := by
    intro E he
    have hb := sum_le_sum (s := E.powersetCard j) fun T ht =>
      young_degree (deg_pos_on hx he (mem_powersetCard.mp ht).1) hh a (Y E)
    rw [sum_sub_distrib, sum_const, card_powersetCard, hc.1 E he, hj, nsmul_eq_mul,
      ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hb
    norm_num at hb
    unfold R Adeg
    linarith
  refine le_trans ?_ (avgE_mono (fun i => (hx i).le) hp pt)
  rw [avgE_sub, avgE_mul_left, avgE_sub, avgE_const hp, hy, sub_zero, avgE_mul_left]
  have bound : avgE H x R ≤ esym univ j x / poly H x := reciprocal_bound hx hp j
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left bound
    (mul_nonneg hh.le (sq_nonneg a))) (20 * a * h))
  unfold a
  by_cases h0 : esym univ j x = 0
  · simp [h0]
  apply le_of_eq
  field_simp
  ring

/-- Cauchy lower bound for pairs and triples. -/
theorem Adeg_CS (hc : Canc H) (hx : ∀ i, 0 < x i) (hp : 0 < poly H x)
    {j : ℕ} (hj : Nat.choose 5 j = 10) :
    100 * poly H x / esym univ j x ≤ avgE H x (Adeg H x j) := by
  simpa using degree_weighted hc hx hp hj (show (0 : ℝ) < 1 by norm_num)
    (fun _ => 0) (avgE_const hp 0)

theorem degree_moment_G (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hx : ∀ i, 0 < x i) (hx1 : ∑ i, x i = 1) (hp : 0 < poly H x)
    {μ v : ℝ} (hm : avgE H x (fun E => ∑ i ∈ E, x i) = μ)
    (hv : avgE H x (fun E => ((∑ i ∈ E, x i) - μ) ^ 2) ≤ 5 * v) :
    100 * poly H x / esym univ 3 x ≤ esym univ 2 x - μ + μ ^ 2 + 5 * v := by
  let X := fun E : Finset V => ∑ i ∈ E, x i
  have pt : ∀ E ∈ H, Adeg H x 3 E ≤
      (esym univ 2 x - μ + μ ^ 2) + (2 * μ - 1) * (X E - μ) + (X E - μ) ^ 2 := by
    intro E he
    refine (Adeg_three_outside hc hu (fun i => (hx i).le) he).trans ?_
    have h1 := sum_sdiff (subset_univ E) (f := x)
    rw [hx1] at h1
    have h2 := sum_sdiff (subset_univ E) (f := fun i => x i ^ 2)
    have he2 := (newton E x).2.1
    have ho2 := (newton (univ \ E) x).2.1
    have hu2 := (newton univ x).2.1
    rw [hx1] at hu2
    rw [show (∑ i ∈ univ \ E, x i) = 1 - ∑ i ∈ E, x i by linarith] at ho2
    unfold X
    nlinarith
  refine (Adeg_CS hc hx hp (j := 3) (by decide)).trans
    ((avgE_mono (fun i => (hx i).le) hp pt).trans ?_)
  rw [avgE_add, avgE_add, avgE_const hp, avgE_mul_left, avgE_sub, avgE_const hp,
    show avgE H x X = μ from hm, sub_self, mul_zero, add_zero]
  exact add_le_add le_rfl hv

/-- The covariance loss is absorbed by the slack of the degree inequality. -/
theorem degree_cov_lower (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hx : ∀ i, 0 < x i) (hp : 0 < poly H x)
    {μ v : ℝ} (hm : avgE H x (fun E => ∑ i ∈ E, x i) = μ)
    (hv : avgE H x (fun E => ((∑ i ∈ E, x i) - μ) ^ 2) ≤ 5 * v)
    (hh : 0 < 1 - 2 * μ) :
    100 * poly H x / esym univ 2 x + 100 * (1 - 2 * μ) * poly H x / esym univ 3 x -
        25 * (∑ i, x i ^ 2) * v / (1 - 2 * μ) ≤
      avgE H x (fun E => Adeg H x 2 E + (1 - 2 * (∑ i ∈ E, x i)) * Adeg H x 3 E) := by
  let Y := fun E : Finset V => (∑ i ∈ E, x i) - μ
  let h := 1 - 2 * μ
  let s := ∑ i, x i ^ 2
  have hy : avgE H x Y = 0 := by
    unfold Y
    rw [avgE_sub, hm, avgE_const hp, sub_self]
  have p3 := degree_weighted hc hx hp (j := 3) (by decide) hh Y hy
  have pt : ∀ E ∈ H, (h - 2 * Y E) * Adeg H x 3 E + (Y E ^ 2 / h) * Adeg H x 3 E ≤
      (1 - 2 * (∑ i ∈ E, x i)) * Adeg H x 3 E + (5 * s / h) * (Y E ^ 2) := by
    intro E he
    rw [show h - 2 * Y E = 1 - 2 * (∑ i ∈ E, x i) by unfold h Y; ring]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (Adeg_three_le hc hu x he)
      (div_nonneg (sq_nonneg _) hh.le)).trans ?_
    unfold s h
    exact le_of_eq (by ring)
  have b := p3.trans (avgE_mono (fun i => (hx i).le) hp pt)
  rw [avgE_add, avgE_mul_left] at b
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have bc : (5 * s / h) * avgE H x (fun E => Y E ^ 2) ≤ 25 * s * v / h := by
    refine (mul_le_mul_of_nonneg_left hv (div_nonneg (mul_nonneg (by norm_num) hs) hh.le)).trans ?_
    unfold h
    exact le_of_eq (by ring)
  have p2 := Adeg_CS hc hx hp (j := 2) (by decide)
  rw [avgE_add]
  unfold s h Y at *
  linarith

end CancellativeFive.Weighted
