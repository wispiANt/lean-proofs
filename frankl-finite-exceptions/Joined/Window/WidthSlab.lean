module

public import Mathlib.Data.Nat.Choose.Cast
public import Joined.Window.Ranks

@[expose] public section

open Finset

namespace Window

/-- Count pairs consisting of a sample and an (h)-set of sampled slab labels.
This yields both factorial moments needed for the width-change coupling. -/
theorem slab_binomial_moment {α : Type*} [DecidableEq α]
    {population slab : Finset α} (hSlab : slab ⊆ population) {k h : ℕ} (hh : h ≤ k) :
    (∑ X ∈ population.powersetCard k, ((slab ∩ X).card).choose h) =
      slab.card.choose h * (population.card - h).choose (k - h) := by
  classical
  calc
    _ = ∑ X ∈ population.powersetCard k,
          ∑ T ∈ slab.powersetCard h, if T ⊆ X then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro X _
      rw [sum_boole]
      have hFilter : (slab.powersetCard h).filter (· ⊆ X) =
          (slab ∩ X).powersetCard h := by
        ext T
        simp only [mem_filter, mem_powersetCard, subset_inter_iff]
        tauto
      rw [hFilter, card_powersetCard, Nat.cast_id]
    _ = ∑ T ∈ slab.powersetCard h,
          ∑ X ∈ population.powersetCard k, if T ⊆ X then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      calc
        _ = ∑ _T ∈ slab.powersetCard h,
              (population.card - h).choose (k - h) := by
          apply sum_congr rfl
          intro T hT
          obtain ⟨hSub, hCard⟩ := mem_powersetCard.mp hT
          rw [sum_boole, card_filter_powersetCard_subset T population k
            (hSub.trans hSlab) (hCard ▸ hh), hCard, Nat.cast_id]
        _ = _ := by simp

/-- The centered square cost of a slab count under uniform sampling. -/
theorem slab_variance_le {α : Type*} [DecidableEq α]
    {population slab : Finset α} (hSlab : slab ⊆ population)
    {k : ℕ} (hk : 2 ≤ k) (hPop : k ≤ population.card) :
    let μ := (slab.card : ℝ) * k / population.card
    (∑ X ∈ population.powersetCard k, (((slab ∩ X).card : ℝ) - μ)^2) ≤
      (population.powersetCard k).card * μ := by
  classical
  let samples := population.powersetCard k
  let n : ℝ := population.card
  let b : ℝ := slab.card
  let x (X : Finset α) : ℝ := (slab ∩ X).card
  let μ := b * k / n
  change (∑ X ∈ samples, (x X - μ)^2) ≤ (samples.card : ℝ) * μ
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < population.card by omega)
  have hn1 : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (hk.trans hPop)
    linarith
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hk' : (k : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hPop
  have hb' : b ≤ n := by dsimp [b, n]; exact_mod_cast card_le_card hSlab
  have card_one : (∑ X ∈ samples, x X) = (samples.card : ℝ) * μ := by
    have h := slab_binomial_moment hSlab (show 1 ≤ k by omega)
    simp only [Nat.choose_one_right] at h
    have hRe : (∑ X ∈ samples, x X) =
        b * ((population.card - 1).choose (k - 1) : ℝ) := by
      dsimp [samples, x, b]
      exact_mod_cast h
    have hChoose := Nat.choose_mul (n := population.card) (show 1 ≤ k by omega)
    simp only [Nat.choose_one_right] at hChoose
    have hChooseRe : (samples.card : ℝ) * k = n *
        ((population.card - 1).choose (k - 1) : ℝ) := by
      dsimp [n, samples]
      rw [card_powersetCard]
      exact_mod_cast hChoose
    rw [hRe]
    unfold μ
    field_simp
    linear_combination -b * hChooseRe
  have card_two : (∑ X ∈ samples, x X * (x X - 1)) =
      (samples.card : ℝ) * (b * (b - 1) * k * (k - 1) / (n * (n - 1))) := by
    have h := slab_binomial_moment hSlab hk
    have hRe : (∑ X ∈ samples, ((slab ∩ X).card.choose 2 : ℝ)) =
        (slab.card.choose 2 : ℝ) * ((population.card - 2).choose (k - 2) : ℝ) := by
      exact_mod_cast h
    simp only [Nat.cast_choose_two] at hRe
    change (∑ X ∈ samples, x X * (x X - 1) / 2) =
      b * (b - 1) / 2 * ((population.card - 2).choose (k - 2) : ℝ) at hRe
    rw [← sum_div] at hRe
    have hChoose := Nat.choose_mul (n := population.card) hk
    have hChooseRe : (samples.card : ℝ) * (k.choose 2 : ℝ) =
        (population.card.choose 2 : ℝ) * ((population.card - 2).choose (k - 2) : ℝ) := by
      dsimp [samples]
      rw [card_powersetCard]
      exact_mod_cast hChoose
    simp only [Nat.cast_choose_two] at hChooseRe
    change (samples.card : ℝ) * ((k : ℝ) * (k - 1) / 2) =
      n * (n - 1) / 2 * ((population.card - 2).choose (k - 2) : ℝ) at hChooseRe
    field_simp
    linear_combination 2 * (n * (n - 1)) * hRe - 2 * b * (b - 1) * hChooseRe
  have hFactor : b * (b - 1) * k * (k - 1) / (n * (n - 1)) ≤ μ^2 := by
    by_cases hb₀ : slab.card = 0
    · simp [μ, b, hb₀]
    have hb1 : 1 ≤ b := by dsimp [b]; exact_mod_cast (show 1 ≤ slab.card by omega)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hR (y : ℝ) (hy : y ≤ n) : (y - 1) / (n - 1) ≤ y / n := by
      rw [div_le_div_iff₀ hn1 hn]
      nlinarith
    have hB : (b - 1) / (n - 1) ≤ b / n := hR b hb'
    have hK : (k : ℝ) - 1 ≤ k := by linarith
    have hK₀ : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr hk1
    have hProduct := mul_le_mul hB hK hK₀ (div_nonneg hb hn.le)
    have hMean : 0 ≤ μ := div_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) hn.le
    calc
      _ = μ * (((b - 1) / (n - 1)) * ((k : ℝ) - 1)) := by
        dsimp [μ]
        field_simp
      _ ≤ μ * (b / n * k) := mul_le_mul_of_nonneg_left hProduct hMean
      _ = μ^2 := by dsimp [μ]; ring
  calc
    _ = (∑ X ∈ samples, x X * (x X - 1)) +
        (1 - 2 * μ) * (∑ X ∈ samples, x X) + (samples.card : ℝ) * μ^2 := by
      have hConst : (∑ _X ∈ samples, μ^2) = (samples.card : ℝ) * μ^2 := by simp
      rw [← hConst, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro X _
      ring
    _ ≤ _ := by
      rw [card_one, card_two]
      have h := mul_le_mul_of_nonneg_left hFactor (Nat.cast_nonneg samples.card)
      nlinarith


/-- Bound the conditional variance of a slab in the inside part of a rank. -/
theorem rank_slab_variance_inside {a : Parameters} (b : Split a) {k l : ℕ}
    (hd : k + l = a.d) {slab : Row a.n} (hSlab : slab ⊆ initialSegment a.n b.m)
    (hSize : 2 ≤ k) (hPop : k ≤ (initialSegment a.n b.m).card) :
    let μ := (slab.card : ℝ) * k / (initialSegment a.n b.m).card
    (∑ X ∈ b.rank ((k : ℤ) - b.K), (((slab ∩ X).card : ℝ) - μ)^2) ≤
      (b.rank ((k : ℤ) - b.K)).card * μ := by
  classical
  let I := initialSegment a.n b.m
  let T := I.powersetCard k ×ˢ Iᶜ.powersetCard l
  let μ : ℝ := slab.card * k / (I).card
  change (∑ X ∈ b.rank ((k : ℤ) - b.K), (((slab ∩ X).card : ℝ) - μ)^2) ≤ _
  rw [sum_rank b k l hd]
  change (∑ p ∈ T, (((slab ∩ (p.1 ∪ p.2)).card : ℝ) - μ)^2) ≤ _
  have hCut (p : Row a.n × Row a.n) (hp : p ∈ T) : slab ∩ (p.1 ∪ p.2) = slab ∩ p.1 := by
    have hOther := (mem_powersetCard.mp ((mem_product.mp hp).2)).1
    have hEmpty : slab ∩ p.2 = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono hSlab hOther)
    rw [inter_union_distrib_left, hEmpty, union_empty]
  have hEq : (∑ p ∈ T, (((slab ∩ (p.1 ∪ p.2)).card : ℝ) - μ)^2) =
      ∑ p ∈ T, (((slab ∩ p.1).card : ℝ) - μ)^2 := by
    apply sum_congr rfl
    intro p hp
    rw [hCut p hp]
  have hCard : (b.rank ((k : ℤ) - b.K)).card = T.card := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
      (sum_rank b k l hd (fun _ => (1 : ℕ)))
  rw [hEq, hCard]
  unfold T
  rw [sum_product, card_product]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  have h := slab_variance_le hSlab hSize hPop
  rw [mul_comm ((I.powersetCard k).card : ℝ) ((Iᶜ.powersetCard l).card : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- Bound the conditional variance of a slab in the outside part of a rank. -/
theorem rank_slab_variance_outside {a : Parameters} (b : Split a) {k l : ℕ}
    (hd : k + l = a.d) {slab : Row a.n} (hSlab : slab ⊆ (initialSegment a.n b.m)ᶜ)
    (hSize : 2 ≤ l) (hPop : l ≤ ((initialSegment a.n b.m)ᶜ).card) :
    let μ := (slab.card : ℝ) * l / ((initialSegment a.n b.m)ᶜ).card
    (∑ X ∈ b.rank ((k : ℤ) - b.K), (((slab ∩ X).card : ℝ) - μ)^2) ≤
      (b.rank ((k : ℤ) - b.K)).card * μ := by
  classical
  let I := initialSegment a.n b.m
  let T := I.powersetCard k ×ˢ Iᶜ.powersetCard l
  let μ : ℝ := slab.card * l / (Iᶜ).card
  change (∑ X ∈ b.rank ((k : ℤ) - b.K), (((slab ∩ X).card : ℝ) - μ)^2) ≤ _
  rw [sum_rank b k l hd]
  change (∑ p ∈ T, (((slab ∩ (p.1 ∪ p.2)).card : ℝ) - μ)^2) ≤ _
  have hCut (p : Row a.n × Row a.n) (hp : p ∈ T) : slab ∩ (p.1 ∪ p.2) = slab ∩ p.2 := by
    have hOther := (mem_powersetCard.mp ((mem_product.mp hp).1)).1
    have hEmpty : slab ∩ p.1 = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono hSlab hOther)
    rw [inter_union_distrib_left, hEmpty, empty_union]
  have hEq : (∑ p ∈ T, (((slab ∩ (p.1 ∪ p.2)).card : ℝ) - μ)^2) =
      ∑ p ∈ T, (((slab ∩ p.2).card : ℝ) - μ)^2 := by
    apply sum_congr rfl
    intro p hp
    rw [hCut p hp]
  have hCard : (b.rank ((k : ℤ) - b.K)).card = T.card := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
      (sum_rank b k l hd (fun _ => (1 : ℕ)))
  rw [hEq, hCard]
  unfold T
  rw [sum_product_right, card_product]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  have h := slab_variance_le hSlab hSize hPop
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- On adding a slab to the prefix, the offset changes by its sampled
count minus the increase in the rank parameter. -/
theorem offset_add_slab (a : Parameters) (K v : ℕ) (X : Row a.n) :
    let old := Split.pure a K
    let new := Split.pure a (K + v)
    let slab := initialSegment a.n new.m \ initialSegment a.n old.m
    new.offset X - old.offset X = ((slab ∩ X).card : ℤ) - v := by
  let old := Split.pure a K
  let new := Split.pure a (K + v)
  let A := initialSegment a.n old.m
  let B := initialSegment a.n new.m
  have hAB : A ⊆ B := by
    intro x hx
    have hw : old.m ≤ new.m := by
      change a.t + a.r * K ≤ a.t + a.r * (K + v)
      rw [Nat.mul_add]
      omega
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.trans_le hw⟩
  have hEq : (X ∩ B) \ A = (B \ A) ∩ X := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have hI : (X ∩ B) ∩ A = X ∩ A := by
    rw [inter_assoc, inter_eq_right.mpr hAB]
  have hCard := card_sdiff_add_card_inter (X ∩ B) A
  rw [hEq, hI] at hCard
  change (((X ∩ B).card : ℤ) - ((K + v : ℕ) : ℤ)) -
    (((X ∩ A).card : ℤ) - K) = ((((B \ A) ∩ X).card : ℕ) : ℤ) - v
  omega

/-- The exceptional rows of a rank have conditional mass bounded by the
centered square cost divided by the square of the required deviation. -/
theorem slab_deviation_count {α : Type*} [DecidableEq α] (sample : Finset (Finset α))
    (slab : Finset α) (μ R : ℝ) (hR : 0 ≤ R) :
    ((sample.filter (fun X => R ≤ |((slab ∩ X).card : ℝ) - μ|)).card : ℝ) * R^2 ≤
      ∑ X ∈ sample, (((slab ∩ X).card : ℝ) - μ)^2 := by
  classical
  let E := sample.filter (fun X => R ≤ |((slab ∩ X).card : ℝ) - μ|)
  change (E.card : ℝ) * R^2 ≤ _
  calc
    _ = ∑ _X ∈ E, R^2 := by simp
    _ ≤ ∑ X ∈ E, (((slab ∩ X).card : ℝ) - μ)^2 := by
      apply sum_le_sum
      intro X hX
      have h := (mem_filter.mp hX).2
      have hh := pow_le_pow_left₀ hR h 2
      simpa only [sq_abs] using hh
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The slab mean differs from the width increment only by the rate error
and the offset correction in the source part. -/
theorem slab_mean_bounds {m k q v z : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hv : 0 ≤ v) (hq : 0 ≤ q) (hRate : q * k / m ≤ 2) (hz : |z| ≤ k / 2) :
    let μ := q * v * (k + z) / m
    |μ - v| ≤ v * (|q * k / m - 1| + 2 * |z| / k) ∧ μ ≤ 3 * v := by
  let p := q * k / m
  let μ := q * v * (k + z) / m
  change |μ - v| ≤ v * (|p - 1| + 2 * |z| / k) ∧ μ ≤ 3 * v
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hq hk.le) hm.le
  have hUp : p ≤ 2 := hRate
  have hFormula : μ = v * (p + p * (z / k)) := by
    dsimp [μ, p]
    field_simp
  have hOffset : |p * (z / k)| ≤ 2 * |z| / k := by
    rw [abs_mul, abs_of_nonneg hp, abs_div, abs_of_pos hk, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hUp (abs_nonneg _)) hk.le
  constructor
  · rw [hFormula, ← mul_sub_one, abs_mul, abs_of_nonneg hv]
    apply mul_le_mul_of_nonneg_left _ hv
    rw [show p + p * (z / k) - 1 = (p - 1) + p * (z / k) by ring]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) hOffset)
  · rw [hFormula]
    have hCorr : p * (z / k) ≤ 1 := by
      have hCorr' : 2 * |z| / k ≤ 1 := (div_le_one hk).mpr (by linarith only [hz])
      exact (le_abs_self _).trans (hOffset.trans hCorr')
    have hSum : p + p * (z / k) ≤ 3 := by linarith only [hUp, hCorr]
    simpa only [mul_comm v (3 : ℝ)] using mul_le_mul_of_nonneg_left hSum hv

/-- The variance estimate controls crossing the block boundary even when
the conditional slab mean differs slightly from the width increment. -/
theorem slab_crossing_bound {α : Type*} [DecidableEq α] (sample : Finset (Finset α))
    (slab : Finset α) (μ v R : ℝ) (hR : 0 ≤ R) (hMean : |μ - v| ≤ R / 2)
    (hCost : (∑ X ∈ sample, (((slab ∩ X).card : ℝ) - μ)^2) ≤ sample.card * μ) :
    ((sample.filter (fun X => R ≤ |((slab ∩ X).card : ℝ) - v|)).card : ℝ) *
      R^2 ≤ 4 * sample.card * μ := by
  classical
  let crossing := sample.filter (fun X => R ≤ |((slab ∩ X).card : ℝ) - v|)
  let deviation := sample.filter (fun X => R / 2 ≤ |((slab ∩ X).card : ℝ) - μ|)
  have hSub : crossing ⊆ deviation := by
    intro X hX
    obtain ⟨hIn, hFar⟩ := mem_filter.mp hX
    apply mem_filter.mpr
    refine ⟨hIn, ?_⟩
    have hTriangle := abs_sub_le (((slab ∩ X).card : ℝ)) μ v
    linarith
  have hCard : (crossing.card : ℝ) ≤ deviation.card := by
    exact_mod_cast card_le_card hSub
  have h := (slab_deviation_count sample slab μ (R / 2) (by positivity)).trans hCost
  change (deviation.card : ℝ) * (R / 2)^2 ≤ sample.card * μ at h
  have hCross := (mul_le_mul_of_nonneg_right hCard (sq_nonneg (R / 2))).trans h
  change (crossing.card : ℝ) * R^2 ≤ _
  linarith only [show (crossing.card : ℝ) * R^2 = 4 * ((crossing.card : ℝ) * (R/2)^2) by ring, hCross]

end Window
