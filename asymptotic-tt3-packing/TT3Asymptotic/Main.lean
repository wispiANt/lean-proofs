module

public import TT3Asymptotic.Averaging
public import LeanPool.AsymptoticTrianglePacking.Internal.WeightedBoundedEdges

public section

/-!
# From the averaged packing to arc-disjoint triples

The hypergraph has the ordered pairs of vertices as its points and the arc sets of transitive
triples as its edges. Two different arcs determine the vertex set of a triple through them, so the
averaged packing has small weighted codegrees. The weighted nibble
`Nibble.fracNibble_leUniform` then gives the integral packing.
-/

namespace TT3Asymptotic

open Finset

variable {n : ℕ}

lemma card_arcs_le (t : Fin n × Fin n × Fin n) : (arcs t).card ≤ 3 := card_le_three

/-- Two different arcs of a triple contain all of its vertices. -/
lemma mem_of_two_arcs {x z : Fin n × Fin n} (hxz : x ≠ z) {t : Fin n × Fin n × Fin n}
    (hx : x ∈ arcs t) (hz : z ∈ arcs t) :
    t ∈ (({x.1, x.2, z.1, z.2} : Finset (Fin n)) ×ˢ
      (({x.1, x.2, z.1, z.2} : Finset (Fin n)) ×ˢ ({x.1, x.2, z.1, z.2} : Finset (Fin n)))) := by
  simp only [arcs, mem_insert, mem_singleton] at hx hz
  simp only [mem_product, mem_insert, mem_singleton]
  rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> simp_all

lemma card_two_arcs_le {x z : Fin n × Fin n} (hxz : x ≠ z) :
    (univ.filter fun t : Fin n × Fin n × Fin n => x ∈ arcs t ∧ z ∈ arcs t).card ≤ 64 := by
  have h4 : ({x.1, x.2, z.1, z.2} : Finset (Fin n)).card ≤ 4 := card_le_four
  refine (card_le_card (fun t ht => mem_of_two_arcs hxz
    (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2)).trans ?_
  rw [card_product, card_product]
  calc _ ≤ 4 * (4 * 4) := Nat.mul_le_mul h4 (Nat.mul_le_mul h4 h4)
    _ = 64 := by norm_num

/-- **Rounding.** A fractional packing of transitive triples with small single weights yields an
integral packing of nearly the same size. -/
theorem round_packing (β : ℝ) (hβ : 0 < β) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (adj : Fin n → Fin n → Prop)
      (w : Fin n × Fin n × Fin n → ℝ) (κ : ℝ),
      (∀ t, 0 ≤ w t) → (∀ t, ¬ TT adj t → w t = 0) →
      (∀ x, ∑ t ∈ univ.filter (fun t => x ∈ arcs t), w t ≤ 1) →
      (∀ t, w t ≤ κ) → 0 ≤ κ → 64 * κ ≤ γ →
      ∃ P : Finset (Fin n × Fin n × Fin n), IsTT3Packing adj P ∧
        (1 - β) * (∑ t, w t) - β * (n : ℝ) ^ 2 - C ≤ (P.card : ℝ) := by
  classical
  obtain ⟨γ, hγ, C, hC, H⟩ := Nibble.fracNibble_leUniform 3 (by norm_num) β hβ
  refine ⟨γ, hγ, C, hC, ?_⟩
  intro n adj w κ hw0 hwT hload hκ hκ0 hκγ
  let S : Finset (Fin n × Fin n × Fin n) := univ.filter (TT adj)
  let K : Finset (Finset (Fin n × Fin n)) := S.image arcs
  let W : Finset (Fin n × Fin n) → ℝ := fun T => ∑ t ∈ S.filter (fun t => arcs t = T), w t
  -- sums of `W` over edges with a property are sums of `w` over triples with that property
  have hsum : ∀ (p : Finset (Fin n × Fin n) → Prop) [DecidablePred p],
      ∑ T ∈ K.filter p, W T = ∑ t ∈ univ.filter (fun t => p (arcs t)), w t := by
    intro p _
    have h1 : ∑ T ∈ K.filter p, W T = ∑ t ∈ S.filter (fun t => p (arcs t)), w t := by
      rw [← sum_fiberwise_of_maps_to (s := S.filter (fun t => p (arcs t))) (t := K.filter p)
        (g := arcs)]
      · refine sum_congr rfl fun T hT => ?_
        refine sum_congr ?_ fun _ _ => rfl
        ext t
        simp only [mem_filter]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨⟨h, (mem_filter.mp hT).2⟩, rfl⟩
        · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · intro t ht
        rw [mem_filter] at ht
        exact mem_filter.mpr ⟨mem_image_of_mem _ ht.1, ht.2⟩
    rw [h1]
    refine sum_subset (fun t ht => ?_) (fun t ht ht' => hwT t fun h => ht' ?_)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, (mem_filter.mp ht).2⟩
  obtain ⟨M, hM, hcard⟩ := H K W
    (by
      intro T hT
      obtain ⟨t, _, rfl⟩ := mem_image.mp hT
      exact ⟨⟨(t.1, t.2.1), by simp [arcs]⟩, card_arcs_le t⟩)
    (fun T => sum_nonneg fun t _ => hw0 t)
    (by
      intro x
      have := hsum (fun T => x ∈ T)
      unfold Nibble.Slack.wLoad
      rw [this]; exact hload x)
    (by
      intro x z hxz
      rw [hsum (fun T => x ∈ T ∧ z ∈ T)]
      refine le_trans (sum_le_card_nsmul _ _ κ fun t _ => hκ t) (le_trans ?_ hκγ)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_two_arcs_le hxz) hκ0)
  -- choose a triple for every edge of the matching
  have hch : ∀ T : {T // T ∈ M}, ∃ t : Fin n × Fin n × Fin n, TT adj t ∧ arcs t = T.1 := by
    rintro ⟨T, hT⟩
    obtain ⟨t, ht, h⟩ := mem_image.mp (hM.subset hT)
    exact ⟨t, (mem_filter.mp ht).2, h⟩
  choose g hg using hch
  have hinj : Function.Injective g := by
    intro T T' h
    exact Subtype.ext (by rw [← (hg T).2, ← (hg T').2, h])
  refine ⟨M.attach.image g, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨T, _, rfl⟩ := mem_image.mp ht
    exact (hg T).1
  · intro t ht t' ht' htt
    obtain ⟨T, _, rfl⟩ := mem_image.mp (mem_coe.mp ht)
    obtain ⟨T', _, rfl⟩ := mem_image.mp (mem_coe.mp ht')
    show Disjoint (arcs (g T)) (arcs (g T'))
    rw [(hg T).2, (hg T').2]
    exact hM.disjoint T.1 T.2 T'.1 T'.2 fun h => htt (by rw [Subtype.ext h])
  · rw [card_image_of_injective _ hinj, card_attach]
    have e1 : ∑ T ∈ K, W T = ∑ t, w t := by
      have := hsum (fun _ => True)
      simpa using this
    have e2 : (Fintype.card (Fin n × Fin n) : ℝ) = (n : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [e1, e2] at hcard
    exact hcard

/-- **Yuster's conjecture, asymptotic form.** -/
theorem asymptotic_packing (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ adj : Fin n → Fin n → Prop, IsTournament adj →
      ∃ P : Finset (Fin n × Fin n × Fin n), IsTT3Packing adj P ∧
        (n : ℝ) ^ 2 / 6 - ε * (n : ℝ) ^ 2 ≤ (P.card : ℝ) := by
  set β : ℝ := min (ε / 4) (1 / 2) with hβdef
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have hβε : β ≤ ε / 4 := min_le_left _ _
  have hβ1 : β ≤ 1 / 2 := min_le_right _ _
  obtain ⟨γ, hγ, C, hC, H⟩ := round_packing β hβ
  -- the sample size
  obtain ⟨s, hs⟩ := exists_nat_ge (4 / ε + 4)
  have hsR : (4 : ℝ) ≤ s := by
    have : 0 < 4 / ε := by positivity
    linarith
  have hs3 : 3 ≤ s := by
    have : (3 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hs1 : (0 : ℝ) < s - 1 := by linarith
  have hsε : 1 / ((s : ℝ) - 1) ≤ ε / 4 := by
    rw [div_le_div_iff₀ hs1 (by norm_num)]
    have : 4 / ε ≤ (s : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  -- the order threshold
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge
    (1 + 64 * (s : ℝ) ^ 2 / ((s - 1) * γ) + 4 * (s : ℝ) ^ 2 / ε + 4 * C / ε)
  refine ⟨n₀, fun n hn adj hT => ?_⟩
  have hnn : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have p1 : 0 ≤ 64 * (s : ℝ) ^ 2 / ((s - 1) * γ) := by positivity
  have p2 : 0 ≤ 4 * (s : ℝ) ^ 2 / ε := by positivity
  have p3 : 0 ≤ 4 * C / ε := by positivity
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hnpos
  have b1 : 64 * ((s : ℝ) ^ 2 / ((s - 1) * n)) ≤ γ := by
    have h : 64 * (s : ℝ) ^ 2 / ((s - 1) * γ) ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have b2 : (s : ℝ) ^ 2 / n ≤ ε / 4 := by
    have h : 4 * (s : ℝ) ^ 2 / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at h
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    linarith
  have b3 : C ≤ ε / 4 * (n : ℝ) ^ 2 := by
    have h : 4 * C / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at h
    nlinarith [mul_nonneg hε.le (mul_nonneg hnpos.le (sub_nonneg.mpr hn1))]
  obtain ⟨w, w0, wT, wl, wκ, wtot⟩ := exists_spread_packing hs3 hnN adj hT
  obtain ⟨P, hP, hcard⟩ := H n adj w _ w0 wT wl wκ (by positivity) b1
  refine ⟨P, hP, le_trans ?_ hcard⟩
  -- arithmetic
  set y : ℝ := 1 / ((s : ℝ) - 1) with hy
  set z : ℝ := (s : ℝ) ^ 2 / n with hz
  have hy0 : 0 ≤ y := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hrew : (n : ℝ) ^ 2 * ((s : ℝ) - 3) / (6 * (s - 1)) = (n : ℝ) ^ 2 / 6 * (1 - 2 * y) := by
    rw [hy]; field_simp; ring
  rw [hrew] at wtot
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by positivity
  have hprod : 1 - 2 * y - z - β ≤ (1 - β) * ((1 - 2 * y) * (1 - z)) := by
    have hy2 : 2 * y ≤ 1 := by
      have : y ≤ 1 / 3 := by
        rw [hy, div_le_div_iff₀ hs1 (by norm_num)]; linarith
      linarith
    nlinarith [mul_nonneg hy0 hz0, mul_nonneg hβ.le hz0, mul_nonneg hβ.le (sub_nonneg.mpr hy2),
      mul_nonneg hβ.le hy0, mul_nonneg (mul_nonneg hβ.le hz0) (sub_nonneg.mpr hy2)]
  have hmain : (n : ℝ) ^ 2 / 6 * (1 - 2 * y - z - β) ≤ (1 - β) * ∑ t, w t := by
    calc (n : ℝ) ^ 2 / 6 * (1 - 2 * y - z - β)
        ≤ (n : ℝ) ^ 2 / 6 * ((1 - β) * ((1 - 2 * y) * (1 - z))) :=
          mul_le_mul_of_nonneg_left hprod hn2
      _ = (1 - β) * ((n : ℝ) ^ 2 / 6 * (1 - 2 * y) * (1 - z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left wtot (by linarith)
  have hN2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsε hN2, mul_le_mul_of_nonneg_left b2 hN2,
    mul_le_mul_of_nonneg_left hβε hN2]

end TT3Asymptotic
