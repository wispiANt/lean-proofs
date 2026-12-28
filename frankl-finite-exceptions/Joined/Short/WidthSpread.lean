module

public import Joined.Window.WidthChange

@[expose] public section

/-! A change of the pure width moves the offset of a rank by a slab count.
Adapted from `Window.width_middle_band` of the frame, for both signs of the
offset and with an explicit deviation. -/

open Finset Filter Window
open scoped Topology

namespace WindowShort

private theorem band_mean {m k r v j H A C : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hH : 0 < H) (hA : 0 < A) (hC : 0 < C)
    (hRate : |r * k / m - 1| ≤ C * H) (hInv : 1 / k ≤ C * H^2)
    (hj : |j| ≤ A / H) (hSmall : (A + 1) * C * H ≤ 1/2) :
    |j| ≤ k / 2 ∧ |r * v * (k + j) / m - v| ≤ (C + 2 * A * C) * (v * H) ∧
      r * v * (k + j) / m ≤ 3 * v := by
  have hUp : r * k / m ≤ 2 := by
    have h := (le_abs_self (r * k / m - 1)).trans hRate
    nlinarith only [h, hSmall, mul_nonneg (mul_nonneg hA.le hC.le) hH.le]
  have hjk : |j| / k ≤ A * C * H := calc
    _ = (H * |j|) * (1 / k) / H := by field_simp
    _ ≤ A * (C * H^2) / H := by
      have hj' : H * |j| ≤ A := by linarith only [(le_div_iff₀ hH).mp hj]
      exact div_le_div_of_nonneg_right (mul_le_mul hj' hInv (by positivity) hA.le) hH.le
    _ = _ := by field_simp
  have hjHalf : |j| ≤ k / 2 := by
    have h := (div_le_iff₀ hk).mp (hjk.trans (by
      nlinarith only [hSmall, mul_nonneg hC.le hH.le] : A * C * H ≤ 1/2))
    linarith only [h]
  have h := slab_mean_bounds hm hk hv hr hUp hjHalf
  refine ⟨hjHalf, h.1.trans ?_, h.2⟩
  have hCorr := mul_le_mul_of_nonneg_left hjk (show (0 : ℝ) ≤ 2 by norm_num)
  have hBound : |r * k / m - 1| + 2 * |j| / k ≤ C * H + 2 * (A * C * H) := by
    simpa only [mul_div_assoc] using add_le_add hRate hCorr
  refine (mul_le_mul_of_nonneg_left hBound hv).trans (le_of_eq (by ring))

/-- Chebyshev for the slab count, in density form. -/
theorem slab_density {a : Parameters} {b : Split a} {j : ℤ} {slab : Row a.n} {μ v R : ℝ}
    (hR : 0 < R) (hMean : |μ - v| ≤ R / 2) (hμ : μ ≤ 3 * v) (hv : 0 ≤ v)
    (hCost : (∑ X ∈ b.rank j, (((slab ∩ X).card : ℝ) - μ)^2) ≤ (b.rank j).card * μ) :
    density (b.rank j) (fun X => R ≤ |((slab ∩ X).card : ℝ) - v|) ≤ 12 * v / R^2 := by
  have h := slab_crossing_bound (b.rank j) slab μ v R hR.le hMean hCost
  unfold density
  by_cases hc : ((b.rank j).card : ℝ) = 0
  · rw [hc, div_zero]; positivity
  · have hp : 0 < ((b.rank j).card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc)
    rw [div_le_div_iff₀ hp (by positivity)]
    have := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 4 * ((b.rank j).card : ℝ) by positivity)
    linarith

theorem density_congr {Ω : Type*} {S : Finset Ω} {E F : Ω → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ x ∈ S, E x ↔ F x) : density S E = density S F := by
  unfold density
  rw [filter_congr h]

set_option maxHeartbeats 800000 in
/-- Uniformly over the ranks `|j| ≤ A / H`, the offset at the other width differs
from `j` by at least `R` with probability at most `12 |K' - K| / R²`. -/
theorem width_spread {s : Sequence} (hs : s.Base) {K K' : ℕ → ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hP : PureWidths s K) (hP' : PureWidths s K') (hA : AssumptionA s K c₁)
    {A : ℝ} (hApos : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop, ∀ j : ℤ,
      let b := Split.pure (s.params i) (K i)
      let b' := Split.pure (s.params i) (K' i)
      |(j : ℝ)| ≤ A / b.H → ∀ R : ℝ, 0 < R → D * (|(K' i : ℝ) - K i| * b.H) ≤ R →
        density (b.rank j) (fun X => R ≤ |(b'.offset X : ℝ) - j|) ≤
          12 * |(K' i : ℝ) - K i| / R^2 := by
  obtain ⟨hHT, hScale⟩ := central_scale hs hP hA
  have hL := log_odds_rate hs hP hA
  have hRates := pure_width_rates_pos hs hP
  let C := max 2 (1 / c₁)
  have hC2 : (2 : ℝ) ≤ C := le_max_left _ _
  have hC : 0 < C := by linarith
  let D := 2 * (C + 2 * A * C)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  have hSmall : 0 < (1/2 : ℝ) / ((A + 1) * C) := by positivity
  filter_upwards [hScale, hP, hP', hA.2.1, hRates, hL.eventually
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)), hHT.eventually (gt_mem_nhds hSmall),
    hA.1.eventually_ge_atTop 4, hA.1.eventually_ge_atTop ⌈(4 : ℝ) / c₁⌉₊] with
      i hSc hi hi' hG hRate hL hSmall hLarge hLargeG j
  let a := s.params i
  let B := Split.pure a (K i)
  let B' := Split.pure a (K' i)
  intro b b' hjAbs R hR hRv
  change |(j : ℝ)| ≤ A / B.H at hjAbs
  change D * (|(K' i : ℝ) - K i| * B.H) ≤ R at hRv
  change density (B.rank j) (fun X => R ≤ |(B'.offset X : ℝ) - j|) ≤ _
  by_cases hjE : (B.rank j).Nonempty
  swap
  · have : B.rank j = ∅ := not_nonempty_iff_eq_empty.mp hjE
    rw [this]; simp [density]; positivity
  obtain ⟨k, l, hd, hkEq, hlEq, hkPop, hlPop⟩ := rank_population_parameters B hi.1 hi.2.le hjE
  have hH : 0 < B.H := hSc.1
  have hKpos : (0 : ℝ) < B.K := by exact_mod_cast (show 0 < K i by omega)
  have hKbig : (4 : ℝ) ≤ B.K := by exact_mod_cast hLarge
  change c₁ * (B.K : ℝ) ≤ B.g at hG
  have hgpos : (0 : ℝ) < B.g := (mul_pos hc₁ hKpos).trans_le hG
  have hGbig : (4 : ℝ) ≤ B.g := by
    have h := (Nat.le_ceil ((4 : ℝ) / c₁)).trans
      (show (⌈(4 : ℝ) / c₁⌉₊ : ℝ) ≤ B.K by exact_mod_cast hLargeG)
    have h' := (div_le_iff₀ hc₁).mp h
    linarith
  have hSmall' : (A + 1) * C * B.H ≤ 1/2 := by
    have h := (lt_div_iff₀ (show 0 < (A + 1) * C by positivity)).mp hSmall
    change B.H * _ < _ at h
    linarith only [h]
  have hInvP : 1 / B.P ≤ B.H := le_add_of_nonneg_left hSc.2.1
  have hPpos : 0 < B.P := hSc.2.2.1
  have hSq : 1 / (B.K : ℝ) ≤ B.H^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / B.P) hInvP 2
    rwa [div_pow, one_pow, show B.P^2 = (B.K : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hSqC : 1 / (B.K : ℝ) ≤ C * B.H^2 :=
    hSq.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  have hαβ : B.α + B.β ≤ C * B.H := by
    have hh : 1/2 < B.ell / (B.α + B.β) := hL
    have hx := (lt_div_iff₀ (add_pos hRate.1 hRate.2)).mp hh
    have h1 : B.ell ≤ B.H := le_add_of_nonneg_right (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hC2 hH.le
    linarith only [hx, h1, h2]
  have hαpos : 0 < B.α := hRate.1
  have hβpos : 0 < B.β := hRate.2
  have hHg : 1 / (B.g : ℝ) ≤ C * B.H^2 := calc
    _ ≤ 1 / (c₁ * B.K) := one_div_le_one_div_of_le (mul_pos hc₁ hKpos) hG
    _ = (1 / c₁) * (1 / (B.K : ℝ)) := by ring
    _ ≤ C * B.H^2 := mul_le_mul (le_max_right _ _) hSq (by positivity) hC.le
  have hv0 := abs_nonneg ((K' i : ℝ) - K i)
  have hrate₁ : |(a.r : ℝ) * B.K / B.m - 1| ≤ C * B.H := by
    have he : (a.r : ℝ) * B.K / B.m - 1 = -B.α := by
      change _ = -(1 - (a.r : ℝ) * ((B.K : ℝ) / B.m))
      rw [mul_div_assoc]; ring
    rw [he, abs_neg, abs_of_pos hαpos]
    linarith only [hαβ, hβpos]
  have hrate₂ : |(a.r : ℝ) * B.g / B.N - 1| ≤ C * B.H := by
    have he : (a.r : ℝ) * B.g / B.N - 1 = B.β := by
      change _ = (a.r : ℝ) * (B.g / B.N) - 1
      rw [mul_div_assoc]
    rw [he, abs_of_pos hβpos]
    linarith only [hαβ, hαpos]
  have hMpos : 0 < (B.m : ℝ) := by
    exact_mod_cast Nat.add_pos_left (hs.1 i).1.2.1 (a.r * K i)
  have hNpos : 0 < (B.N : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hkR : (k : ℝ) = B.K + (j : ℝ) := by
    have h : (k : ℝ) - (B.K : ℝ) = (j : ℝ) := by exact_mod_cast hkEq
    linarith only [h]
  have hlR : (l : ℝ) = B.g + (-(j : ℝ)) := by
    have h : (l : ℝ) = (B.g : ℝ) - (j : ℝ) := by exact_mod_cast hlEq
    linarith only [h]
  have hin := band_mean hMpos hKpos (Nat.cast_nonneg a.r) hv0 hH hApos hC hrate₁ hSqC hjAbs hSmall'
  have hout := band_mean hNpos hgpos (Nat.cast_nonneg a.r) hv0 hH hApos hC hrate₂ hHg
    (show |-(j : ℝ)| ≤ A / B.H by rwa [abs_neg]) hSmall'
  rw [← hkR] at hin
  rw [← hlR] at hout
  have hk2 : 2 ≤ k := by
    have := (abs_le.mp hin.1).1
    exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have hl2 : 2 ≤ l := by
    have := (abs_le.mp hout.1).1
    exact_mod_cast (show (2 : ℝ) ≤ l by linarith)
  have hRv' : (C + 2 * A * C) * (|(K' i : ℝ) - K i| * B.H) ≤ R / 2 := by
    dsimp only [D] at hRv; linarith
  have hmem (X : Row a.n) (hX : X ∈ B.rank j) : B.offset X = j := (mem_filter.mp hX).2
  rcases le_total (K i) (K' i) with hle | hle
  · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hle
    have hvR : |(K' i : ℝ) - K i| = v := by
      rw [hv]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg v)]
    rw [hvR] at hout hRv' ⊢
    have hw : width a (K i + v) ≤ a.n := by rw [← hv]; exact hi'.2.le
    obtain ⟨hOut, _, hSlab⟩ := pure_width_slab (K i) v hw
    have hPopEq : ((initialSegment a.n B.m)ᶜ).card = B.N := by
      rw [card_compl, Fintype.card_fin, show (initialSegment a.n B.m).card = B.m from
        card_initialSegment hi.2.le]; rfl
    have hCost := rank_slab_variance_outside B hd hOut hl2 (by rw [hPopEq]; exact hlPop)
    dsimp only at hCost
    rw [hSlab, hPopEq, Nat.cast_mul, hkEq] at hCost
    have h := slab_density hR (hout.2.1.trans hRv') hout.2.2 (Nat.cast_nonneg v) hCost
    refine le_trans (le_of_eq (density_congr fun X hX => ?_)) h
    have hΔ := offset_add_slab a (K i) v X
    have hoff : B'.offset X = (Split.pure a (K i + v)).offset X := by rw [← hv]
    have h₁ : (B'.offset X : ℝ) - j = (((initialSegment a.n (Split.pure a (K i + v)).m \
        initialSegment a.n (Split.pure a (K i)).m) ∩ X).card : ℝ) - v := by
      rw [← hmem X hX, hoff]; exact_mod_cast hΔ
    rw [h₁]
  · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hle
    have hvR : |(K' i : ℝ) - K i| = v := by
      rw [hv]; push_cast
      rw [show (K' i : ℝ) - (K' i + v) = -v by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg v)]
    rw [hvR] at hin hRv' ⊢
    have hw : width a (K' i + v) ≤ a.n := by rw [← hv]; exact hi.2.le
    obtain ⟨_, hIn, hSlab⟩ := pure_width_slab (K' i) v hw
    have hBv : Split.pure a (K' i + v) = B := by rw [← hv]
    rw [hBv] at hIn hSlab
    have hPopEq : (initialSegment a.n B.m).card = B.m := card_initialSegment hi.2.le
    have hCost := rank_slab_variance_inside B hd hIn hk2 (by rw [hPopEq]; exact hkPop)
    dsimp only at hCost
    rw [hSlab, hPopEq, Nat.cast_mul, hkEq] at hCost
    have h := slab_density hR (hin.2.1.trans hRv') hin.2.2 (Nat.cast_nonneg v) hCost
    refine le_trans (le_of_eq (density_congr fun X hX => ?_)) h
    have hΔ := offset_add_slab a (K' i) v X
    dsimp only at hΔ
    rw [hBv] at hΔ
    have h₁ : (B'.offset X : ℝ) - j = -((((initialSegment a.n B.m \
        initialSegment a.n (Split.pure a (K' i)).m) ∩ X).card : ℝ) - v) := by
      rw [← hmem X hX]
      have hΔ' : (B.offset X : ℝ) - (B'.offset X : ℝ) = ((initialSegment a.n B.m \
        initialSegment a.n (Split.pure a (K' i)).m) ∩ X).card - v := by exact_mod_cast hΔ
      linarith
    rw [h₁, abs_neg]

end WindowShort
