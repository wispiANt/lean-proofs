module

public import Joined.Window.WidthCrossings
public import Joined.Window.WidthTransfer

@[expose] public section

open Finset Filter
open scoped Topology

namespace Window

private theorem slab_band_mean {m k r v j H A C : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hH : 0 < H) (hA : 0 < A) (hC : 0 < C)
    (hRate : |r * k / m - 1| ≤ C * H) (hInv : 1 / k ≤ C * H^2)
    (hj : |j| ≤ A / H) (hSmall : (A + 1) * C * H ≤ 1/2) :
    let μ := r * v * (k + j) / m
    |μ - v| * H ≤ (C + 2 * A * C) * (v * H^2) ∧ μ ≤ 3 * v := by
  dsimp only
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
  refine ⟨(mul_le_mul_of_nonneg_right h.1 hH.le).trans ?_, h.2⟩
  have hCorr := mul_le_mul_of_nonneg_left hjk (show (0 : ℝ) ≤ 2 by norm_num)
  have hBound : |r * k / m - 1| + 2 * |j| / k ≤ C * H + 2 * (A * C * H) := by
    simpa only [mul_div_assoc] using add_le_add hRate hCorr
  calc
    _ ≤ v * (C * H + 2 * (A * C * H)) * H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound hv) hH.le
    _ = _ := by ring

theorem rank_population_parameters {a : Parameters} (b : Split a) {j : ℤ}
    (hK : b.K ≤ a.d) (hm : b.m ≤ a.n) (hj : (b.rank j).Nonempty) :
    ∃ k l : ℕ, k + l = a.d ∧ (k : ℤ) - b.K = j ∧
      (l : ℤ) = (b.g : ℤ) - j ∧ k ≤ b.m ∧ l ≤ b.N := by
  obtain ⟨hk, hM, hl, hN⟩ := rank_bounds hm hK hj
  let k := ((b.K : ℤ) + j).toNat
  let l := ((b.g : ℤ) - j).toNat
  have hk' : (k : ℤ) = (b.K : ℤ) + j := Int.toNat_of_nonneg hk
  have hl' : (l : ℤ) = (b.g : ℤ) - j := Int.toNat_of_nonneg hl
  have hg : b.g + b.K = a.d := Nat.sub_add_cancel hK
  exact ⟨k, l, by omega, by omega, hl', by omega, by omega⟩

/-- Uniformly over the middle band, a change of width has only a
vanishing conditional probability of moving a row out of its block. -/
theorem width_middle_band {s : Sequence} {K v : ℕ → ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hs : s.Base) (forward : Bool)
    (hP : PureWidths s K) (hQ : PureWidths s (fun i => K i + v i))
    (hA : AssumptionA s (fun i => if forward then K i else K i + v i) c₁)
    (hMove : Tendsto (fun i => (v i : ℝ) *
      (Split.pure (s.params i) (if forward then K i else K i + v i)).H^2) atTop (𝓝 0))
    (A η τ : ℝ) (hApos : 0 < A) (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ i in atTop, ∀ j : ℤ,
      let source := Split.pure (s.params i) (if forward then K i else K i + v i)
      let target := if forward then K i + v i else K i
      η / source.H < -(j : ℝ) → -(j : ℝ) ≤ A / source.H →
      (((source.rank j).filter (fun X => X ∉ block (s.params i) target)).card : ℝ) ≤
        τ * (source.rank j).card := by
  let a := s.params
  let k₀ i := if forward then K i else K i + v i
  let k₁ i := if forward then K i + v i else K i
  let b i := Split.pure (a i) (k₀ i)
  have hPure : PureWidths s k₀ := by cases forward <;> assumption
  obtain ⟨hHT, hScale⟩ := central_scale hs hPure hA
  have hL := log_odds_rate hs hPure hA
  have hRates := pure_width_rates_pos hs hPure
  let C := max 2 (1 / c₁)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  let D := C + 2 * A * C
  have hD : 0 < D := by dsimp [D]; positivity
  have hSmall : 0 < (1/2 : ℝ) / ((A + 1) * C) := by positivity
  have hV : 0 < min (η / (2 * D)) (τ * η^2 / 12) := lt_min (by positivity) (by positivity)
  have hLarge := hA.1.eventually_ge_atTop 4
  have hLargeG := hA.1.eventually_ge_atTop ⌈(4 : ℝ) / c₁⌉₊
  filter_upwards [hScale, hP, hQ, hPure, hA.2.1, hRates, hL.eventually
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)), hHT.eventually (gt_mem_nhds hSmall),
    hMove.eventually (gt_mem_nhds hV), hLarge, hLargeG] with
      i hSc hi hi' hPi hG hRate hL hSmall hV hLarge hLargeG j
  let B := b i
  change η / B.H < -(j : ℝ) → -(j : ℝ) ≤ A / B.H →
    (((B.rank j).filter (fun X => X ∉ block (a i) (k₁ i))).card : ℝ) ≤ τ * (B.rank j).card
  intro hjLo hjHi
  by_cases hjE : (B.rank j).Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hjE]
  obtain ⟨k, l, hd, hkEq, hlEq, hkPop, hlPop⟩ := rank_population_parameters B hPi.1 hPi.2.le hjE
  have hH := hSc.1
  have hPpos := hSc.2.2.1
  have hKpos : (0 : ℝ) < B.K := by
    exact_mod_cast (show 0 < k₀ i from lt_of_lt_of_le (by decide : 0 < 4) hLarge)
  have hgpos : (0 : ℝ) < B.g := (mul_pos hc₁ hKpos).trans_le hG
  have hEta : 0 < η / B.H := div_pos hη hH
  have hjNeg : (j : ℝ) < 0 := by linarith only [hEta, hjLo]
  have hjAbs : |(j : ℝ)| ≤ A / B.H := by rwa [abs_of_neg hjNeg]
  have hSmall' : (A + 1) * C * B.H ≤ 1/2 := by
    have h := (lt_div_iff₀ (show 0 < (A + 1) * C by positivity)).mp hSmall
    linarith only [h]
  have hVμ : (v i : ℝ) * B.H^2 ≤ η / (2 * D) :=
    hV.le.trans (min_le_left _ _)
  have hVτ : (v i : ℝ) * B.H^2 ≤ τ * η^2 / 12 :=
    hV.le.trans (min_le_right _ _)
  have hInvP : 1 / B.P ≤ B.H := le_add_of_nonneg_left hSc.2.1
  have hSq : 1 / (B.K : ℝ) ≤ B.H^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / B.P) hInvP 2
    rw [div_pow, one_pow, show B.P^2 = (B.K : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)] at h
    exact h
  have hαβ : B.α + B.β ≤ C * B.H := by
    have hh : 1/2 < B.ell / (B.α + B.β) := hL
    have hx := (lt_div_iff₀ (add_pos hRate.1 hRate.2)).mp hh
    have h1 : B.ell ≤ B.H := le_add_of_nonneg_right (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) (1 / c₁)) hH.le
    linarith only [hx, h1, h2]
  have hHg : 1 / (B.g : ℝ) ≤ C * B.H^2 := calc
    _ ≤ 1 / (c₁ * B.K) := one_div_le_one_div_of_le (mul_pos hc₁ hKpos) hG
    _ = (1 / c₁) * (1 / (B.K : ℝ)) := by ring
    _ ≤ C * B.H^2 := mul_le_mul (le_max_right _ _) hSq (by positivity) hC.le
  have hKbig : (4 : ℝ) ≤ B.K := by exact_mod_cast hLarge
  have hGbig : (4 : ℝ) ≤ B.g := by
    have h := (Nat.le_ceil ((4 : ℝ) / c₁)).trans (show (⌈(4 : ℝ) / c₁⌉₊ : ℝ) ≤ B.K by exact_mod_cast hLargeG)
    have h' := (div_le_iff₀ hc₁).mp h
    exact (h'.trans_eq (mul_comm _ _)).trans hG
  have hKrow : 2 ≤ k := by
    have hFirst : |(j : ℝ)| / B.K ≤ 1/2 := by
        have hu : |(j : ℝ)| * B.H ≤ A := (le_div_iff₀ hH).mp hjAbs
        have hQ := mul_le_mul hu (le_trans hSq
          (show B.H^2 ≤ C * B.H^2 from le_mul_of_one_le_left (sq_nonneg _) ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))))
          (by positivity) hApos.le
        have hs' : (|(j : ℝ)| / B.K) * B.H ≤ (A * C * B.H) * B.H := by
          convert hQ using 1 <;> ring
        have hle : |(j : ℝ)| / B.K ≤ A * C * B.H := (mul_le_mul_iff_left₀ hH).mp hs'
        exact hle.trans (by nlinarith only [hSmall', mul_nonneg hC.le hH.le])
    have hj' := (div_le_iff₀ hKpos).mp hFirst
    have hkEq' : (k : ℝ) - B.K = j := by exact_mod_cast hkEq
    exact_mod_cast (show (2 : ℝ) ≤ k by linarith only [hkEq', hKbig, (neg_le_abs (j : ℝ)), hj'])
  have hLrow : 2 ≤ l := by
    have hEq : (l : ℝ) = B.g - (j : ℝ) := by exact_mod_cast hlEq
    exact_mod_cast (show (2 : ℝ) ≤ l by linarith only [hEq, hGbig, hjNeg])
  let R := η / B.H
  have hBandCost (μ : ℝ) (hμ : |μ - v i| * B.H ≤ D * ((v i : ℝ) * B.H^2) ∧
      μ ≤ 3 * (v i : ℝ)) : |μ - v i| ≤ R / 2 ∧ 4 * μ / R^2 ≤ τ := by
    refine ⟨?_, ?_⟩
    · have h := hμ.1.trans (mul_le_mul_of_nonneg_left hVμ hD.le)
      have he : D * (η / (2 * D)) = η / 2 := by field_simp
      rw [he] at h
      change |μ - v i| ≤ (η / B.H) / 2
      rw [div_right_comm]
      exact (le_div_iff₀ hH).mpr h
    · apply (div_le_iff₀ (sq_pos_of_pos hEta)).mpr
      have h := (mul_le_mul_of_nonneg_right hμ.2 (sq_nonneg B.H)).trans
        (show 3 * (v i : ℝ) * B.H^2 ≤ τ * η^2 / 4 by linarith only [hVτ])
      have h' : (4 * μ) * B.H^2 ≤ τ * η^2 := by linarith only [h]
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hH)).mp
      change (4 * μ) * B.H^2 ≤ (τ * (η / B.H)^2) * B.H^2
      convert h' using 1
      field_simp [show B.H ≠ 0 from hH.ne']
  cases forward
  · let new := Split.pure (a i) (K i + v i)
    have hMpos : 0 < (new.m : ℝ) := by
      exact_mod_cast Nat.add_pos_left (hs.1 i).1.2.1 ((a i).r * (K i + v i))
    have hRate' : |((a i).r : ℝ) * new.K / new.m - 1| ≤ C * B.H := by
      have he : ((a i).r : ℝ) * new.K / new.m - 1 = -B.α := by
        change _ = -(1 - ((a i).r : ℝ) * ((new.K : ℝ) / new.m))
        rw [mul_div_assoc]
        ring
      rw [he, abs_neg, abs_of_pos hRate.1]
      linarith only [hαβ, hRate.2]
    have hCast : (k : ℝ) = new.K + (j : ℝ) := by
      have h : (k : ℝ) - (new.K : ℝ) = (j : ℝ) := by exact_mod_cast hkEq
      linarith only [h]
    have hμ := slab_band_mean hMpos hKpos (Nat.cast_nonneg ((a i).r))
      (Nat.cast_nonneg (v i)) hH hApos hC hRate'
      (hSq.trans (le_mul_of_one_le_left (sq_nonneg _) ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)))) hjAbs hSmall'
    let μ : ℝ := (a i).r * (v i : ℝ) * k / new.m
    have hh : |μ - v i| * B.H ≤ D * ((v i : ℝ) * B.H^2) ∧ μ ≤ 3 * (v i : ℝ) := by
      dsimp [μ]
      rw [hCast]
      exact hμ
    have hc := hBandCost μ hh
    have hCount : (initialSegment (a i).n new.m).card = new.m := card_initialSegment hi'.2.le
    have hPop : k ≤ (initialSegment (a i).n new.m).card := by rw [hCount]; exact hkPop
    have hj' : R ≤ ((K i + v i : ℕ) : ℝ) - k := by
      change R < -(j : ℝ) at hjLo
      change (k : ℝ) = ((K i + v i : ℕ) : ℝ) + (j : ℝ) at hCast
      linarith only [hjLo, hCast]
    have hMean : |((a i).r * v i : ℕ) * (k : ℝ) /
        (initialSegment (a i).n new.m).card - v i| ≤ R / 2 := by
      rw [hCount, Nat.cast_mul]
      exact hc.1
    have hb := width_rank_misses_inside (K i) (v i) k l hd hi'.2.le hKrow hPop hEta hj' hMean
    change (((new.rank ((k : ℤ) - (K i + v i : ℕ))).filter
      (fun X => X ∉ block (a i) (K i))).card : ℝ) ≤
      (4 * (((a i).r * v i : ℕ) * (k : ℝ) / (initialSegment (a i).n new.m).card) / R^2) *
        (new.rank ((k : ℤ) - (K i + v i : ℕ))).card at hb
    rw [hCount, Nat.cast_mul, show (k : ℤ) - (K i + v i : ℕ) = j from hkEq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg _))
  · let old := Split.pure (a i) (K i)
    have hNpos : 0 < (old.N : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi.2
    have hRate' : |((a i).r : ℝ) * old.g / old.N - 1| ≤ C * B.H := by
      rw [show ((a i).r : ℝ) * old.g / old.N - 1 = B.β by change _ = ((a i).r : ℝ) * (old.g / old.N) - 1; rw [mul_div_assoc],
        abs_of_pos hRate.2]
      linarith only [hαβ, hRate.1]
    have hCast : (l : ℝ) = old.g + (-(j : ℝ)) := by
      have h : (l : ℝ) = (old.g : ℝ) - (j : ℝ) := by exact_mod_cast hlEq
      linarith only [h]
    have hμ := slab_band_mean hNpos hgpos (Nat.cast_nonneg ((a i).r))
      (Nat.cast_nonneg (v i)) hH hApos hC hRate' hHg
      (by rwa [abs_neg]) hSmall'
    let μ : ℝ := (a i).r * (v i : ℝ) * l / old.N
    have hh : |μ - v i| * B.H ≤ D * ((v i : ℝ) * B.H^2) ∧ μ ≤ 3 * (v i : ℝ) := by
      dsimp [μ]
      rw [hCast]
      exact hμ
    have hc := hBandCost μ hh
    have hPopEq : ((initialSegment (a i).n old.m)ᶜ).card = old.N := by
      rw [card_compl, Fintype.card_fin, show (initialSegment (a i).n old.m).card = old.m from
        card_initialSegment hi.2.le]
      rfl
    have hj' : R ≤ (K i : ℝ) - k := by
      have hEq : (k : ℝ) - K i = j := by exact_mod_cast hkEq
      change R < -(j : ℝ) at hjLo
      linarith only [hjLo, hEq]
    have hPop : l ≤ ((initialSegment (a i).n old.m)ᶜ).card := by rw [hPopEq]; exact hlPop
    have hMean : |((a i).r * v i : ℕ) * (l : ℝ) /
        ((initialSegment (a i).n old.m)ᶜ).card - v i| ≤ R / 2 := by
      rw [hPopEq, Nat.cast_mul]
      exact hc.1
    have hb := width_rank_misses_outside (K i) (v i) k l hd hi'.2.le hLrow hPop hEta hj' hMean
    change (((old.rank ((k : ℤ) - K i)).filter
      (fun X => X ∉ block (a i) (K i + v i))).card : ℝ) ≤
      (4 * (((a i).r * v i : ℕ) * (l : ℝ) / ((initialSegment (a i).n old.m)ᶜ).card) / R^2) *
        (old.rank ((k : ℤ) - K i)).card at hb
    rw [hPopEq, Nat.cast_mul, show (k : ℤ) - K i = j from hkEq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg _))

end Window
