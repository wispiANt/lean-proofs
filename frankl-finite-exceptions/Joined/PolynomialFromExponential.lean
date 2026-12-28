module

public import Joined.PolynomialStart
public import Joined.RankTailSummation
public import Joined.ShortRankWeight
public import Joined.Window.Minimize
public import Joined.Window.RankCentral

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

/-- The pure forms of the two exponential estimates used in §22.4:
the upper-tail estimate and the pointwise plateau estimate. These use
the same transition parameter δ₀. -/
def PureExponentialTail (c₁ δ₀ C c : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
    let v i := Split.pure (s.params i) (K i)
    let w := ShortWidth s δ₀ K
    ∀ᶠ i in atTop, ∀ L : ℕ, C * w i ≤ L →
      (v i).upper (s.family i) L ≤
        C * (v i).W 0 * w i * Real.exp (-(c * (L : ℝ) / w i)) +
          C * Real.exp (-(c * (s.params i).r)) * (v i).lowerMissing (s.family i) 0

def PureExponentialRanks (c₁ δ₀ C c : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
    let v i := Split.pure (s.params i) (K i)
    let w := ShortWidth s δ₀ K
    ∀ᶠ i in atTop, ∀ j : ℕ, C * w i ≤ j →
      (v i).p (s.family i) j ≤
        Real.exp (-(c * min ((j : ℝ) / w i) (s.params i).r))

theorem boundary_of_tail_setting (s : Sequence) (K : ℕ → ℕ) {c₁ δ₀ : ℝ}
    (h : TailSetting s K c₁ δ₀) : BoundarySetting s K c₁ := by
  obtain ⟨⟨hbase, hr, ht⟩, _, hwidth, hclose, hA, _⟩ := h
  refine ⟨?_, hr, ht, hwidth, hA, hclose⟩
  filter_upwards [hwidth] with i hi
  have H := hbase i
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2 _ hi.2.le⟩

theorem pure_short_rank_weight {a : Parameters} (v : Split a)
    (η : ℝ) (H : RankWindowNumbers v η) (j : ℕ) :
    v.W j ≤ v.W 0 * Real.exp (v.ell * j) := by
  have hk : 0 < (v.K : ℝ) := by exact_mod_cast H.K_large.trans_lt' (by decide : 0 < 8)
  have hg : 0 < (v.g : ℝ) := by exact_mod_cast H.g_large.trans_lt' (by decide : 0 < 8)
  refine (rank_positive_log_envelope v H.width_le H.count_le hk
    (hk.trans_le H.inside_gap) hg (hg.trans_le H.outside_gap) j).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _
    (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show 0 ≤ (j : ℝ) / v.K by positivity])))))
    (by unfold Split.W; positivity)

private theorem pure_tail_masses {c₁ δ C c : ℝ}
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c)
    (hTail : PureExponentialTail c₁ δ C c)
    (s : Sequence) (K : ℕ → ℕ) (h : TailSetting s K c₁ δ) :
    ∀ᶠ i in atTop,
      let v := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ K i
      let A := 2 * (C + (C + 1) * Real.exp 1)
      v.lowerMissing (s.family i) 0 ≤ A * v.W 0 * w ∧
        v.upper (s.family i) 0 ≤ A * v.W 0 * w := by
  let v i := Split.pure (s.params i) (K i)
  let w := ShortWidth s δ K
  have hbase := h.1
  have hB := boundary_of_tail_setting s K h
  have hwidth := h.2.2.1
  have hA := h.2.2.2.2.1
  have hclose := h.2.2.2.1
  have hz : LittleO (fun _i : ℕ => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro u hu
    exact Eventually.of_forall (fun i => by simp [mul_nonneg hu.le])
  have hWH := short_width_scale_small hbase hwidth hc₁ hδ hA rank_ratios hclose
  have hH₀ := (short_width_scales hbase hwidth hc₁ hA rank_ratios).2
  have hsmall := (tendsto_order.mp hWH).2 (1 / (C + 1)) (by positivity)
  have hExp := (tendsto_atTop.mp ((tendsto_natCast_atTop_atTop.comp hbase.2.1).const_mul_atTop hc))
    (Real.log (2 * C))
  filter_upwards [hTail s K h, rank_window_numbers c₁ hc₁ s K (fun _ => 0) hB hz,
    hH₀, hsmall, hExp, hwidth] with i HT HW HH HS HE Hwidth
  dsimp only
  let a := s.params i
  let b := v i
  have hExp' : C * Real.exp (-(c * a.r)) ≤ 1 / 2 := by
    have h := Real.exp_le_exp.mpr HE
    change Real.exp (Real.log (2 * C)) ≤ Real.exp (c * a.r) at h
    rw [Real.exp_log (by positivity)] at h
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [h]
  have hell : 0 ≤ b.ell := HH.2.2.le
  have hs₁ := shortWidth_pos s hδ.le K i
  have hScale : b.ell * ((C + 1) * w i) ≤ 1 := by
    have hHE : b.ell ≤ b.H := by
      unfold Split.H
      exact le_add_of_nonneg_right (by unfold Split.P; positivity)
    have hh := (mul_le_mul_of_nonneg_left hHE (show 0 ≤ w i by linarith only [hs₁])).trans HS.le
    have hh' := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp hh
    nlinarith only [hh']
  have hD : s.family i ⊆ slice a.n a.d :=
    fun X hX => mem_slice.mpr ((hbase.1 i).2.2.2.2.2.1.1 X hX)
  have hsize := (hbase.1 i).2.2.2.2.2.2 (K i) Hwidth.2.le
  exact polynomial_start_mass a (K i) (s.family i) hD hsize (w i) C c hs₁ hC hc hExp'
    hScale hell (pure_short_rank_weight b (min 1 c₁) HW) HT


private theorem attenuation_small (s : Sequence) (r : Tendsto (fun i => (s.params i).r) atTop atTop)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ i in atTop, C * Real.exp (-(c * (s.params i).r)) *
      (2 * ((((s.params i).r - 1)^2 : ℕ) : ℝ))^n ≤ 1 := by
  let D : ℝ := C * 2^n
  have hD : 0 < D := by unfold D; positivity
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * n : ℕ) c hc
  have hra : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp r
  have hlim := (tendsto_order.mp (ht.comp hra)).2 (1 / D) (by positivity)
  filter_upwards [hlim] with i HI
  let r := (s.params i).r
  have hR : (((r - 1 : ℕ)^2 : ℕ) : ℝ) ≤ (r : ℝ)^2 := by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.sub_le r 1) 2)
  change (r : ℝ) ^ (((2 * n : ℕ) : ℝ)) * Real.exp (-c * r) < 1 / D at HI
  rw [Real.rpow_natCast] at HI
  have hI := (lt_div_iff₀ hD).mp HI
  have hpos : 0 ≤ C * Real.exp (-(c * (r : ℝ))) := by positivity
  calc
    _ ≤ C * Real.exp (-(c * (r : ℝ))) * (2 * (r : ℝ)^2)^n := by
      apply mul_le_mul_of_nonneg_left _ hpos
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hR]
    _ = ((r : ℝ)^(2 * n) * Real.exp (-c * r)) * D := by
      unfold D
      rw [mul_pow, ← pow_mul, neg_mul]
      ring
    _ ≤ _ := hI.le

set_option maxHeartbeats 1200000 in
private theorem pure_natural_polynomial {c₁ δ C c C₀ c₀ : ℝ}
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hTail : PureExponentialTail c₁ δ C c) (hRank : PureExponentialRanks c₁ δ C₀ c₀)
    (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ K
      ∀ᶠ i in atTop, ∀ L : ℕ, (v i).upper (s.family i) L ≤
        B * (v i).W 0 * w i / (1 + L / (w i))^n := by
  let A := 2 * (C + (C + 1) * Real.exp 1)
  let B := A * (1 + C)^n + (C + C*A) * (Real.exp c * (n.factorial : ℝ) / c^n)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro s K h v w
  let sz i := (v i).transition (s.family i) δ
  have hBase := h.1
  have hM := h.2.1
  have hBoundary := boundary_of_tail_setting s K h
  have hR := hBase.2.1
  have hA' := h.2.2.2.2.1
  have hz : LittleO (fun _i : ℕ => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro u hu
    exact Eventually.of_forall (fun i => by simp [mul_nonneg hu.le])
  obtain ⟨D, d, hD, hd, hsum⟩ := rank_tail_summation c₁ hc₁ c₀ hc₀
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt C₀
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((2 * n + 2 : ℕ) / c₁ : ℝ)
  have hLargeK := (tendsto_atTop.mp hA'.1) (max Q (2 * n + 2))
  have hLargeR := (tendsto_atTop.mp hR) R₀
  have hgeom := shifted_rank_populations c₁ hc₁ s K (fun _ => 0) hBoundary hz
  filter_upwards [hTail s K h, hRank s K h, pure_tail_masses hc₁ hδ hC hc hTail s K h,
    hsum s K (fun _ => 0) hBoundary hz, attenuation_small s hR D d hD hd n,
    hLargeK, hLargeR, hA'.2.1, hgeom] with i HT HR HM HC HA HK Hlarge HG Hpop
  let a := s.params i
  let b := v i
  let D₀ := s.family i
  let J := min b.g (a.r * K i / 10)
  let base := a.r * sz i
  let endpoint := J - 1
  have hs : 1 ≤ w i := shortWidth_pos s hδ.le K i
  have hs₀ : 0 < w i := by linarith only [hs]
  have hkLarge : 2 * n + 2 ≤ K i := (le_max_right _ _).trans HK
  have hgLarge : 2 * n + 2 ≤ b.g := by
    have hQ' : (Q : ℝ) ≤ K i := by exact_mod_cast (le_max_left _ _).trans HK
    have hbound := (div_lt_iff₀ hc₁).mp (hQ.trans_le hQ')
    have hh : ((2 * n + 2 : ℕ) : ℝ) ≤ b.g := by linarith only [hbound, HG]
    exact_mod_cast hh
  obtain ⟨hposd, hroom, hK, hr, hin, hout⟩ := Hpop
  have hr' : 100 ≤ a.r := hr
  have hcut : K i ≤ a.r * K i / 10 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
    have hh := Nat.mul_le_mul_right (K i) (show 10 ≤ a.r by omega)
    simpa only [Nat.mul_comm] using hh
  have hJ : 2 * n + 2 ≤ J := le_min hgLarge (hkLarge.trans hcut)
  have hEnd : (2 * n : ℝ) ≤ (endpoint : ℝ) := by
    exact_mod_cast (show 2 * n ≤ endpoint by unfold endpoint; omega)
  have hR₀' : (R₀ : ℝ) ≤ a.r := by exact_mod_cast Hlarge
  have hC₀' : C₀ ≤ a.r := hR₀.le.trans hR₀'
  have hstart : ∀ L ≤ base, b.upper D₀ L ≤ B * b.W 0 * w i / (1 + L / w i)^n := by
    intro L hl
    refine polynomial_start_window b D₀ (w i) C c A hs₀ hC.le hc hA.le n HM.1 HM.2 HT L ?_
    have h : (L : ℝ) ≤ (a.r : ℝ) * (sz i : ℝ) := by exact_mod_cast hl
    exact h
  have hcompare : ∀ L, base < L → L ≤ endpoint →
      b.upper D₀ L ≤ D * Real.exp (-(d * a.r)) * b.lowerMissing D₀ (L / (a.r - 1)) := by
    intro L hL hJ'
    have hLJ : L + 1 ≤ J := by unfold endpoint at hJ'; omega
    have hsmall (j : ℕ) (hj : L + 1 ≤ j) : b.p D₀ j ≤ Real.exp (-(c₀ * a.r)) := by
      have hbase : base ≤ j := by omega
      have hh : (a.r : ℝ) * w i ≤ j := by
        change (a.r : ℝ) * (sz i : ℝ) ≤ j
        exact_mod_cast hbase
      have hCj := (mul_le_mul_of_nonneg_right hC₀' hs₀.le).trans hh
      have hdiv := (le_div_iff₀ hs₀).mpr hh
      have hh := HR j hCj
      change b.p D₀ j ≤ Real.exp (-(c₀ * min ((j : ℝ) / w i) a.r)) at hh
      simpa only [min_eq_right hdiv] using hh
    have hh := HC.1 (L + 1) (Nat.succ_pos _) hLJ hsmall
    change b.upper D₀ (L + 1 - 1) ≤ D * Real.exp (-(d * a.r)) *
      b.lowerMissing D₀ ((L + 1 - 0 - 1) / (a.r - 1)) at hh
    simpa only [Nat.sub_zero, Nat.add_sub_cancel] using hh
  have hw : b.m ≤ a.n := by
    change a.d + b.m ≤ a.n at hroom
    omega
  have hgeom' : ∀ L, endpoint ≤ L → b.upper D₀ (L + 1) ≤ b.upper D₀ L / 2 := by
    intro L hL
    apply upper_halving_of_rank_halving b D₀ L
    intro j hj hj'
    have hj₀ : 0 ≤ j := by omega
    have he := Int.toNat_of_nonneg hj₀
    have hJ' : J ≤ j.toNat := by unfold endpoint at hL; omega
    have hH := (hBase.1 i)
    have hh := weighted_acceptance_halving b D₀ hH.2.2.2.2.1 hH.2.2.2.2.2.1
      hposd hroom hK hr hin hout j.toNat hJ'
    push_cast at hh
    rwa [he] at hh
  exact polynomial_tail_all_cutoffs a (K i) D₀ (hBase.1 i).1 hw (hM i)
    (w i) (B * b.W 0 * w i) (D * Real.exp (-(d * a.r))) n base endpoint hs
    (by unfold Split.W; positivity) (by positivity) HA hstart hcompare (by linarith only [hs, hEnd]) hgeom'


private theorem nonempty_rank_of_pos_weight {a : Parameters} {v : Split a} {j : ℤ}
    (h : 0 < v.W j) : (v.rank j).Nonempty := by
  by_contra H
  rw [Split.W, not_nonempty_iff_eq_empty.mp H, card_empty, Nat.cast_zero, zero_div] at h
  exact lt_irrefl _ h

theorem pure_window_data (c₁ δ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K : ℕ → ℕ) (h : TailSetting s K c₁ δ) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let v := Split.pure a (K i)
      let η := min 1 c₁
      RankWindowNumbers v η ∧ 0 < v.H ∧ 0 < v.W 0 ∧ 0 ≤ v.ell ∧ 4 / η ≤ v.P ∧
        a.d + v.m ≤ a.n := by
  let η := min 1 c₁
  have hB := boundary_of_tail_setting s K h
  have hz : LittleO (fun _i => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro u hu
    exact Eventually.of_forall (fun i => by simp [mul_nonneg hu.le])
  have hP := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h.2.2.2.2.1.1)
  have hH := (short_width_scales h.1 h.2.2.1 hc₁ h.2.2.2.2.1 rank_ratios).2
  filter_upwards [rank_window_numbers c₁ hc₁ s K (fun _ => 0) hB hz, hH,
    (tendsto_atTop.mp hP) (4 / η), shifted_rank_populations c₁ hc₁ s K (fun _ => 0) hB hz] with
      i H H' HP HG
  exact ⟨H, H'.1, H'.2.1, H'.2.2.le, HP, HG.2.1⟩

set_option maxHeartbeats 1500000 in
/-- Section 22.4 follows from the two pure-split exponential estimates
with the same δ₀. The induction uses §22.1 and the proved §22.3(4),
and the pointwise densities use the actual §21.1 rank weights. -/
theorem polynomial_tail_of_exponential (c₁ δ C c C₀ c₀ : ℝ)
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hTail : PureExponentialTail c₁ δ C c) (hRank : PureExponentialRanks c₁ δ C₀ c₀) :
    Stmt_22_4 c₁ δ := by
  let A := 2 * (C + (C + 1) * Real.exp 1)
  let η := min 1 c₁
  let cW := Real.exp (-(1 + 6 / η + 32 / η^2))
  have hη : η ∈ Set.Ioc 0 1 := ⟨lt_min (by norm_num) hc₁, min_le_left _ _⟩
  have hcW : 0 < cW := Real.exp_pos _
  have hA : 0 < A := by unfold A; positivity
  constructor
  · refine ⟨max A (2 * A / cW), hA.trans_le (le_max_left _ _), ?_⟩
    intro s K h v w
    filter_upwards [pure_tail_masses hc₁ hδ hC hc hTail s K h,
      pure_window_data c₁ δ hc₁ s K h] with i HM ⟨H, hH, hW₀, he, hP, _⟩
    let b := v i
    let D := s.family i
    have hW : ∀ j : ℤ, |(j : ℝ)| ≤ 1 / b.H → cW * b.W 0 ≤ b.W j :=
      short_rank_weight_uniform b η hη H he hP
    have hw₀ : 0 < w i := by exact lt_of_lt_of_le (by norm_num) (shortWidth_pos s hδ.le K i)
    refine ⟨HM.1.trans ?_, ?_⟩
    · change A * b.W 0 * w i ≤ max A (2 * A / cW) * w i * b.W 0
      calc
        _ ≤ max A (2 * A / cW) * b.W 0 * w i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW₀.le) hw₀.le
        _ = _ := by ring
    intro l hl hl'
    have hTest : |((-(l : ℤ) : ℤ) : ℝ)| ≤ 1 / b.H := by
      push_cast
      rwa [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hne : (b.rank (-(l : ℤ))).Nonempty :=
      nonempty_rank_of_pos_weight ((mul_pos hcW hW₀).trans_le (hW _ hTest))
    have hld : (0 : ℤ) ≤ (b.K : ℤ) - l := (Window.rank_bounds H.width_le H.count_le hne).1
    have hk : b.K ≤ b.m := by
      have hKr : (b.K : ℝ) ≤ b.m := by linarith only [H.inside_gap, Nat.cast_nonneg (α := ℝ) b.K]
      exact_mod_cast hKr
    have hh : b.lowerMissing D 0 ≤ (A / cW) * w i * (cW * b.W 0) := by
      calc
        _ ≤ A * b.W 0 * w i := HM.1
        _ = _ := by field_simp [hcW.ne']
    have hRank' (j : ℕ) (hj : j ∈ Ioc (l / 2) l) : cW * b.W 0 ≤ b.W (-(j : ℤ)) := by
      apply hW
      push_cast
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (show (j : ℝ) ≤ l by exact_mod_cast (mem_Ioc.mp hj).2).trans hl'
    have hposg : 0 < b.g := Nat.lt_of_lt_of_le (by decide) H.g_large
    have hbound := missing_density_from_mass b D ((h.1.1 i).2.2.2.2.1)
      H.width_le H.count_le hk hposg l hl (by omega) (cW * b.W 0) (w i) (A / cW)
      (mul_pos hcW hW₀) hRank' hh
    exact hbound.trans (div_le_div_of_nonneg_right
      (by rw [show 2 * (A / cW) = 2 * A / cW by ring];
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hw₀.le) (by positivity))
  · intro p hp
    let n := ⌈p⌉₊
    have hpn : p ≤ (n : ℝ) := Nat.le_ceil p
    obtain ⟨B, hB, hU⟩ := pure_natural_polynomial hc₁ hδ hC hc hc₀ hTail hRank n
    let F := max 1 (2 * (B / cW) * (3 : ℝ)^p)
    let G := max B F
    have hG : 0 < G := hB.trans_le (le_max_left _ _)
    refine ⟨G, hG, ?_⟩
    intro s K h v w
    filter_upwards [hU s K h, pure_window_data c₁ δ hc₁ s K h] with
      i HU ⟨H, _, hW₀, he, hP, hroom⟩
    let b := v i
    let D := s.family i
    have hw₁ := shortWidth_pos s hδ.le K i
    have hw : 0 < w i := zero_lt_one.trans_le hw₁
    have hU' := real_polynomial_of_natural (B * b.W 0 * w i) (w i) (b.upper D)
      (by positivity) hw hpn HU
    have hW : ∀ j : ℤ, |(j : ℝ)| ≤ 1 / b.H → cW * b.W 0 ≤ b.W j :=
      short_rank_weight_uniform b η hη H he hP
    refine ⟨fun L => (hU' L).trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hW₀.le) hw.le) (by positivity)
    · intro l hl hl'
      have hltest : |(((l : ℕ) : ℤ) : ℝ)| ≤ 1 / b.H := by
        push_cast
        rwa [abs_of_nonneg (Nat.cast_nonneg _)]
      have hlrank := hW (l : ℤ) hltest
      have hne : (b.rank (l : ℤ)).Nonempty :=
        nonempty_rank_of_pos_weight ((mul_pos hcW hW₀).trans_le hlrank)
      obtain ⟨_, hKl, hgl, _⟩ := Window.rank_bounds H.width_le H.count_le hne
      change 0 ≤ (b.g : ℤ) - l at hgl
      change (b.K : ℤ) + l ≤ b.m at hKl
      have hgl' : l ≤ b.g := by omega
      have hbN : b.g ≤ b.N := by
        have hg' : (b.g : ℝ) ≤ b.N := by linarith only [H.outside_gap, Nat.cast_nonneg (α := ℝ) b.g]
        exact_mod_cast hg'
      have hRankW (j : ℤ) (hj : j ∈ Ioc ((l / 2 : ℕ) : ℤ) (l : ℤ)) : cW * b.W 0 ≤ b.W j := by
        have hh := mem_Ioc.mp hj
        have hj₀ : 0 ≤ j := by omega
        apply hW
        rw [abs_of_nonneg (by exact_mod_cast hj₀)]
        exact (show (j : ℝ) ≤ l by exact_mod_cast hh.2).trans hl'
      have hRankp (j : ℤ) (hj : j ∈ Ioc ((l / 2 : ℕ) : ℤ) (l : ℤ)) : b.p D l ≤ b.p D j := by
        have hh := mem_Ioc.mp hj
        have hj₀ : 0 ≤ j := by omega
        have he := Int.toNat_of_nonneg hj₀
        have hjl : j.toNat ≤ l := by omega
        have hk₀ : b.K + j.toNat ≤ b.m := by omega
        have hb := h.1.1 i
        have hd : 0 < (s.params i).d := by
          have hgv : 8 ≤ b.g := H.g_large
          change 8 ≤ (s.params i).d - K i at hgv
          omega
        have hm := positive_acceptance_antitone b D hb.2.2.2.2.1 hb.2.2.2.2.2.1 hd
          hroom H.count_le hbN hjl hk₀ (hjl.trans hgl')
        rwa [he] at hm
      have hTail' : b.upper D (l / 2) ≤ (B / cW) * (cW * b.W 0) * w i *
          (1 + ((l / 2 : ℕ) : ℝ) / w i)^(-p) := by
        refine (hU' (l / 2)).trans_eq ?_
        field_simp [hcW.ne']
      have hh := accepted_density_from_polynomial b D l hl hgl' (cW * b.W 0)
        (w i) (B / cW) (mul_pos hcW hW₀) hw₁ (by positivity) p hp hRankW hRankp hTail'
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end WindowRanks
