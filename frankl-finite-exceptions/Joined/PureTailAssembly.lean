module

public import Joined.ExponentialTailSum
public import Joined.PolynomialFromExponential

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

theorem pure_acceptance_tail_from_comparison {a : Parameters} (v : Split a)
    (D : Family a.n) (N L : ℕ) (hN : 0 < N) (hNJ : N ≤ a.r * v.K / 10)
    (hs : 1 ≤ s) (c : ℝ) (hc : 0 < c) (C' d : ℝ) (hC' : 0 ≤ C') (hd : 0 < d)
    (hweight : ∀ j : ℕ, v.W j ≤ v.W 0 * Real.exp (v.ell * j))
    (hℓ : v.ell * s ≤ c / 2)
    (hpre : ∀ j : ℕ, L < j → j < N → v.p D j ≤ Real.exp (-(c * (j : ℝ) / s)))
    (hTail : ∀ j : ℕ, N ≤ j → j ≤ min v.g (a.r * v.K / 10) →
      v.upper D (j - 1) ≤ C' * Real.exp (-(d * a.r)) * v.lowerMissing D 0) :
    v.upper D L ≤ (1 + 2 / c) * v.W 0 * s * Real.exp (-((c / 2) * (L : ℝ) / s)) +
      C' * Real.exp (-(d * a.r)) * v.lowerMissing D 0 := by
  let J := min v.g (a.r * v.K / 10)
  have hclip : N ≤ J ∨ J = v.g := by
    by_cases H : N ≤ v.g
    · exact Or.inl (le_min H hNJ)
    · exact Or.inr (min_eq_left ((le_of_not_ge H).trans hNJ))
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hco : (1 : ℝ) + 1 / (c / 2) = 1 + 2 / c := by ring
  rw [← hco]
  refine exponential_tail_from_comparison v D L N J (c/2) s C' d (by positivity) hs
    hC' hd hN (min_le_left _ _) hclip ?_ hTail
  intro j hL hJ
  have hw : 0 ≤ v.W 0 := by unfold Split.W; positivity
  have hp : 0 ≤ v.p D j := by unfold Split.p; positivity
  have hlin : v.ell * (j : ℝ) ≤ (c / 2) * (j : ℝ) / s := by
    apply (le_div_iff₀ hs₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg (α := ℝ) j)]
  calc
    _ ≤ (v.W 0 * Real.exp (v.ell * j)) * Real.exp (-(c * (j : ℝ) / s)) :=
      mul_le_mul (hweight j) (hpre j hL hJ) hp (by positivity)
    _ = v.W 0 * Real.exp (v.ell * j - c * (j : ℝ) / s) := by
      rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [hlin, show c * (j : ℝ) / s = 2 * ((c / 2) * j / s) by ring])) hw

set_option maxHeartbeats 1250000 in
/-- The pure-split upper-tail estimate follows from the pointwise
estimate of §22.3(1) together with the proved §22.3(4). -/
theorem pure_exponential_tail_of_rank_bound (c₁ δ C c : ℝ)
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c)
    (hRank : PureExponentialRanks c₁ δ C c) :
    ∃ C' d : ℝ, 0 < C' ∧ 0 < d ∧ PureExponentialTail c₁ δ C' d := by
  obtain ⟨A, d, hA, hd, hsum⟩ := rank_tail_summation c₁ hc₁ c hc
  let C' := max C (max A (1 + 2 / c))
  let d' := min (c / 2) d
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  have hd' : 0 < d' := lt_min (by positivity) hd
  refine ⟨C', d', hC', hd', ?_⟩
  intro s K h v w
  have hB := boundary_of_tail_setting s K h
  have hwidth := h.2.2.1
  have hA' := h.2.2.2.2.1
  have hpure := h.1
  have hz : LittleO (fun _i : ℕ => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro u hu
    exact Eventually.of_forall (fun i => by simp [mul_nonneg hu.le])
  have hscale := short_width_scale_small hpure hwidth hc₁ hδ hA' rank_ratios h.2.2.2.1
  let μ := min 1 (c / 2)
  have hμ : 0 < μ := lt_min (by norm_num) (by positivity)
  obtain ⟨R, hR⟩ := exists_nat_gt C
  have hP : Tendsto (fun i => (v i).P) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hA'.1)
  filter_upwards [hRank s K h, hsum s K (fun _ => 0) hB hz, pure_window_data c₁ δ hc₁ s K h,
    (tendsto_atTop.mp hP) 10, (tendsto_order.mp hscale).2 μ hμ,
    (tendsto_atTop.mp hpure.2.1) R] with i HR HS ⟨H, hH, hW₀, hell, hP₀, _⟩ HP Hℓ HR₀
  let a := s.params i
  let b := v i
  let S := (b.transition (s.family i) δ)
  let N := a.r * S
  have hw := shortWidth_pos s hδ.le K i
  have hw₀ : 0 < w i := zero_lt_one.trans_le hw
  have hS : 0 < S := by
    have hw' : (1 : ℝ) ≤ (S : ℝ) := hw
    exact_mod_cast (show (0 : ℝ) < (S : ℝ) from zero_lt_one.trans_le hw')
  have haR : 0 < a.r := Nat.lt_of_lt_of_le (by decide) H.r_large
  have hN : 0 < N := Nat.mul_pos haR hS
  have hP₁ : 0 < b.P := (by norm_num : 0 < (10 : ℝ)).trans_le HP
  have hKK : b.P^2 = (b.K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hSR : (S : ℝ) ≤ b.P := by
    change w i ≤ b.P
    have hineq : w i * b.H ≤ 1 := Hℓ.le.trans (min_le_left _ _)
    have hH' : 1 / b.P ≤ b.H := by unfold Split.H; linarith only [hell]
    have hh := mul_le_mul_of_nonneg_left hH' hw₀.le
    rw [mul_one_div] at hh
    exact (div_le_one hP₁).mp (hh.trans hineq)
  have hSK : 10 * S ≤ b.K := by
    have hh := mul_le_mul_of_nonneg_left hSR (show (0 : ℝ) ≤ 10 by norm_num)
    have hp := mul_le_mul_of_nonneg_right HP hP₁.le
    have h₁ : (10 : ℝ) * S ≤ b.K := by nlinarith only [hh, hp, hKK]
    exact_mod_cast h₁
  have hNJ : N ≤ a.r * b.K / 10 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
    simpa only [N, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using Nat.mul_le_mul_left a.r hSK
  have hℓ : b.ell * w i ≤ c / 2 := by
    have hh : b.ell ≤ b.H := by unfold Split.H; linarith only [one_div_nonneg.mpr hP₁.le]
    have hh' := (mul_le_mul_of_nonneg_left hh hw₀.le).trans (Hℓ.le.trans (min_le_right _ _))
    simpa only [mul_comm] using hh'
  have hR₀' : (R : ℝ) ≤ a.r := by exact_mod_cast HR₀
  have hC_R : C ≤ (a.r : ℝ) := hR.le.trans hR₀'
  have hTail (j : ℕ) (hj : N ≤ j) (hjJ : j ≤ min b.g (a.r * b.K / 10)) :
      b.upper (s.family i) (j - 1) ≤ A * Real.exp (-(d * a.r)) * b.lowerMissing (s.family i) 0 := by
    have hp (k : ℕ) (hk : j ≤ k) : b.p (s.family i) k ≤ Real.exp (-(c * a.r)) := by
      have hh : (a.r : ℝ) * w i ≤ k := by
        change (a.r : ℝ) * (S : ℝ) ≤ k
        exact_mod_cast hj.trans hk
      have htest := HR k ((mul_le_mul_of_nonneg_right hC_R hw₀.le).trans hh)
      change b.p (s.family i) k ≤ Real.exp (-(c * min ((k : ℝ) / w i) a.r)) at htest
      simpa only [min_eq_right ((le_div_iff₀ hw₀).mpr hh)] using htest
    have hh := HS.1 j (by omega : 0 < j) hjJ hp
    change b.upper (s.family i) (j - 1) ≤
      A * Real.exp (-(d * a.r)) * b.lowerMissing (s.family i) ((j - 0 - 1) / (a.r - 1)) at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold Split.lowerMissing density
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro X hx
    obtain ⟨hX, hD, hlow⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hX, hD, hlow.trans (neg_nonpos.mpr (Int.natCast_nonneg _))⟩
  intro L HL
  have hpre (j : ℕ) (hL : L < j) (hJ : j < N) :
      b.p (s.family i) j ≤ Real.exp (-(c * (j : ℝ) / w i)) := by
    have hCscaled := mul_le_mul_of_nonneg_right (show C ≤ C' from le_max_left _ _) hw₀.le
    have hj' : (L : ℝ) ≤ j := by exact_mod_cast hL.le
    have htest := HR j (hCscaled.trans (HL.trans hj'))
    have hJ' : (j : ℝ) ≤ (a.r : ℝ) * w i := by
      change (j : ℝ) ≤ (a.r : ℝ) * (S : ℝ)
      exact_mod_cast hJ.le
    change b.p (s.family i) j ≤ Real.exp (-(c * min ((j : ℝ) / w i) a.r)) at htest
    have hdiv : (j : ℝ) / w i ≤ (a.r : ℝ) := (div_le_iff₀ hw₀).mpr hJ'
    simpa only [min_eq_left hdiv, mul_div_assoc] using htest
  have hsum' := pure_acceptance_tail_from_comparison b (s.family i) N L hN hNJ hw c hc A d
    hA.le hd (pure_short_rank_weight b (min 1 c₁) H) hℓ hpre hTail
  refine hsum'.trans (add_le_add ?_ ?_)
  · have hCw : 1 + 2 / c ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
    have hNon : 0 ≤ b.W 0 * w i := by positivity
    have hdw : d' ≤ c / 2 := min_le_left _ _
    have hE := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdw (Nat.cast_nonneg (α := ℝ) L)) hw₀.le))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCw hW₀.le) hw₀.le)
      hE (Real.exp_pos _).le (by positivity)
  · have hCd : A ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
    have hdw : d' ≤ d := min_le_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hCd
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdw (Nat.cast_nonneg _))))
      (Real.exp_pos _).le hC'.le) (by unfold Split.lowerMissing density; positivity)

/-- Thus for the pure-split polynomial tail only the pointwise
part of §22.3, with its stated constants, remains as an input. -/
theorem polynomial_tail_of_pointwise (c₁ δ C c : ℝ)
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c)
    (hRank : PureExponentialRanks c₁ δ C c) : Stmt_22_4 c₁ δ := by
  obtain ⟨C', d, hC', hd, hTail⟩ := pure_exponential_tail_of_rank_bound c₁ δ C c hc₁ hδ hC hc hRank
  exact polynomial_tail_of_exponential c₁ δ C' d C c hc₁ hδ hC' hd hc hTail hRank


/-- The full statement of §22.4, conditional only on the exact
pointwise statement of §22.3(1). The same δ₀ is retained. -/
theorem polynomial_tail_from_section_22_3a (c₁ : ℝ) (hc₁ : 0 < c₁) :
    Stmt_22_3a c₁ → ∃ δ : ℝ, δ ∈ Set.Ioo 0 1 ∧ Stmt_22_4 c₁ δ := by
  rintro ⟨δ, C, c, hδ, hC, hc, h⟩
  have hC₀ : 0 < C := (by norm_num : (0 : ℝ) < 4000).trans_le hC
  have hp : PureExponentialRanks c₁ δ C c := by
    intro s K H
    have hz : LittleO (fun _i => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
      intro u hu
      exact Eventually.of_forall (fun i => by simp [mul_nonneg hu.le])
    filter_upwards [h s K (fun _ => 0) H hz] with i HI
    intro j hj
    have hw := shortWidth_pos s hδ.1.le K i
    have hj' : 0 < j := by
      have h := (mul_pos hC₀ (zero_lt_one.trans_le hw)).trans_le hj
      exact_mod_cast h
    exact HI j hj' hj
  exact ⟨δ, hδ, polynomial_tail_of_pointwise c₁ δ C c hc₁ hδ.1 hC₀ hc hp⟩

end WindowRanks
