module

public import Joined.Mean.RowInputLimit

@[expose] public section

/-! (33.1) and the change of `P·Eψ(T/P)` for one row of every fitting design, as limits. -/

open Finset Filter Window WindowRanks WindowShort WindowLong Window.Pairs
open scoped BigOperators Topology

namespace WindowMean

/-- The three one-row estimates; `C'` is fixed before `Q` and `δ`, `η` is arbitrary. -/
structure RowEstimate {a : Parameters} {b : Split a} {D : Design b} {Q₀ : Row b.N} {N : ℕ}
    (r : RowPlace D Q₀ (clipM b N) (clipL b)) (X : Parts b) (q : PrecisionScore a.n)
    (B : Family a.n) (δ C' η : ℝ) : Prop where
  weighted : b.P*∑ x, D.mass x*((RowInput.freeError r X q B δ x)^2*
    lineWeight b.cStar (6+b.cStar) (RowInput.freeScore r X q x)) ≤ (C'+η)*q.budget b
  large : b.P*∑ x, D.mass x*(if 3*δ < |RowInput.freeError r X q B δ x| then
    (RowInput.freeError r X q B δ x)^2 else 0) ≤ η*q.budget b
  shift : |b.P*(∑ x : D.Outcome, D.mass x*gaussPrim b.cStar
        ((recoveryCutoff b q B N δ (r.chain x.1 x.2):ℝ)/b.P)) -
      testMean b B q N δ - ∑ x : D.Outcome, D.mass x*centralScore q (r.chain x.1 x.2)| ≤ η*q.budget b

/-- The finite step: all error terms are small once the sizes are below `κ`. -/
theorem row_estimate_of_sizes {a : Parameters} {b : Split a} {D : Design b} {Q₀ : Row b.N} {N : ℕ}
    {r : RowPlace D Q₀ (clipM b N) (clipL b)} {X : Parts b} {q : PrecisionScore a.n}
    {B : Family a.n} {δ C R κ : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) (hR : 1 ≤ R) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h : RowInput r X q B δ C (R*q.budget b/q.scale) (R*q.budget b/b.P))
    (hS : 0 < q.scale) (hU : 1 ≤ q.budget b) (h₁ : b.P^(-(2/5):ℝ) ≤ κ)
    (h₂ : q.budget b/q.scale ≤ κ) (h₃ : b.P^(4/5:ℝ)/q.scale ≤ κ) (h₄ : q.budget b/b.P ≤ κ)
    (h₅ : q.scale/b.P ≤ κ) :
    RowEstimate r X q B δ (2*Real.exp 12*C)
      ((2*Real.exp 12+1/δ^2+3/δ+20)*C*R^2*Real.sqrt κ) := by
  have hP₁ := h.P_pos
  have hP : 0 < b.P := by linarith
  set U := q.budget b
  set S := q.scale
  have hU₀ : 0 < U := by linarith
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hκs : κ ≤ Real.sqrt κ := by
    calc κ = Real.sqrt κ*Real.sqrt κ := (Real.mul_self_sqrt hκ.le).symm
      _ ≤ Real.sqrt κ*1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hκ₁) hsκ.le
      _ = _ := mul_one _
  have hsC : Real.sqrt C ≤ C := by
    calc _ ≤ Real.sqrt (C^2) := Real.sqrt_le_sqrt (by nlinarith only [hC])
      _ = C := Real.sqrt_sq (by linarith)
  have hRR : R ≤ R^2 := by nlinarith only [hR]
  have hCR : 1 ≤ C*R^2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hR)
  have hroot : Real.sqrt (b.P^(-(2/5):ℝ)) = b.P^(-(1/5):ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hP.le]; norm_num
  have e₁ : b.P*b.P^(-(1/5):ℝ) = b.P^(4/5:ℝ) := by
    nth_rw 1 [← Real.rpow_one b.P]
    rw [← Real.rpow_add hP]; norm_num
  -- the coefficient of `P·‖Δ/P‖`
  have hG : 2*Real.sqrt (b.P^(-(2/5):ℝ)+R*U/S*Real.sqrt C) ≤ 3*(C*R)*Real.sqrt κ := by
    have h₆ : b.P^(-(2/5):ℝ)+R*U/S*Real.sqrt C ≤ (3/2*(C*R))^2*κ := by
      have h₇ : R*U/S*Real.sqrt C ≤ R*κ*C := by
        rw [mul_div_assoc]; gcongr
      have h₈ : 1 ≤ C*R := one_le_mul_of_one_le_of_one_le hC hR
      have h₉ : C*R ≤ (C*R)^2 := by nlinarith only [h₈]
      have := mul_le_mul_of_nonneg_right h₉ hκ.le
      have := mul_le_mul_of_nonneg_right h₈ hκ.le
      nlinarith only [h₁,h₇,this,mul_le_mul_of_nonneg_right h₉ hκ.le,mul_nonneg (sq_nonneg (C*R)) hκ.le]
    calc _ ≤ 2*Real.sqrt ((3/2*(C*R))^2*κ) := by gcongr
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]; ring
  have hD : 2*b.P*(R*U/b.P)^2 ≤ 2*R^2*Real.sqrt κ*U := by
    have : 2*b.P*(R*U/b.P)^2 = 2*R^2*(U/b.P)*U := by field_simp
    rw [this]; gcongr; exact h₄.trans hκs
  have hPd : b.P*(R*U/b.P) = R*U := by field_simp
  have hbig (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 2*Real.exp 12+1/δ^2+3/δ+20) :
      c*(C*R^2)*Real.sqrt κ*U ≤ (2*Real.exp 12+1/δ^2+3/δ+20)*C*R^2*Real.sqrt κ*U := by
    have : 0 ≤ C*R^2*Real.sqrt κ*U := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hc' this]
  have hexp : 0 < Real.exp 12 := Real.exp_pos _
  have hd₁ : 0 < 1/δ := by positivity
  have hd₂ : 0 < 1/δ^2 := by positivity
  have hRC : R ≤ C*R^2 := hRR.trans (le_mul_of_one_le_left (sq_nonneg _) hC)
  have hR2C : R^2 ≤ C*R^2 := le_mul_of_one_le_left (sq_nonneg _) hC
  have hw₀ : 0 ≤ Real.sqrt κ*U := by positivity
  refine ⟨h.weighted.trans ?_,(h.large hδ).trans ?_,(h.shift (by linarith)).trans ?_⟩
  · rw [hPd,hroot]
    have t₁ : b.P*(R*U/S*b.P^(-(1/5):ℝ)) ≤ C*R^2*(Real.sqrt κ*U) := by
      have : b.P*(R*U/S*b.P^(-(1/5):ℝ)) = R*(b.P^(4/5:ℝ)/S)*U := by rw [← e₁]; ring
      rw [this]
      calc _ ≤ (C*R^2)*Real.sqrt κ*U := by gcongr; exact h₃.trans hκs
        _ = _ := by ring
    have t₂ := mul_le_mul_of_nonneg_right hG (by positivity : 0 ≤ R*U)
    have t₃ : 2*R^2*Real.sqrt κ*U ≤ 2*(C*R^2*(Real.sqrt κ*U)) := by
      have := mul_le_mul_of_nonneg_right hR2C hw₀; linarith
    have t₄ := hbig (2*Real.exp 12+5) (by positivity) (by
      have : 0 < 3/δ := by positivity
      linarith)
    have t₅ := mul_le_mul_of_nonneg_left t₁ (by positivity : 0 ≤ 2*Real.exp 12)
    linarith
  · have hroot₄ : Real.sqrt (b.P^(-4:ℝ)) = b.P^(-2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hP.le]; norm_num
    have p₁ : b.P*b.P^(-4:ℝ) ≤ κ := by
      have : b.P*b.P^(-4:ℝ) = b.P^(-3:ℝ) := by
        nth_rw 1 [← Real.rpow_one b.P]
        rw [← Real.rpow_add hP]; norm_num
      rw [this]
      exact (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)).trans h₁
    have p₂ : b.P*b.P^(-2:ℝ) ≤ 1 := by
      have : b.P*b.P^(-2:ℝ) = b.P^(-1:ℝ) := by
        nth_rw 1 [← Real.rpow_one b.P]
        rw [← Real.rpow_add hP]; norm_num
      rw [this]
      exact Real.rpow_le_one_of_one_le_of_nonpos hP₁ (by norm_num)
    have t₁ : 2*(b.P*(b.P^(-4:ℝ)/(4*δ^2)+R*U/S*Real.sqrt (b.P^(-4:ℝ)))) ≤
        (1/δ^2+2)*(C*R^2)*Real.sqrt κ*U := by
      rw [hroot₄]
      have a₁ : 2*(b.P*(b.P^(-4:ℝ)/(4*δ^2))) ≤ 1/δ^2*(C*R^2*(Real.sqrt κ*U)) := by
        have : 2*(b.P*(b.P^(-4:ℝ)/(4*δ^2))) = 1/2*(1/δ^2)*(b.P*b.P^(-4:ℝ)) := by field_simp; ring
        rw [this]
        have b₁ : κ ≤ C*R^2*(Real.sqrt κ*U) := by
          calc κ ≤ Real.sqrt κ := hκs
            _ ≤ Real.sqrt κ*U := le_mul_of_one_le_right hsκ.le hU
            _ ≤ _ := le_mul_of_one_le_left hw₀ hCR
        have := mul_le_mul_of_nonneg_left (p₁.trans b₁) hd₂.le
        have : 0 ≤ 1/δ^2*(b.P*b.P^(-4:ℝ)) := by positivity
        linarith
      have a₂ : 2*(b.P*(R*U/S*b.P^(-2:ℝ))) ≤ 2*(C*R^2*(Real.sqrt κ*U)) := by
        have b₁ : R*U/S*(b.P*b.P^(-2:ℝ)) ≤ R*(U/S)*1 := by rw [mul_div_assoc]; gcongr
        have b₂ : R*(U/S) ≤ C*R^2*(Real.sqrt κ*U) := by
          calc _ ≤ C*R^2*Real.sqrt κ := by gcongr; exact h₂.trans hκs
            _ ≤ C*R^2*Real.sqrt κ*U := le_mul_of_one_le_right (by positivity) hU
            _ = _ := by ring
        linarith
      linarith
    have t₂ : 2*Real.sqrt (b.P^(-(2/5):ℝ)+R*U/S*Real.sqrt C)*(b.P*(R*U/b.P)/δ) ≤
        3*(1/δ)*(C*R^2)*Real.sqrt κ*U := by
      rw [hPd]
      calc _ ≤ 3*(C*R)*Real.sqrt κ*(R*U/δ) := by gcongr
        _ = _ := by ring
    have t₃ : 2*R^2*Real.sqrt κ*U ≤ 2*(C*R^2*(Real.sqrt κ*U)) := by
      have := mul_le_mul_of_nonneg_right hR2C hw₀; linarith
    have t₄ := hbig (1/δ^2+3/δ+4) (by positivity) (by linarith [Real.exp_pos 12])
    have t₅ : 3*(1/δ)*(C*R^2)*Real.sqrt κ*U = 3/δ*(C*R^2)*Real.sqrt κ*U := by ring
    linarith
  · have p₁ : b.P^2*b.P^(-(2/5):ℝ) = (b.P^(4/5:ℝ))^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add hP,← Real.rpow_mul hP.le]
      norm_num
    have p₂ : b.P^(4/5:ℝ) ≤ κ*S := (div_le_iff₀ hS).mp h₃
    have p₃ : S ≤ κ*b.P := (div_le_iff₀ hP).mp h₅
    have p₄ : S^2/b.P^2 ≤ κ := by
      rw [← div_pow]
      calc (S/b.P)^2 ≤ κ^2 := pow_le_pow_left₀ (by positivity) h₅ 2
        _ ≤ κ := by nlinarith only [hκ,hκ₁]
    have e₂ : 72*C*S^6/b.P^4+2*b.P^2*b.P^(-(2/5):ℝ) ≤ (11*C*κ*S)^2 := by
      have a₁ : 72*C*S^6/b.P^4 ≤ 72*C*(κ*S)^2 := by
        have : 72*C*S^6/b.P^4 = 72*C*(S^2/b.P^2*S)^2 := by field_simp
        rw [this]; gcongr
      have a₂ : 2*b.P^2*b.P^(-(2/5):ℝ) ≤ 2*(κ*S)^2 := by
        rw [mul_assoc,p₁]; gcongr
      have a₃ : 72*C+2 ≤ (11*C)^2 := by nlinarith only [hC]
      have := mul_le_mul_of_nonneg_right a₃ (sq_nonneg (κ*S))
      calc _ ≤ (72*C+2)*(κ*S)^2 := by linarith
        _ ≤ _ := this
        _ = _ := by ring
    have e₃ := Real.sqrt_le_sqrt e₂
    rw [Real.sqrt_sq (by positivity)] at e₃
    calc _ ≤ R*U/S*(11*C*κ*S) := by gcongr
      _ = 11*(C*R)*κ*U := by field_simp
      _ ≤ 11*(C*R^2)*Real.sqrt κ*U := by gcongr
      _ ≤ _ := hbig 11 (by norm_num) (by have : 0 < 3/δ := by positivity
                                         linarith)

end WindowMean

namespace WindowMean

/-- (33.1) and the shift for every fitting row, eventually. `C'` comes before `C₀`, `β`,
`Q`, `δ` and `η`. -/
theorem row_estimate {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ C₀ β : ℝ, 1 ≤ C₀ → 0 < β → β ≤ 1 →
      ∀ N : ℕ, 0 < N → ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        let b := Split.pure (s.params i) (K i)
        ∀ X : Parts b, ScoreFacts b (s.family i) (q i) C₀ →
        ∀ (D : Design b) (z : ℕ), D.Fits z (q i).scale β (q i).coeff X.φ X.ψ → D.Sorted →
        ∀ (Q₀ : Row b.N), RowShare D Q₀ → ∀ r : RowPlace D Q₀ (clipM b N) (clipL b),
          RowEstimate r X (q i) (s.family i) δ C' η := by
  obtain ⟨C,hC,hin⟩ := row_input h
  refine ⟨2*Real.exp 12*C,by positivity,?_⟩
  intro C₀ β hC₀ hβ hβ' N hN δ hδ hδ' η hη
  obtain ⟨R,hR,hin⟩ := hin C₀ β hC₀ hβ hβ'
  set A := (2*Real.exp 12+1/δ^2+3/δ+20)*C*R^2 with hA
  have hA₀ : 0 < A := by positivity
  set κ := min 1 ((η/A)^2) with hκ
  have hκ₀ : 0 < κ := by positivity
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hAκ : A*Real.sqrt κ ≤ η := by
    have : Real.sqrt κ ≤ η/A := by
      rw [Real.sqrt_le_left (by positivity)]
      exact min_le_right _ _
    rw [le_div_iff₀ hA₀] at this; linarith
  have hs := h.1
  have hCase := h.2.2.1
  have hLoc := h.2.2.2.2.1
  have hq := h.2.2.2.2.2.2.1
  have hL := h.2.2.2.2.2.2.2.2.1
  have hPT := location_P_tendsto hs hCase hLoc
  have hg := (node_short_growth hs hCase hLoc hq hL).2
  have hpow (e : ℝ) (he : 0 < e) : ∀ᶠ i in atTop,
      (Split.pure (s.params i) (K i)).P^(-e) ≤ κ :=
    ((tendsto_rpow_neg_atTop he).comp hPT).eventually (ge_mem_nhds hκ₀)
  filter_upwards [hin N hN δ hδ hδ',hg,hL,long_scale_le hq κ hκ₀,hpow (2/5) (by norm_num),
    hpow (49/50) (by norm_num),hpow (19/100) (by norm_num),hpow (99/100) (by norm_num),
    hPT.eventually_ge_atTop 1]
    with i hin hg hL hSP p₁ p₂ p₃ p₄ hP
  intro b X hX D z hD hs' Q₀ hQ r
  have hP₀ : 0 < b.P := by linarith
  obtain ⟨-,hU,hUD,-⟩ := hg
  change 1 ≤ (q i).budget b at hU
  change (q i).budget b ≤ b.P^(1/100:ℝ) at hUD
  change b.P^(99/100:ℝ) ≤ (q i).scale at hL
  have hS₀ : 0 < (q i).scale := lt_of_lt_of_le (by positivity) hL
  have e (x y : ℝ) : b.P^x/b.P^y = b.P^(-(y-x)) := by
    rw [← Real.rpow_sub hP₀]; ring_nf
  have k := row_estimate_of_sizes (r := r) (X := X) (B := s.family i) hδ hC hR hκ₀ hκ₁
    (hin X hX D z hD hs' Q₀ hQ r) hS₀ hU p₁
    (by
      calc _ ≤ b.P^(1/100:ℝ)/b.P^(99/100:ℝ) := by gcongr
        _ ≤ κ := by rw [e]; norm_num; exact p₂)
    (by
      calc _ ≤ b.P^(4/5:ℝ)/b.P^(99/100:ℝ) := by gcongr
        _ ≤ κ := by rw [e]; norm_num; exact p₃)
    (by
      calc _ ≤ b.P^(1/100:ℝ)/b.P^(1:ℝ) := by rw [Real.rpow_one]; gcongr
        _ ≤ κ := by rw [e]; norm_num; exact p₄)
    (by rw [div_le_iff₀ hP₀]; exact hSP.2)
  obtain ⟨k₁,k₂,k₃⟩ := k
  have hUnn : 0 ≤ (q i).budget b := by linarith
  refine ⟨k₁.trans ?_,k₂.trans ?_,k₃.trans ?_⟩ <;>
  · first
    | exact mul_le_mul_of_nonneg_right (by linarith) hUnn
    | exact mul_le_mul_of_nonneg_right hAκ hUnn

end WindowMean
