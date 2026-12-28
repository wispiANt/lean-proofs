module

public import Joined.Long.LongRates
public import Joined.Mean.FreeError
public import Joined.Mean.RowCutoff
public import Joined.Short.LowerSizes

@[expose] public section

/-! The facts of §30 on one row under the uniform law, in the form used for the return from
the tilted law: moments of the error, of the cutoff and of the central score. -/

open Finset Filter Window WindowRanks WindowShort WindowLong
open scoped BigOperators Topology

namespace WindowMean

variable {a : Parameters}

/-- `C` is fixed before `Q` and `δ`. -/
structure UniformRow (b : Split a) (q : PrecisionScore a.n) (B : Family a.n) (Q : ℕ)
    (δ C : ℝ) : Prop where
  weighted : b.P * expectation (univ : Finset (ChainOrders b)) (fun o =>
    (cutoffError b q B Q δ o)^2 * lineWeight b.cStar 6 (centralScore q o / b.P)) ≤ C * q.budget b
  square : expectation (univ : Finset (ChainOrders b)) (fun o =>
    (cutoffError b q B Q δ o)^2) ≤ b.P^(-(2/5) : ℝ)
  fourth : expectation (univ : Finset (ChainOrders b)) (fun o =>
    (cutoffError b q B Q δ o)^4) ≤ b.P^(-(2/5) : ℝ)
  eighth : expectation (univ : Finset (ChainOrders b)) (fun o =>
    (cutoffError b q B Q δ o)^8) ≤ C
  center : expectation (univ : Finset (ChainOrders b)) (centralScore q) = 0
  large : expectation (univ : Finset (ChainOrders b)) (fun o =>
    if 2*δ < |cutoffError b q B Q δ o| then (cutoffError b q B Q δ o)^4 else 0) ≤ b.P^(-4 : ℝ)
  cutoff : ∀ k ∈ ({2,4,6} : Finset ℕ), expectation (univ : Finset (ChainOrders b)) (fun o =>
    (recoveryCutoff b q B Q δ o : ℝ)^k) ≤ C * q.scale^k
  score : ∀ k ∈ ({2,4,6} : Finset ℕ), expectation (univ : Finset (ChainOrders b)) (fun o =>
    (centralScore q o)^k) ≤ C * q.scale^k

theorem expectation_cs {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (expectation s fun o => f o * g o)^2 ≤ (expectation s fun o => f o^2)*expectation s fun o => g o^2 := by
  unfold expectation
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq s f g) (sq_nonneg _)

theorem central_mean {b : Split a} (hm : b.m ≤ a.n) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N)
    {q : PrecisionScore a.n} {C : ℝ} (hq : WindowShort.ScoreFacts b q C) :
    expectation (univ : Finset (ChainOrders b)) (centralScore q) = 0 := by
  have hI := hq.inside
  have hO := hq.outside
  rw [← sum_insideCoeff hm] at hI
  rw [← sum_outsideCoeff hm] at hO
  let U (e : Equiv.Perm (Fin b.m)) := score (insideCoeff hm q.coeff) (orderedPrefix e b.K)
  let V (e : Equiv.Perm (Fin b.N)) := score (outsideCoeff hm q.coeff) (orderedPrefix e b.g)
  have he : centralScore (b := b) q = fun o => U o.1*1+1*V o.2 := by
    funext o
    unfold centralScore
    rw [chain_score hm]
    simp [U,V,score,insideCoeff,outsideCoeff]
  have hU : (𝔼 e, U e) = 0 := prefix_mean_zero hK hI
  have hV : (𝔼 e, V e) = 0 := prefix_mean_zero hg hO
  rw [he,expectation_add,chain_expectation_mul U fun _ => 1,chain_expectation_mul (fun _ => 1) V,hU,hV]
  simp

set_option maxHeartbeats 600000 in
theorem uniform_row {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    (hS : LongScale s K q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ, 0 < Q → ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ᶠ i in atTop,
      UniformRow (Split.pure (s.params i) (K i)) (q i) (s.family i) Q δ C := by
  obtain ⟨H,hH,hw⟩ := lemma_30_1_c hs hCase hLoc hq 6 le_rfl
  obtain ⟨C₂,h₂,m₂⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 2) (by norm_num) (by norm_num)
  obtain ⟨C₄,h₄,m₄⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 4) (by norm_num) (by norm_num)
  obtain ⟨C₆,h₆,m₆⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 6) (by norm_num) (by norm_num)
  obtain ⟨C₈,h₈,m₈⟩ := lemma_30_1_a hs hCase hLoc hq hS (k := 8) (by norm_num) (by norm_num)
  obtain ⟨C₀,c,E,hC₀,hc,hE,hr⟩ := recovery_facts hs hCase hLoc hq
  have hPT := location_scale_tendsto hs hCase hLoc
  let F := (Nat.factorial 8 : ℝ)*(2*Real.exp 2)
  have hF : 0 < F := by positivity
  refine ⟨1+H+C₂+C₄+C₆+F+2^7*(C₈+F),by linarith [mul_pos (by norm_num : (0:ℝ) < 2^7) (add_pos h₈ hF)],?_⟩
  intro Q hQ δ hδ hδ'
  let G := 2^7*(C₈+F)
  filter_upwards [hw Q hQ δ hδ hδ',m₂ Q hQ δ hδ hδ',m₄ Q hQ δ hδ hδ',m₆ Q hQ δ hδ hδ',
    m₈ Q hQ δ hδ hδ',hr Q hQ,location_fractions hs hCase hLoc,lemma_30_1_b hs hCase hLoc hq hQ hδ hδ',
    lemma_30_1_b_uniform hs hCase hLoc hq hQ hδ hδ' 9,hS,
    eventually_power_gap hPT (show (0:ℝ) < 99/100 by norm_num) C₀,
    long_scale_le hq 1 one_pos,hPT.eventually_ge_atTop (max 2 G)]
    with i hw m₂ m₄ m₆ m₈ hr hFr hb hbad hS hSC hSP hbig
  set b := Split.pure (s.params i) (K i)
  set S := (q i).scale
  rw [Real.rpow_zero,mul_one] at hSC
  have hP := hr.P_pos
  have hP₂ : 2 ≤ b.P := (le_max_left _ _).trans hbig
  have hG : G ≤ b.P := (le_max_right _ _).trans hbig
  have hSC' : C₀ ≤ S := hSC.trans hS
  have hS₀ : 0 < S := by linarith
  have hSP : S ≤ b.P := by simpa using hSP.2
  have hbudget := hr.budget
  have even (k : ℕ) (hk : Even k) (x : ℝ) : |x|^k = x^k := hk.pow_abs x
  have hcen (k : ℕ) (hk : Even k) (hk' : k ≤ 8) :
      expectation (univ : Finset (ChainOrders b)) (fun o => (centralScore (q i) o)^k) ≤ F*S^k := by
    have h := central_moment hr hFr.2.2.2 (B := S) hSC' le_rfl k
    have e : (fun o : ChainOrders b => (centralScore (q i) o)^k) =
        fun o => S^k*|centralScore (q i) o/S|^k := by
      funext o
      rw [even k hk,div_pow,mul_div_cancel₀ _ (pow_pos hS₀ k).ne']
    rw [e,expectation_const_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk') (by positivity)
  let e := cutoffError b (q i) (s.family i) Q δ
  let bad : ChainOrders b → ℝ := fun o => if 2*δ < |e o| then 1 else 0
  change expectation univ bad*b.P^9 ≤ 1 at hbad
  have e8 : expectation (univ : Finset (ChainOrders b)) (fun o => (e o)^8) ≤ G := by
    have hpt (o : ChainOrders b) : (e o)^8 ≤ 2^7/b.P^8*((recoveryCutoff b (q i) (s.family i) Q δ o:ℝ)^8) +
        2^7/b.P^8*(centralScore (q i) o)^8 := by
      have : e o = ((recoveryCutoff b (q i) (s.family i) Q δ o:ℝ) + -(centralScore (q i) o))/b.P := by
        simp only [e,cutoffError]; ring
      rw [this,div_pow]
      have h := add_pow_le (a := |(recoveryCutoff b (q i) (s.family i) Q δ o:ℝ)|)
        (b := |centralScore (q i) o|) (abs_nonneg _) (abs_nonneg _) 8
      rw [even 8 (by decide),even 8 (by decide)] at h
      have h' := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (recoveryCutoff b (q i) (s.family i) Q δ o:ℝ)
        (-(centralScore (q i) o))) 8
      rw [even 8 (by decide),abs_neg] at h'
      calc _ ≤ (2^(8-1)*((recoveryCutoff b (q i) (s.family i) Q δ o:ℝ)^8+(centralScore (q i) o)^8))/b.P^8 := by
            gcongr; exact h'.trans h
        _ = _ := by ring
    refine (expectation_mono _ fun o _ => hpt o).trans ?_
    rw [expectation_add,expectation_const_mul,expectation_const_mul]
    have m := m₈
    simp only [even 8 (by decide)] at m
    have n := hcen 8 (by decide) le_rfl
    have hSP8 : S^8 ≤ b.P^8 := pow_le_pow_left₀ hS₀.le hSP 8
    calc _ ≤ 2^7/b.P^8*(C₈*S^8)+2^7/b.P^8*(F*S^8) := by gcongr
      _ = 2^7*(C₈+F)*(S^8/b.P^8) := by ring
      _ ≤ G*1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hSP8) (by positivity)
      _ = _ := mul_one _
  have p4 : b.P^(-4:ℝ) = 1/b.P^4 := by
    rw [Real.rpow_neg hP.le,one_div]; norm_cast
  have hlarge : expectation (univ : Finset (ChainOrders b)) (fun o =>
      if 2*δ < |e o| then (e o)^4 else 0) ≤ b.P^(-4:ℝ) := by
    have h := expectation_cs univ (fun o => (e o)^4) bad
    have e₁ : (fun o : ChainOrders b => ((e o)^4)^2) = fun o => (e o)^8 := by funext o; ring
    have e₂ : (fun o : ChainOrders b => (bad o)^2) = bad := by
      funext o; simp only [bad]; split_ifs <;> norm_num
    have e₃ : (fun o : ChainOrders b => (e o)^4*bad o) = fun o => if 2*δ < |e o| then (e o)^4 else 0 := by
      funext o; simp only [bad]; split_ifs <;> simp
    rw [e₁,e₂,e₃] at h
    have hb₀ : 0 ≤ expectation univ bad := by
      refine div_nonneg (sum_nonneg fun o _ => ?_) (Nat.cast_nonneg _)
      simp only [bad]; split_ifs <;> norm_num
    have hb₁ : expectation univ bad ≤ 1/b.P^9 := by rwa [le_div_iff₀ (by positivity)]
    rw [p4]
    refine abs_le_of_sq_le_sq' (h.trans ?_) (by positivity) |>.2
    calc _ ≤ b.P*(1/b.P^9) := mul_le_mul (e8.trans hG) hb₁ hb₀ hP.le
      _ = _ := by field_simp
  have p25 : b.P^(-4:ℝ) ≤ 1/2*b.P^(-(2/5):ℝ) := by
    have h₁ : b.P^(-4:ℝ) = b.P^(-(18/5):ℝ)*b.P^(-(2/5):ℝ) := by
      rw [← Real.rpow_add hP]; norm_num
    have h₂ : b.P^(-(18/5):ℝ) ≤ b.P^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h₃ : b.P^(-1:ℝ) ≤ 1/2 := by
      rw [Real.rpow_neg_one,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hP₂
    rw [h₁]
    exact mul_le_mul_of_nonneg_right (h₂.trans h₃) (by positivity)
  have hsum : ∀ C', C' ≤ C₂ ∨ C' ≤ C₄ ∨ C' ≤ C₆ ∨ C' ≤ F ∨ C' ≤ H → C' ≤ 1+H+C₂+C₄+C₆+F+2^7*(C₈+F) := by
    have := mul_pos (by norm_num : (0:ℝ) < 2^7) (add_pos h₈ hF)
    intro C' h; rcases h with h|h|h|h|h <;> linarith
  refine ⟨?_,hb,?_,e8.trans (by linarith),central_mean hr.hm hFr.2.2.2.1 hFr.2.2.2.2.1 hr.score,hlarge,?_,?_⟩
  · have he : (fun o : ChainOrders b => (e o)^2*lineWeight b.cStar 6 (centralScore (q i) o/b.P)) =
        fun o => (e o)^2*centralWeight b (q i) 6 o := by
      funext o; rw [centralWeight_eq]; unfold lineWeight; congr 3; ring
    change b.P*expectation univ (fun o => (e o)^2*lineWeight b.cStar 6 (centralScore (q i) o/b.P)) ≤ _
    rw [he]
    exact hw.trans (mul_le_mul_of_nonneg_right (hsum H (by simp)) (by linarith))
  · have hpt (o : ChainOrders b) : (e o)^4 ≤ 1/2*(e o)^2+(if 2*δ < |e o| then (e o)^4 else 0) := by
      split_ifs with h
      · nlinarith [sq_nonneg (e o)]
      · have h₁ : (e o)^2 ≤ (2*δ)^2 := sq_le_sq' (by linarith [neg_abs_le (e o)]) ((le_abs_self _).trans (not_lt.mp h))
        have h₂ : (2*δ)^2 ≤ 1/2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right (h₁.trans h₂) (sq_nonneg (e o))]
    refine (expectation_mono _ fun o _ => hpt o).trans ?_
    rw [expectation_add,expectation_const_mul]
    change expectation univ (fun o => (e o)^2) ≤ _ at hb
    linarith
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · simp only [even 2 (by decide)] at m₂
      exact m₂.trans (mul_le_mul_of_nonneg_right (hsum C₂ (by simp)) (by positivity))
    · simp only [even 4 (by decide)] at m₄
      exact m₄.trans (mul_le_mul_of_nonneg_right (hsum C₄ (by simp)) (by positivity))
    · simp only [even 6 (by decide)] at m₆
      exact m₆.trans (mul_le_mul_of_nonneg_right (hsum C₆ (by simp)) (by positivity))
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    have h : Even k ∧ k ≤ 8 := by rcases hk with rfl|rfl|rfl <;> decide
    exact (hcen k h.1 h.2).trans (mul_le_mul_of_nonneg_right (hsum F (by simp)) (by positivity))

end WindowMean
