module

public import Joined.WindowHomogeneous.NodeError
public import Joined.WindowHomogeneous.NodeTail

@[expose] public section

/-! The error integral of 18.7 along a sequence: at most `Cξ²` at every merge above the first
groups with at least `A₀(ε)` rows, uniformly in the merge. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Filter
open scoped BigOperators Topology
namespace WindowHomogeneous
noncomputable section

theorem hom_dim {s : HomogeneousSequence} {i : ℕ} (hs : Good s i) :
    1 ≤ 2*((s.d i:ℝ)*(s.tau i)^2) := by
  have hN₀ : (2:ℝ) ≤ s.N i := by
    have h₁ := hs.two_le
    have h₂ := hs.d_pos
    exact_mod_cast (h₁.trans (Nat.le_mul_of_pos_right _ h₂) : 2 ≤ s.r i*s.d i)
  have hnorm := square_sum hs
  have h₁ : ∑ x, (s.coeff i x)^2 ≤ s.N i*(s.tau i)^2 := by
    calc
      _ ≤ ∑ _x : Fin (s.N i), (s.tau i)^2 := Finset.sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coeff_le x) 2
      _ = _ := by simp
  have hd : (0:ℝ) < s.d i := by exact_mod_cast hs.d_pos
  have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
  nlinarith

/-- The window at index `i`. -/
theorem eventually_scale {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {R C : ℝ}
    (hR : 1 ≤ R) : ∀ᶠ i in atTop, Good s i ∧ 12 ≤ s.N i ∧ 200 ≤ s.d i ∧ 0 < s.tau i ∧
      s.tau i ≤ Real.exp (-1) ∧ s.xi i ≤ 1 ∧ 1 ≤ winR R (s.tau i) ∧ C ≤ winR R (s.tau i) ∧
      (winR R (s.tau i))^2 ≤ s.d i ∧
      ScoreWin (s.N i) (s.d i) (s.coeff i) (s.tau i) (winR R (s.tau i)) := by
  have hτ : ∀ᶠ i in atTop, 0 < s.tau i := by
    filter_upwards [eventually_good hs] with i hi using tau_pos hi
  have ht : Tendsto s.tau atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.2.2.2.1,hτ⟩
  have hH : Tendsto (fun τ : ℝ => winR R τ) (𝓝[>] 0) atTop := by
    have h₁ : Tendsto (fun τ : ℝ => Real.log (1/τ)) (𝓝[>] 0) atTop := by
      simp only [one_div]
      exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_sqrt_atTop.comp h₁).const_mul_atTop (by linarith : 0 < R)
  filter_upwards [eventually_good hs,eventually_card hs 12,hs.2.1.eventually_ge_atTop 200,hτ,
    hs.2.2.2.1.eventually_le_const (Real.exp_pos (-1)),
    (xi_tendsto hs).eventually_le_const one_pos,(hH.comp ht).eventually_ge_atTop (max 1 C),
    ht.eventually (small_window (R := R) (γ := 1/1875) (by linarith) (by norm_num))]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have h₇' : max 1 C ≤ winR R (s.tau i) := h₇
  have hH₁ : 1 ≤ winR R (s.tau i) := (le_max_left _ _).trans h₇'
  obtain ⟨k₁,k₂⟩ := h₈
  change winR R (s.tau i)*s.tau i ≤ _ at k₁
  change 32*(winR R (s.tau i))^2*(s.tau i)^2 ≤ _ at k₂
  have k₃ := hom_dim h₁
  have hτ₂ : 0 < (s.tau i)^2 := by positivity
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,hH₁,(le_max_right _ _).trans h₇',?_,?_⟩
  · have : (winR R (s.tau i))^2*(s.tau i)^2 ≤ s.d i*(s.tau i)^2 := by linarith
    exact le_of_mul_le_mul_right this hτ₂
  · exact ⟨by omega,h₁.d_pos,abs_coeff_le,square_sum h₁,
      h₅.trans (Real.exp_le_one_iff.mpr (by norm_num)),by linarith,by linarith⟩

/-- **The error of 18.7** at a merge above the first groups. -/
theorem node_error {ε : ℝ} (hε : 0 < ε) : ∃ A₀ C₁ : ℝ, 41472 ≤ A₀ ∧ 9 ≤ C₁ ∧
    ∀ {C₀ R : ℝ}, C₁ ≤ C₀ → 1 ≤ R → ∀ {s : HomogeneousSequence}, s.Valid ε →
    ∀ᶠ i in atTop, ∀ (h : ℝ) (q a b : ℕ), 0 ≤ h → h ≤ 3 → 8 ≤ ε*q → 8 ≤ q → q ≤ a+b →
      A₀ ≤ (a+b:ℕ) → Geo (s.N i) (s.d i) a b → ∀ P₁ P₂ : Row (s.N i) → Prop,
      ∀ (c₁ : Child (s.N i) (s.d i) (s.coeff i) P₁ (winR R (s.tau i)) a)
        (c₂ : Child (s.N i) (s.d i) (s.coeff i) P₂ (winR R (s.tau i)) b),
      c₁.bottom → c₂.bottom →
      (∀ t ∈ Set.Icc (-((a+b:ℕ)*winR R (s.tau i))) ((a+b:ℕ)*winR R (s.tau i)),
        0 ≤ nodeErr c₁ c₂ (badPool s i C₀ ε q (a+b)) t) ∧
      (∫ t in -((a+b:ℕ)*winR R (s.tau i))..((a+b:ℕ)*winR R (s.tau i)),
        (1+|t|)^h*nodeErr c₁ c₂ (badPool s i C₀ ε q (a+b)) t) ≤
          (4+192*(24*13824^4))*(s.xi i)^2 := by
  obtain ⟨c,C₁,hc,hC₁,hmain⟩ := high_score_loss.{0,0} hε (show (0:ℝ) < 1/40 by norm_num)
  refine ⟨max 41472 (2/c),max 9 C₁,le_max_left _ _,le_max_left _ _,?_⟩
  intro C₀ R hC hR s hs
  filter_upwards [hmain (R := R) 3 ((le_max_right _ _).trans hC) (by linarith) hs,
    eventually_scale (C := 1) hs hR] with i h₁ h₂
  obtain ⟨hg,hN,hd,hτ,hτ₁,hξ₁,hH₁,-,hHd,hw⟩ := h₂
  set H := winR R (s.tau i) with hH
  intro h q a b hh₀ hh hq hq₁ hqm hA g P₁ P₂ c₁ c₂ b₁ b₂
  have hm₁ : (41472:ℝ) ≤ (a+b:ℕ) := (le_max_left _ _).trans hA
  have hm₂ : 2/c ≤ (a+b:ℕ) := (le_max_right _ _).trans hA
  have hm₀ : 0 < a+b := by have := g.a_pos; omega
  have hx : 0 ≤ ((a+b:ℕ):ℝ)*H := by positivity
  have hξ : 0 < s.xi i := hτ.trans_le tau_le_xi
  obtain ⟨e₀,e₁⟩ := end_err_bounds c₁ c₂ g (by linarith) hHd b₁ b₂
  have hpos (t) (ht : t ∈ Set.Icc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
      0 ≤ poolProb (s.d i) (a+b) (s.coeff i) t (badPool s i C₀ ε q (a+b)) :=
    poolProb_nonneg hw hm₀ (abs_le.mpr ht) _
  have hf (t) : nodeErr c₁ c₂ (badPool s i C₀ ε q (a+b)) t =
      poolProb (s.d i) (a+b) (s.coeff i) t (badPool s i C₀ ε q (a+b))+endErr₂ c₁ c₂ := rfl
  refine ⟨fun t ht => by rw [hf]; exact add_nonneg (hpos t ht) e₀,?_⟩
  have hsz : 5*(a+b) ≤ 3*s.r i := by
    have := g.size
    have hd₀ := hg.d_pos
    have e : 3*s.N i = (3*s.r i)*s.d i := by simp only [HomogeneousSequence.N]; ring
    rw [e,← mul_assoc] at this
    exact Nat.le_of_mul_le_mul_right this hd₀
  have hnode : Node (s.N i) (s.d i) (a+b) (pairsOf (s.d i) (a+b)) (InRest (s.d i) (a+b))
      (OutRest (s.N i) (s.d i) (a+b)) (1/40) := by
    have p := pairsOf_mul (s.d i) (a+b)
    have p₁ := g.size
    refine ⟨⟨Fintype.equivOfCardEq ?_⟩,?_,?_⟩
    · simp only [Fintype.card_sum,Fintype.card_fin]; omega
    · rw [Fintype.card_fin]; omega
    · change ⌊nodeRate (s.d i) (a+b)+nodeRate (s.d i) (a+b)⌋₊ ≤ _
      rw [nodeRate_floor]; omega
  have hloss := h₁ q (a+b) (1/40) hq hq₁ hqm hsz le_rfl (by norm_num) hnode
  have hc₁ : Continuous fun t : ℝ => (1+|t|)^h :=
    (continuous_const.add continuous_abs).rpow_const fun t => Or.inr hh₀
  have hcp := poolProb_continuous (s.d i) (a+b) (s.coeff i) (badPool s i C₀ ε q (a+b))
  simp only [hf,mul_add]
  have hi₁ : IntervalIntegrable (fun t : ℝ => (1+|t|)^h*poolProb (s.d i) (a+b) (s.coeff i) t
      (badPool s i C₀ ε q (a+b))) volume (-((a+b:ℕ)*H)) ((a+b:ℕ)*H) :=
    (hc₁.mul hcp).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t : ℝ => (1+|t|)^h*endErr₂ c₁ c₂) volume
      (-((a+b:ℕ)*H)) ((a+b:ℕ)*H) := (hc₁.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi₁ hi₂]
  have k₁ : (∫ t in -((a+b:ℕ)*H)..((a+b:ℕ)*H), (1+|t|)^h*
      poolProb (s.d i) (a+b) (s.coeff i) t (badPool s i C₀ ε q (a+b))) ≤ 4*(s.xi i)^2 := by
    calc
      _ ≤ ∫ t in -((a+b:ℕ)*H)..((a+b:ℕ)*H), 4*((1+|t|^3)*
          poolProb (s.d i) (a+b) (s.coeff i) t (badPool s i C₀ ε q (a+b))) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hc₁.mul hcp).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
          fun t ht => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (weight_le hh (abs_nonneg t)) (hpos t ht)
      _ = 4*∫ t in -((a+b:ℕ)*H)..((a+b:ℕ)*H), (1+|t|^3)*
          poolProb (s.d i) (a+b) (s.coeff i) t (badPool s i C₀ ε q (a+b)) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ 4*(s.xi i)^2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc]
        refine LE.le.trans hloss ?_
        calc
          (s.xi i)^(c*(a+b:ℕ)) ≤ (s.xi i)^(2:ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hξ hξ₁ (by
              rw [div_le_iff₀ hc] at hm₂; linarith)
          _ = _ := by exact_mod_cast Real.rpow_natCast (s.xi i) 2
  have k₂ := const_cost hh₀ hh hR hH hH₁ hm₁ hτ hτ₁ e₁ e₀
  have k₃ : (s.tau i)^3 ≤ (s.xi i)^2 := by
    calc
      (s.tau i)^3 = (s.tau i)^2*s.tau i := by ring
      _ ≤ (s.xi i)^2*1 := by
        have := tau_le_xi (s := s) (i := i)
        gcongr; linarith
      _ = _ := mul_one _
  linarith

end
end WindowHomogeneous
