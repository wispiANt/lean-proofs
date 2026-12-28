module

public import Joined.WindowHomogeneous.RowSum
public import Joined.WindowHomogeneous.TreeState

@[expose] public section

/-! A state of the induction as a child for the tree above, where the constants of 15.3 are used. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

/-- Moments of a bounded variable increase with the order. -/
theorem moment_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) {K : ℝ} (hK : ∀ᵐ x ∂μ, |Y x| ≤ K) {h p : ℝ} (hh : 0 < h)
    (hhp : h ≤ p) : (∫ x, |Y x|^h ∂μ)^(2/h) ≤ (∫ x, |Y x|^p ∂μ)^(2/p) := by
  have hp : 0 < p := hh.trans_le hhp
  have hi {r : ℝ} (hr : 0 < r) : Integrable (fun x => |Y x|^r) μ := by
    refine Integrable.of_bound (C := K^r)
      ((Real.continuous_rpow_const hr.le).measurable.comp
        (continuous_abs.measurable.comp hY)).aestronglyMeasurable ?_
    filter_upwards [hK] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hx hr.le
  have hr : 1 ≤ p/h := (one_le_div hh).mpr hhp
  have e (x : ℝ) (hx : 0 ≤ x) : (x^h)^(p/h) = x^p := by
    rw [← Real.rpow_mul hx]; congr 1; field_simp
  have hJ := (convexOn_rpow hr).map_integral_le (μ := μ) (f := fun x => |Y x|^h)
    (Real.continuous_rpow_const (by positivity)).continuousOn isClosed_Ici
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) (hi hh)
    (by refine (hi hp).congr (ae_of_all _ fun x => ?_); exact (e _ (abs_nonneg _)).symm)
  have h₀ : 0 ≤ ∫ x, |Y x|^h ∂μ := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have h₁ : (∫ x, |Y x|^h ∂μ)^(p/h) ≤ ∫ x, |Y x|^p ∂μ := by
    refine hJ.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
    exact e _ (abs_nonneg _)
  calc (∫ x, |Y x|^h ∂μ)^(2/h) = ((∫ x, |Y x|^h ∂μ)^(p/h))^(2/p) := by
        rw [← Real.rpow_mul h₀]; congr 1; field_simp
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg h₀ _) h₁ (by positivity)

variable {s : HomogeneousSequence} {ε R η δ C₀ : ℝ} {B q n : ℕ}

/-- **A state is a child for the tree above.** -/
theorem state_child (T : Tree s ε R η δ C₀ B q) (hn : q ≤ n) (hnB : n ≤ B) {W : ℕ → ℝ}
    {c : Coins s η δ C₀ ε q n} (S : State s ε R η δ C₀ q n W c) :
    ∀ᶠ i in atTop, ∃ U, TreeChild s i C₀ ε R (33/16) q n U
      ((c i).mean (s.d i) n (n*clip s R i)) ∧ U ≤ treeConst*n := by
  have hq := T.q_large
  have hn₀ : 0 < n := by omega
  have t := T.tame
  filter_upwards [S.real (by omega),(clip_top T.valid (by linarith [T.R_large] :
    0 < R)).eventually_ge_atTop (4*C₀+1)] with i hi hH
  obtain ⟨hl,ch,h₁,h₂,h₃,h₄⟩ := hi
  have hC := T.C_large
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn₀
  have hx : 0 < (n:ℝ)*clip s R i := by have := t.four i; nlinarith
  have hsz := t.size hnB i
  have hz : |-((n:ℝ)*clip s R i)/2| ≤ n*clip s R i := abs_le.mpr ⟨by linarith,by linarith⟩
  have hcert : cert s η δ C₀ ε q i n = groupTest s i C₀ ε q n := cert_high hn
  -- the test fails at half the bottom only when the score is below `C₀n`
  have hbot : 1-(c i).pass (s.d i) n (-(n*clip s R i)/2) ≤
      4*Real.exp (-(n*(clip s R i)^2/2304)) := by
    have k (a) : 1-poolProb (s.d i) n (s.coeff i) (-(n*clip s R i)/2) ((c i).F a) ≤
        4*Real.exp (-(n*(clip s R i)^2/2304)) := by
      have k₁ := poolProb_compl (t.win i) hn₀ hsz hz ((c i).F a)
      have k₂ := poolProb_mono (t.win i) hn₀ hz (E := fun U => ¬(c i).F a U)
        (F := fun U => (n:ℝ)*clip s R i/4 ≤ |(∑ j ∈ U, s.coeff i j)+-(n*clip s R i)/2|)
        fun U hU => by
          have k₃ : ∑ j ∈ U, s.coeff i j < C₀*n := by
            by_contra! k₄
            refine hU (hl a U ?_ (by nlinarith))
            rw [hcert]
            have k₅ : C₀*n ≤ score (s.coeff i) U := k₄
            exact ⟨by nlinarith,Or.inl k₅⟩
          refine le_trans ?_ (neg_le_abs _)
          nlinarith
      have k₃ := score_tail (t.win i) (t.good i).scores.2.1 (t.many i) hn₀ hsz (t.deep i) hz
        (y := (n:ℝ)*clip s R i/4) (by positivity) (by nlinarith)
      have e : -((n:ℝ)*clip s R i/4)^2/(144*n) = -(n*(clip s R i)^2/2304) := by field_simp; ring
      rw [e] at k₃
      linarith
    unfold CoinTest.pass
    have e₁ : (1:ℝ) = ∑ a, (c i).α a*1 := by simp only [mul_one]; exact (c i).sum.symm
    have e₂ : 4*Real.exp (-(n*(clip s R i)^2/2304)) =
        ∑ a, (c i).α a*(4*Real.exp (-(n*(clip s R i)^2/2304))) := by
      rw [← Finset.sum_mul,(c i).sum,one_mul]
    rw [e₂]
    nth_rewrite 1 [e₁]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (k a) ((c i).nonneg a)
  have hsp : spread ch.μ ch.X (33/16) ≤ treeConst*n := by
    refine le_trans ?_ h₄
    unfold spread
    have hm := expo_bounds hn₀
    have := moment_mono ch.μ (Y := fun x => ch.X x-∫ y, ch.X y ∂ch.μ)
      (ch.meas.sub measurable_const) (K := n*clip s R i+|∫ y, ch.X y ∂ch.μ|)
      (h := 33/16) (p := expo n) (by
        filter_upwards [ch.mem] with x hx
        have e₂ := neg_abs_le (∫ y, ch.X y ∂ch.μ)
        have e₃ := le_abs_self (∫ y, ch.X y ∂ch.μ)
        have e₅ : ch.X x ≤ n*clip s R i := hx.2.trans_eq h₁
        exact abs_le.mpr ⟨by linarith [hx.1],by linarith⟩) (by norm_num) hm.1.le
    linarith
  have hch : ∀ P : Finset (Fin (s.N i)) → Prop, P = cert s η δ C₀ ε q i n →
      ∃ ch' : Child (s.N i) (s.d i) (s.coeff i) P (clip s R i) n, ch'.hi = ch.hi ∧
        (∀ z, ch'.pass z = ch.pass z) ∧ spread ch'.μ ch'.X (33/16) = spread ch.μ ch.X (33/16) ∧
        ∫ x, ch'.X x ∂ch'.μ = ∫ x, ch.X x ∂ch.μ := by
    rintro P rfl; exact ⟨ch,rfl,fun _ => rfl,rfl,rfl⟩
  obtain ⟨ch',k₁,k₂,k₃,k₄⟩ := hch _ hcert.symm
  refine ⟨treeConst*n,⟨ch',⟨?_,?_⟩,fun z hz => ?_,k₃.trans_le hsp,k₄.trans h₃⟩,le_rfl⟩
  · rw [k₁,h₁]; change -(n*clip s R i)/2 ≤ n*clip s R i; linarith
  · exact (le_of_eq (by have := (k₂ (-(n*clip s R i)/2)).trans (h₂ _); exact congrArg (1-·) this)).trans hbot
  · refine ((k₂ z).trans (h₂ z)).trans_le ?_
    rw [← hcert]
    exact (c i).pass_le_cert (t.win i) hn₀ hz

end
end WindowHomogeneous
