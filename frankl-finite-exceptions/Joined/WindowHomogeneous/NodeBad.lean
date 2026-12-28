module

public import Joined.WindowHomogeneous.NodeCert

@[expose] public section

/-! The probability of the bad event of each merge: its weighted integral over the clip, and its
value at half the bottom. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

variable {s : HomogeneousSequence} {ε R δ C₀ : ℝ} {B q n : ℕ}

/-- The size of the loss at a node: only the first groups count. -/
def lossOf (ε δ C₀ : ℝ) (q n : ℕ) : ℝ := if n = q ∨ n = q+1 then firstLoss ε δ C₀ 3 q else 0

/-- `∫(1+|z|³)P_z(Bad)` over the clip. -/
def badLoss (s : HomogeneousSequence) (R δ C₀ ε : ℝ) (q n i : ℕ) : ℝ :=
  ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i),
    (1+|z|^3)*poolProb (s.d i) n (s.coeff i) z (nodeBad s δ C₀ ε q i n)

theorem Tame.size (t : Tame s R B) (hB : n ≤ B) (i : ℕ) : 5*(n*s.d i) ≤ 3*s.N i := by
  have h₁ := t.rows i
  calc 5*(n*s.d i) = 5*n*s.d i := by ring
    _ ≤ 3*s.r i*s.d i := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by simp only [HomogeneousSequence.N]; ring

theorem rep_node {N d n : ℕ} (h : 5*(n*d) ≤ 3*N) :
    Node N d n (pairsOf d n) (InRest d n) (OutRest N d n) (1/40) := by
  obtain ⟨h₁,h₂,h₃⟩ := std_node h
  exact ⟨h₁,h₂,h₃⟩

/-- **The loss at a merge**: `(firstLoss+o(1))ξ` at the first groups, `o(ξ)` elsewhere. -/
theorem bad_loss (hε : 0 < ε) : ∃ C₁ Q : ℝ, 9 ≤ C₁ ∧ 8 ≤ Q ∧ ∀ {C₀ R δ : ℝ} {B q : ℕ},
    C₁ ≤ C₀ → 0 ≤ R → 0 < δ → δ ≤ 1 → Q ≤ q → 8 ≤ ε*q →
    ∀ {s : HomogeneousSequence}, s.Valid ε → Tame s R B → ∀ n, 0 < n → n ≤ B →
    ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, badLoss s R δ C₀ ε q n i ≤ (lossOf ε δ C₀ q n+κ)*s.xi i := by
  obtain ⟨c,C₁,hc,hC₁,hmain⟩ := high_score_loss.{0,0} hε (show (0:ℝ) < 1/40 by norm_num)
  refine ⟨max 9 C₁,max 8 (2/c),le_max_left _ _,le_max_left _ _,?_⟩
  intro C₀ R δ B q hC hR hδ hδ₁ hq hεq s hs t n hn hnB κ hκ
  have hq₈ : 8 ≤ q := by exact_mod_cast (le_max_left _ _).trans hq
  have hC₉ : 9 ≤ C₀ := (le_max_left _ _).trans hC
  rcases lt_or_ge n q with h₁ | h₁
  · filter_upwards [eventually_good hs] with i hi
    have e : badLoss s R δ C₀ ε q n i = 0 := by
      unfold badLoss
      rw [nodeBad_low h₁]
      simp [poolProb,tiltedPoolExpect,poolExpect]
    have hl : lossOf ε δ C₀ q n = 0 := by unfold lossOf; rw [if_neg (by omega)]
    rw [e,hl,zero_add]
    exact (mul_pos hκ (xi_pos hi)).le
  have conv (i : ℕ) (E : Row (s.N i) → Prop) (S : ℝ) (hS : S = (n:ℝ)*clip s R i) :
      nodeLoss (pairsOf (s.d i) n) (InRest (s.d i) n) (OutRest (s.N i) (s.d i) n) (s.coeff i)
        (1/40*n*s.d i) (s.d i) S 3 E = ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i),
          (1+|z|^3)*poolProb (s.d i) n (s.coeff i) z E := by
    have h₀ : 0 ≤ (n:ℝ)*clip s R i := mul_nonneg (Nat.cast_nonneg _) (by linarith [t.four i])
    rw [intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc,hS]
    rfl
  by_cases h₂ : n ≤ q+1
  · have hnq : n = q ∨ n = q+1 := by omega
    have hl : lossOf ε δ C₀ q n = firstLoss ε δ C₀ 3 q := if_pos hnq
    filter_upwards [first_group_loss.{0,0} (C₀ := C₀) (R := n*R) (γ := 1/40) 3 hδ hδ₁
      (by linarith) (by positivity) (by norm_num) (by norm_num) (by omega) (by linarith) hnq hs hκ]
      with i hi
    have h := hi (rep_node (t.size hnB i))
    rw [conv i _ _ (by unfold clip winR; ring)] at h
    unfold badLoss
    rw [nodeBad_first h₁ h₂,hl]
    exact h
  · rw [not_le] at h₂
    have hl : lossOf ε δ C₀ q n = 0 := if_neg (by omega)
    have hξ₀ := xi_tendsto hs
    filter_upwards [hmain (C₀ := C₀) (R := R) 3 ((le_max_right _ _).trans hC) hR hs,
      eventually_good hs,hξ₀.eventually (ge_mem_nhds (lt_min hκ zero_lt_one))] with i hi hg hx
    have hξ := xi_pos hg
    have h := hi q n (1/40) hεq hq₈ h₁ (by have := t.rows i; omega) le_rfl (by norm_num)
      (rep_node (t.size hnB i))
    rw [conv i _ _ (by unfold clip winR; ring)] at h
    unfold badLoss
    rw [nodeBad_above h₂,hl,zero_add]
    refine LE.le.trans h ?_
    have hcn : 2 ≤ c*n := by
      have h₃ : 2/c ≤ q := (le_max_right _ _).trans hq
      rw [div_le_iff₀ hc] at h₃
      have : (q:ℝ) ≤ n := by exact_mod_cast h₁
      nlinarith
    calc (s.xi i)^(c*n) ≤ (s.xi i)^(2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hξ (hx.trans (min_le_right _ _)) hcn
      _ = s.xi i*s.xi i := by rw [Real.rpow_two]; ring
      _ ≤ κ*s.xi i := mul_le_mul_of_nonneg_right (hx.trans (min_le_left _ _)) hξ.le

/-- The bad event at half the bottom has probability `O(τ⁴)`. -/
theorem bad_bottom (hs : s.Valid ε) (hR : 96 ≤ R) (t : Tame s R B) (hn : 0 < n) (hnB : n ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, poolProb (s.d i) n (s.coeff i) (-(n*clip s R i)/2)
      (nodeBad s δ C₀ ε q i n) ≤ C*(s.tau i)^4 := by
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [(clip_ok hs hR).exp,(clip_top hs (by linarith : 0 < R)).eventually_ge_atTop
    (4*C₀)] with i hi hC
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₄ := t.four i
  set H := clip s R i with hH
  have hx : 0 < (n:ℝ)*H := by nlinarith
  have hz : |-((n:ℝ)*H)/2| ≤ n*H := abs_le.mpr ⟨by linarith,by linarith⟩
  refine (poolProb_mono (t.win i) hn hz fun S hS => ?_).trans
    ((score_tail (t.win i) (t.good i).scores.2.1 (t.many i) hn (t.size hnB i) (t.deep i) hz
      (y := (n:ℝ)*H/4) (by positivity) (by nlinarith)).trans ?_)
  · have h₁ : ∑ j ∈ S, s.coeff i j ≤ C₀*n := nodeBad_score hS
    have h₂ : 4*C₀*n ≤ H*n := mul_le_mul_of_nonneg_right hC (by linarith)
    refine le_trans ?_ (neg_le_abs _)
    linarith
  · refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) hi) (by norm_num)
    have e : -((n:ℝ)*H/4)^2/(144*n) = -(n*(H^2/2304)) := by field_simp; ring
    rw [e]
    have : 0 ≤ H^2/2304 := by positivity
    nlinarith

/-- The two consequences of a bound for the loss. -/
theorem bad_consequences (hs : s.Valid ε) (t : Tame s R B) (hn : 0 < n) {K : ℝ}
    (h : ∀ᶠ i in atTop, badLoss s R δ C₀ ε q n i ≤ K*s.xi i) :
    (∀ p : ℝ, 2 ≤ p → p ≤ 3 → Tendsto (fun i => ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i),
      (1+|z|^p)*poolProb (s.d i) n (s.coeff i) z (nodeBad s δ C₀ ε q i n)) atTop (𝓝 0)) ∧
    ∀ i, ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i),
      poolProb (s.d i) n (s.coeff i) z (nodeBad s δ C₀ ε q i n) ≤ badLoss s R δ C₀ ε q n i := by
  have hx (i) : 0 ≤ (n:ℝ)*clip s R i := mul_nonneg (Nat.cast_nonneg _) (by linarith [t.four i])
  have hpos (i) (z) (hz : z ∈ Icc (-((n:ℝ)*clip s R i)) ((n:ℝ)*clip s R i)) :
      0 ≤ poolProb (s.d i) n (s.coeff i) z (nodeBad s δ C₀ ε q i n) :=
    poolProb_nonneg (t.win i) hn (abs_le.mpr hz) _
  have hc (i) := poolProb_continuous (s.d i) n (s.coeff i) (nodeBad s δ C₀ ε q i n)
  constructor
  · intro p hp hp'
    have hpc : Continuous fun z : ℝ => 1+|z|^p :=
      continuous_const.add (continuous_abs.rpow_const fun z => Or.inr (by linarith))
    refine squeeze_zero' (g := fun i => 2*(K*s.xi i)) (Eventually.of_forall fun i =>
      intervalIntegral.integral_nonneg (by linarith [hx i]) fun z hz =>
        mul_nonneg (by positivity) (hpos i z hz)) ?_ ?_
    · filter_upwards [h] with i hi
      calc _ ≤ ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i), 2*((1+|z|^3)*
            poolProb (s.d i) n (s.coeff i) z (nodeBad s δ C₀ ε q i n)) := by
            refine intervalIntegral.integral_mono_on (by linarith [hx i])
              ((hpc.mul (hc i)).intervalIntegrable _ _)
              (Continuous.intervalIntegrable (by have := hc i; fun_prop) _ _) fun z hz => ?_
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (hpos i z hz)
            have ha := abs_nonneg z
            rcases le_total |z| 1 with h₁ | h₁
            · have := Real.rpow_le_one ha h₁ (by linarith : 0 ≤ p)
              have : 0 ≤ |z|^3 := by positivity
              linarith
            · have h₂ := Real.rpow_le_rpow_of_exponent_le h₁ hp'
              rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h₂
              have : 0 ≤ |z|^3 := by positivity
              linarith
        _ = 2*badLoss s R δ C₀ ε q n i := intervalIntegral.integral_const_mul _ _
        _ ≤ _ := by linarith
    · have := ((xi_tendsto hs).const_mul K).const_mul 2
      simpa using this
  · intro i
    refine intervalIntegral.integral_mono_on (by linarith [hx i])
      ((hc i).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by have := hc i; fun_prop) _ _) fun z hz => ?_
    have := hpos i z hz
    have h₁ : 0 ≤ |z|^3 := by positivity
    nlinarith

end
end WindowHomogeneous
