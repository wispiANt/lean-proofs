module

public import Joined.WindowHomogeneous.FixedMerge
public import Joined.WindowHomogeneous.TieTest

@[expose] public section

/-! The probability that a test of constant size fails at `-nH/2`. It is `O(τ⁴)`, and this passes
from the children to the parent, since `-(a+b)H/2 = -aH/2-bH/2`: if both children pass on the two
disjoint pools, so does the parent on their union, except on the bad event. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The test fails at `-nH/2` with probability `O(τ⁴)`. -/
def FailSmall {N : ℕ → ℕ} (d : ℕ → ℕ) {v : ∀ k, Fin (N k) → ℝ} (τ H : ℕ → ℝ) (n : ℕ)
    {P : ∀ k, Finset (Fin (N k)) → Prop} (c : ∀ k, CoinTest (N k) (v k) (P k)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, 1-(c k).pass (d k) n (-(n*H k)/2) ≤ C*(τ k)^4

variable {N d a b n : ℕ} {v : Fin N → ℝ} {τ H z : ℝ} {P₁ P₂ P Bad : Finset (Fin N) → Prop}

/-- 12.3 for the pool of `n` rows. -/
theorem score_tail (w : ScoreWin N d v τ H) (hv : Window.Centered v) (hN : 12 ≤ N) (hn : 0 < n)
    (hsz : 5*(n*d) ≤ 3*N) (hdeep : 640*H^2 ≤ d) (hz : |z| ≤ n*H) {y : ℝ} (hy : 0 ≤ y)
    (hy₁ : y ≤ 4*n*H) :
    poolProb d n v z (fun S => y ≤ |(∑ i ∈ S, v i)+z|) ≤ 4*Real.exp (-y^2/(144*n)) := by
  haveI := pool_order hsz
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hd : (0:ℝ) < d := by exact_mod_cast w.d_pos
  have p := std_node hsz
  have hH := w.H_nonneg
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (w.bound ⟨0,by omega⟩)
  have hf : ⌊nodeRate d n+nodeRate d n⌋₊ ≤ pairsOf d n := p.cap
  have hm := pairsOf_mul d n
  have hs := w.small
  have h := tilted_linear_score_tail_scaled (K := pairsOf d n) (I := InRest d n)
    (O := OutRest N d n) hN v n d τ z (nodeRate d n) H (1/40) y hn₀ hd hτ hH (by norm_num) rfl
    (by exact_mod_cast p.size) w.bound hv w.norm hf (by rw [nodeRate_floor]; omega)
    (by nlinarith [mul_nonneg hn₀.le hH]) hy hy₁ (by linarith) (by linarith) (by linarith)
  unfold poolProb
  convert h

/-- The probability that the pool at `-nH/2` has score at most `1`. -/
theorem low_score (w : ScoreWin N d v τ H) (hv : Window.Centered v) (hN : 12 ≤ N) (hn : 0 < n)
    (hsz : 5*(n*d) ≤ 3*N) (hdeep : 640*H^2 ≤ d) (hH : 4 ≤ H) :
    poolProb d n v (-(n*H)/2) (fun S => ∑ i ∈ S, v i ≤ 1) ≤ 4*Real.exp (-(H^2/2304)) := by
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnH : (4:ℝ) ≤ n*H := by nlinarith
  have hz : |-(n*H)/2| ≤ n*H := abs_le.mpr ⟨by linarith,by linarith⟩
  refine (poolProb_mono w hn hz (F := fun S => n*H/4 ≤ |(∑ i ∈ S, v i)+-(n*H)/2|)
    fun S hS => ?_).trans ((score_tail w hv hN hn hsz hdeep hz (by linarith)
      (by linarith)).trans ?_)
  · rw [abs_of_nonpos (by linarith)]; linarith
  · have : -(n*H/4)^2/(144*n) = -(n*(H^2/2304)) := by
      have : (n:ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [this]
    have h₂ : H^2/2304 ≤ n*(H^2/2304) := le_mul_of_one_le_left (by positivity) hn₀
    gcongr

/-- If the parent passes on the union of two passing pools, up to a bad event, it fails at
`-(a+b)H/2` only when a child fails at its own `-nH/2`. -/
theorem plain_bottom (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hP : RightShift v P)
    (hQ : ∀ S T, Disjoint S T → P₁ S → P₂ T → P (S ∪ T) ∨ Bad (S ∪ T))
    (hB : (pairLaw h.geo H c₁ c₂).real {x | Bad (poolU h.geo x (-((a+b:ℕ)*H)/2))} ≤
      poolProb d (a+b) v (-((a+b:ℕ)*H)/2) Bad) :
    1-poolProb d (a+b) v (-((a+b:ℕ)*H)/2) P ≤
      (1-c₁.pass d a (-(a*H)/2))+(1-c₂.pass d b (-(b*H)/2))+2*readErr d a b+
        poolProb d (a+b) v (-((a+b:ℕ)*H)/2) Bad := by
  haveI := pairLaw_prob h c₁ c₂
  have ha : (0:ℝ) < a*H := mul_pos (by exact_mod_cast h.geo.a_pos) h.H_pos
  have hb : (0:ℝ) < b*H := mul_pos (by exact_mod_cast h.geo.b_pos) h.H_pos
  have hz : -(a*H)/2+-(b*H)/2 = -((a+b:ℕ)*H)/2 := by push_cast; ring
  have hs : -(a*H)/2 ∈ Ioc (-(a*H)) (a*H) := ⟨by linarith,by linarith⟩
  have ht : -(b*H)/2 ∈ Ioc (-(b*H)) (b*H) := ⟨by linarith,by linarith⟩
  have m := cut_measurable h c₁ c₂
  have t := cut_tails h c₁ c₂
  have t₁ := (abs_le.mp (t.1 _ hs)).1
  have t₂ := (abs_le.mp (t.2 _ (Ioc_subset_Icc_self hs) _ ht)).1
  set μ := pairLaw h.geo H c₁ c₂ with hμ
  let A := {x | -(a*H)/2 ≤ cutA h.geo H c₁ c₂ x}
  let B := {x | -(b*H)/2 ≤ cutB h.geo H c₁ c₂ (-(a*H)/2) x}
  let Q := {x : mSpace N d a b (c₁.C × c₂.C) | P (poolU h.geo x (-((a+b:ℕ)*H)/2))}
  let E := {x : mSpace N d a b (c₁.C × c₂.C) | Bad (poolU h.geo x (-((a+b:ℕ)*H)/2))}
  have hA : MeasurableSet A := measurableSet_le measurable_const m.1
  have hB' : MeasurableSet B := measurableSet_le measurable_const (m.2 _)
  have k₁ : μ.real (A ∩ B) ≤ μ.real (Q ∪ E) := by
    unfold Measure.real
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [cut_pass h c₁ c₂ hs ht] with x hx hAB
    have := hQ _ _ (pool_disjoint h.geo x _ _) (c₁.cert _ _ (hx.1.mp hAB.1))
      (c₂.cert _ _ (hx.2.mp hAB.2))
    rw [pool_union,hz] at this
    exact this
  have k₂ := measureReal_union_le (μ := μ) Q E
  have k₃ : μ.real Q = _ := parent_law h c₁ c₂ hP
    (z := -((a+b:ℕ)*H)/2) ⟨by linarith [h.range_nonneg],by linarith [h.range_nonneg]⟩
  have k₄ : μ.real E ≤ _ := hB
  have k₅ := measureReal_union_add_inter (μ := μ) (s := A) hB'
  have k₆ : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  have k₇ : μ.real A = measuredCutoffTail μ (cutA h.geo H c₁ c₂) (-(a*H)/2) := rfl
  have k₈ : μ.real B = measuredCutoffTail μ (cutB h.geo H c₁ c₂ (-(a*H)/2)) (-(b*H)/2) := rfl
  linarith

/-- The capped test fails at the bottom only if the test fails or the score is at most `1`. -/
theorem tie_bottom (w : ScoreWin N d v τ H) (hv : Window.Centered v) (hN : 12 ≤ N) (hn : 0 < n)
    (hsz : 5*(n*d) ≤ 3*N) (hdeep : 640*H^2 ≤ d) (hH : 4 ≤ H) (hP : RightShift v P) {θ : ℝ}
    (hθ : -1 ≤ θ) (u : unitInterval) :
    1-(tieTest hP θ u).pass d n (-(n*H)/2) ≤
      1-poolProb d n v (-(n*H)/2) P+4*Real.exp (-(H^2/2304)) := by
  have hnH : (0:ℝ) ≤ n*H := mul_nonneg (Nat.cast_nonneg _) w.H_nonneg
  have hz : |-(n*H)/2| ≤ n*H := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := low_score w hv hN hn hsz hdeep hH
  have h₂ (c : Bool) : poolProb d n v (-(n*H)/2) P ≤
      poolProb d n v (-(n*H)/2) (tieF v P θ c)+4*Real.exp (-(H^2/2304)) := by
    refine (poolProb_mono w hn hz (F := fun S => tieF v P θ c S ∨ ∑ i ∈ S, v i ≤ 1)
      fun S hS => ?_).trans ((poolProb_or w hn hz _ _).trans (by linarith))
    by_cases k : ∑ i ∈ S, v i ≤ 1
    · exact Or.inr k
    · exact Or.inl ⟨hS,Or.inl (by linarith)⟩
  have h₃ : (tieTest hP θ u).pass d n (-(n*H)/2) =
      u*poolProb d n v (-(n*H)/2) (tieF v P θ true)+
        (1-u)*poolProb d n v (-(n*H)/2) (tieF v P θ false) := by
    unfold CoinTest.pass tieTest; simp
  rw [h₃]
  nlinarith [mul_le_mul_of_nonneg_left (h₂ true) u.2.1,
    mul_le_mul_of_nonneg_left (h₂ false) (sub_nonneg.mpr u.2.2)]

/-- The Poisson error is `O(τ⁴)`. -/
theorem SeqOK.err_small {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
    (k : SeqOK N d r a b v τ H) : ∀ᶠ i in atTop, readErr (d i) a b ≤ 4*(τ i)^4 := by
  have ha : (0:ℝ) < a := by exact_mod_cast k.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast k.b_pos
  have hd : Tendsto (fun i => (d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp k.d_top
  have e (m : ℕ) (hm : (0:ℝ) < m) :
      Tendsto (fun i => (d i:ℝ)^(2:ℝ)*Real.exp (-nodeRate (d i) m/12)) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/480*(m:ℝ))
      (by positivity)).comp hd
    refine h₁.congr fun i => ?_
    simp only [Function.comp]
    congr 2
    unfold nodeRate; ring
  have h₂ := ((e (a+b) (by push_cast; positivity)).add (e a ha)).add (e b hb)
  simp only [add_zero] at h₂
  filter_upwards [h₂.eventually (ge_mem_nhds zero_lt_one)] with i hi
  have h₃ : (d i:ℝ)^2*readErr (d i) a b ≤ 1 := by
    refine le_trans (le_of_eq ?_) hi
    simp only [Real.rpow_two]
    unfold readErr lev; ring
  have h₄ := (k.node i).tau_ge
  have h₅ : 0 ≤ readErr (d i) a b := by unfold readErr; positivity
  have h₆ : 1 ≤ 4*(d i:ℝ)^2*(τ i)^4 := by
    have := mul_le_mul h₄ h₄ zero_le_one (by positivity)
    nlinarith
  calc readErr (d i) a b ≤ (4*(d i:ℝ)^2*(τ i)^4)*readErr (d i) a b :=
        le_mul_of_one_le_left h₅ h₆
    _ = 4*(τ i)^4*((d i:ℝ)^2*readErr (d i) a b) := by ring
    _ ≤ 4*(τ i)^4*1 := by gcongr
    _ = _ := by ring

end
end WindowHomogeneous
