module

public import Joined.WindowPair.ClaimCross

@[expose] public section

/-! The score of a row at its cutoff is at most `δ` up to the path error and the ends of the clip. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

variable {N : ℕ} {v : Fin N → ℝ} {τ R δ : ℝ} {f : Finset (Fin N) → ℝ}

/-- The next reading time after the cutoff. -/
noncomputable def after (R τ T : ℝ) : ℝ := min (T+τ) R

theorem after_mem (hτ : 0 ≤ τ) (hR : 0 ≤ R) {T : ℝ} (hT : |T| ≤ R) :
    |after R τ T| ≤ R ∧ |after R τ T| ≤ |T|+τ := by
  have h := abs_le.mp hT
  have h₁ := neg_abs_le T; have h₂ := le_abs_self T
  unfold after
  constructor <;> rw [abs_le] <;> constructor
  · exact le_min (by linarith) (by linarith)
  · exact min_le_right _ _
  · exact le_min (by linarith) (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- The contribution of the ends of the clip. -/
noncomputable def endPart (R V T : ℝ) : ℝ := (|V|+|T|)*(if R-1 ≤ |T| then 1 else 0)

theorem endPart_nonneg (R V T : ℝ) : 0 ≤ endPart R V T := by
  unfold endPart; split_ifs <;> positivity

theorem cut_score (hR : 1 ≤ R) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hδ : 0 ≤ δ) (hf : LeafTest v f)
    (hoff : ∀ U, δ < |∑ i ∈ U, v i| → f U = thresholdTest v U) {X : ℝ → Finset (Fin N)}
    (hX : LeftCont X) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (V : ℝ) :
    |setScore v (X (cutoff R f θ X))| ≤ δ+τ+
      |setScore v (X (cutoff R f θ X))-V+cutoff R f θ X|+
        |setScore v (X (after R τ (cutoff R f θ X)))-V+after R τ (cutoff R f θ X)|+
          endPart R V (cutoff R f θ X) := by
  set T := cutoff R f θ X with hT
  have hm : T ∈ Set.Icc (-R) R := cutoff_mem (by linarith) f θ X
  have hE := endPart_nonneg R V T
  set e := setScore v (X T)-V+T with he
  set e' := setScore v (X (after R τ T))-V+after R τ T with he'
  rcases le_or_gt (R-1) (|T|) with hend|hin
  · have h₁ : endPart R V T = |V|+|T| := by unfold endPart; rw [if_pos hend,mul_one]
    have h₂ : setScore v (X T) = e+(V-T) := by rw [he]; ring
    rw [h₂,h₁]
    have := abs_add_le e (V-T); have := abs_sub V T; have := abs_nonneg e'
    linarith
  · have ha : after R τ T = T+τ := min_eq_left (by have := le_abs_self T; linarith)
    have hlow : -R < T := by have := neg_abs_le T; linarith
    have h₁ : θ ≤ f (X T) := cutoff_pass (by linarith) hX hlow
    have h₂ : -δ ≤ setScore v (X T) := by
      by_contra hc
      have hV : ∑ i ∈ X T, v i < -δ := not_le.mp hc
      rw [hoff _ (by rw [abs_of_neg (by linarith)]; linarith),thresholdTest,
        if_neg (by linarith)] at h₁
      linarith
    have h₃ : setScore v (X (T+τ)) ≤ δ := by
      by_contra hc
      have hV : δ < ∑ i ∈ X (T+τ), v i := not_le.mp hc
      have h₄ : f (X (T+τ)) = 1 := by
        rw [hoff _ (by rw [abs_of_pos (by linarith)]; exact hV),thresholdTest,if_pos (by linarith)]
      have := le_cutoff (R := R) (s := T+τ) ⟨by linarith,by have := le_abs_self T; linarith⟩
        (f := f) (θ := θ) (X := X) (by rw [h₄]; exact hθ₁)
      linarith
    have h₄ : setScore v (X T) = setScore v (X (T+τ))+τ+e-e' := by rw [he,he',ha]; ring
    have := neg_abs_le e; have := le_abs_self e; have := neg_abs_le e'; have := le_abs_self e'
    have := abs_nonneg e; have := abs_nonneg e'
    rw [abs_le]; constructor <;> linarith

variable {d k n : ℕ} [NeZero d]

theorem coin_pos {l u κ : ℝ} (h : PairWindow d k N v κ τ l R u) :
    ∀ᵐ ω ∂trialLaw d k v κ l u, (0 < ω.2.1 ∧ ω.2.1 ≤ 1) ∧ 0 < ω.2.2 ∧ ω.2.2 ≤ 1 := by
  have := h.probState
  have h₀ : ∀ᵐ θ ∂coinLaw, 0 < θ ∧ θ ≤ 1 := by
    unfold coinLaw
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ using hθ
  have q : Measure.QuasiMeasurePreserving (Prod.snd : Trial d k N l → ℝ × ℝ) (trialLaw d k v κ l u)
      (coinLaw.prod coinLaw) := Measure.quasiMeasurePreserving_snd
  exact ((Measure.quasiMeasurePreserving_fst.comp q).ae h₀).and
    ((Measure.quasiMeasurePreserving_snd.comp q).ae h₀)

/-- `V(U) = V(A)+V(B)`. -/
theorem union_score {l u κ : ℝ} (h : PairWindow d k N v κ τ l R u) :
    ∀ᵐ ω ∂trialLaw d k v κ l u, scoreU h.R0 v (trialU R ω) =
      setScore v (stateA ω.1 0)+setScore v (stateB ω.1 0 0) := by
  filter_upwards [good_ae h] with ω hω
  change setScore v (stateU ω.1 0) = _
  rw [hω.stateB_zero h.u0.le]
  unfold stateU stateA
  rw [pathAt_zero (fun i => (hω i).2.1.pos₂ h.u0.le),
    pathAt_zero (fun i => (hω i).2.1.pos₂ h.u0.le),
    pathAt_zero (fun i => (hω i).1.pos₂ h.u0.le)]
  unfold setScore
  rw [map_union,sum_union]
  refine (Finset.disjoint_map _).mpr (Finset.disjoint_left.mpr fun p hp hq => ?_)
  obtain ⟨a,-,rfl⟩ := mem_map.mp hp
  obtain ⟨b,-,hb⟩ := mem_map.mp hq
  exact Sum.inr_ne_inl hb
end WindowPair
