module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Joined.WindowHomogeneous.GroupTest
public import Joined.WindowMerge.RankedScoreCap

@[expose] public section

/-! Lemma 18.8: the two top cutoffs. `P s` says that the first group passes on the pool at
displacement `s`, `Q t` that the second passes on the complement at displacement `t`. -/

namespace WindowHomogeneous

open Set MeasureTheory WindowMerge

theorem cutoff_mem {P : ℝ → Prop} {lo hi : ℝ} (h : lo ≤ hi) :
    parentClipCutoff P lo hi ∈ Icc lo hi := by
  have hb : BddAbove ({lo} ∪ {z | z ∈ Icc lo hi ∧ P z}) := ⟨hi,by
    rintro x (rfl | hx)
    exacts [h,hx.1.2]⟩
  refine ⟨le_csSup hb (Or.inl rfl),csSup_le ⟨lo,Or.inl rfl⟩ ?_⟩
  rintro x (rfl | hx)
  exacts [h,hx.1.2]

/-- Below its cutoff, and above the bottom, an antitone test passes. -/
theorem pass_of_lt_cutoff {P : ℝ → Prop} {lo hi z : ℝ} (hP : Antitone P) (hz : lo ≤ z)
    (h : z < parentClipCutoff P lo hi) : P z := by
  obtain ⟨x,hx,hzx⟩ := exists_lt_of_lt_csSup ⟨lo,Or.inl rfl⟩ h
  rcases hx with hx | hx
  · rw [mem_singleton_iff.mp hx] at hzx; exact absurd hzx (not_lt.mpr hz)
  · exact hP hzx.le hx.2

/-- The three cases of the proof of 18.8. -/
theorem top_cutoffs {P Q : ℝ → Prop} (hP : Antitone P) (hQ : Antitone Q) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hPQ : ∀ s, P s → ¬ Q (-s)) :
    let X := parentClipCutoff P (-a) a
    let Y := parentClipCutoff Q (-b) b
    0 < X+Y → Q a ∧ X+Y ≤ b-a := by
  intro X Y hXY
  have hX : X ∈ Icc (-a) a := cutoff_mem (by linarith)
  have hY : Y ∈ Icc (-b) b := cutoff_mem (by linarith)
  rcases eq_or_lt_of_le hX.1 with h | h
  · have hY' : a < Y := by linarith
    exact ⟨pass_of_lt_cutoff hQ (by linarith) hY',by linarith [hY.2]⟩
  · rcases eq_or_lt_of_le hY.1 with h' | h'
    · linarith [hX.2]
    · have hlt : max (-a) (-Y) < min X b := by
        rw [max_lt_iff,lt_min_iff,lt_min_iff]
        exact ⟨⟨h,by linarith [hX.1,hX.2]⟩,⟨by linarith,by linarith⟩⟩
      obtain ⟨s,hs₁,hs₂⟩ := exists_between hlt
      have h₁ := max_lt_iff.mp hs₁
      have h₂ := lt_min_iff.mp hs₂
      exact absurd (pass_of_lt_cutoff hQ (by linarith) (by linarith [h₁.2] : -s < Y))
        (hPQ s (pass_of_lt_cutoff hP h₁.1.le h₂.1))

/-- Lemma 18.8 in finite form: `E(X+Y) ≤ (b-a)P(B passes at a)`. By 12.3 and (G1) the
probability on the right is at most `C exp(-crR'²)`. -/
theorem top_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P Q : Ω → ℝ → Prop) (hP : ∀ x, Antitone (P x)) (hQ : ∀ x, Antitone (Q x)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hPQ : ∀ x s, P x s → ¬ Q x (-s))
    (hm : MeasurableSet {x | Q x a}) :
    ∫ x, (parentClipCutoff (P x) (-a) a+parentClipCutoff (Q x) (-b) b) ∂μ ≤
      (b-a)*μ.real {x | Q x a} := by
  have hpt (x) : parentClipCutoff (P x) (-a) a+parentClipCutoff (Q x) (-b) b ≤
      {x | Q x a}.indicator (fun _ => b-a) x := by
    by_cases h : 0 < parentClipCutoff (P x) (-a) a+parentClipCutoff (Q x) (-b) b
    · have := top_cutoffs (hP x) (hQ x) ha hab (hPQ x) h
      rw [indicator_of_mem (show x ∈ {x | Q x a} from this.1)]
      exact this.2
    · exact (not_lt.mp h).trans (indicator_nonneg (fun _ _ => by linarith) x)
  have hint : Integrable ({x | Q x a}.indicator fun _ => b-a) μ :=
    (integrable_const (b-a)).indicator hm
  have h₁ : ∫ x, {x | Q x a}.indicator (fun _ => b-a) x ∂μ = (b-a)*μ.real {x | Q x a} := by
    rw [integral_indicator_const _ hm,smul_eq_mul,mul_comm]
  rw [← h₁]
  by_cases hi : Integrable (fun x => parentClipCutoff (P x) (-a) a+
      parentClipCutoff (Q x) (-b) b) μ
  · exact integral_mono hi hint hpt
  · rw [integral_undef hi]
    exact integral_nonneg fun x => indicator_nonneg (fun _ _ => by linarith) x

end WindowHomogeneous
