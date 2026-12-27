module

public import Strip

@[expose] public section

/-! Local certificates for a piecewise affine clock. The right piece
owns every shared endpoint for the slope and price. -/
open Set
namespace TwoColours.Six

def Segment (P : ℝ → ℝ → ℝ → ℝ → Prop) (a b ha hb : ℝ) : Prop :=
  ∃ h d R : ℝ → ℝ, ContinuousOn h (Icc a b) ∧ h a = ha ∧ h b = hb ∧
    ∀ v ∈ Ico a b, HasDerivWithinAt h (d v) (Ioi v) v ∧ P v (h v) (d v) (R v)

namespace Segment
variable {P Q : ℝ → ℝ → ℝ → ℝ → Prop} {a b c ha hb hc d R : ℝ}

theorem join (left : Segment P a b ha hb) (right : Segment P b c hb hc)
    (hab : a < b) (hbc : b < c) : Segment P a c ha hc := by
  obtain ⟨f,d₁,R₁,hf,hfa,hfb,h₁⟩ := left
  obtain ⟨g,d₂,R₂,hg,hgb,hgc,h₂⟩ := right
  refine ⟨fun v => if v < b then f v else g v,
    fun v => if v < b then d₁ v else d₂ v,
    fun v => if v < b then R₁ v else R₂ v,
    glue_lt hf hg (hfb.trans hgb.symm),by simpa [hab] using hfa,
    by simpa [not_lt.mpr hbc.le] using hgc,?_⟩
  intro v hv
  constructor
  · apply join_deriv
    · intro h
      simp only [ite_eq_left h]
      exact (h₁ v ⟨hv.1,h⟩).1
    · intro h
      simp only [ite_eq_right (not_lt.mpr h)]
      exact (h₂ v ⟨h,hv.2⟩).1
  · rcases lt_or_ge v b with h|h
    · simpa only [ite_eq_left h] using (h₁ v ⟨hv.1,h⟩).2
    · simpa only [ite_eq_right (not_lt.mpr h)] using (h₂ v ⟨h,hv.2⟩).2

theorem line (hab : a < b) (hd : d = (hb-ha)/(b-a))
    (hp : ∀ v ∈ Ico a b, P v (ha+(v-a)*d) d R) :
    Segment P a b ha hb := by
  refine ⟨fun v => ha+(v-a)*d, fun _ => d, fun _ => R, by fun_prop,
    by simp, ?_, ?_⟩
  · dsimp only
    rw [hd,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  intro v hv
  refine ⟨?_,hp _ hv⟩
  have h := (((hasDerivWithinAt_id v (Ioi v)).sub_const a).mul_const d).const_add ha
  simpa only [id_eq,one_mul] using h

theorem mono (seg : Segment P a b ha hb)
    (h : ∀ v ∈ Ico a b, ∀ x d R, P v x d R → Q v x d R) :
    Segment Q a b ha hb := by
  obtain ⟨f,d,R,hf,hfa,hfb,h₁⟩ := seg
  exact ⟨f,d,R,hf,hfa,hfb,fun v hv => ⟨(h₁ v hv).1,h v hv _ _ _ (h₁ v hv).2⟩⟩

end Segment
end TwoColours.Six
