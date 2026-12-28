module

public import Gap
public import Late

@[expose] public section

open Set MeasureTheory TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours

/-- Ordinary charge in Section 4. The derivative of Y is signed.
Take the positive part only after combining both derivative terms. -/
def ordinary (n j : ℕ) (Y η dY dη : ℝ → ℝ) (v : ℝ) :=
  max 0 (-(dY v * primitive n j (η v) +
    Y v * ((η v)^j*(1-η v)^(n-j-1) * dη v)))

lemma primitive_slope (n j : ℕ) (v : ℝ) :
    HasDerivAt (primitive n j) (v^j*(1-v)^(n-j-1)) v := by
  have hc : Continuous (fun u : ℝ => u^j*(1-u)^(n-j-1)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem ordinary_integral (n j : ℕ) (Y η dY dη : ℝ → ℝ) {l p : ℝ} (hl : l ≤ p)
    (hc : ContinuousOn (fun v => Y v * primitive n j (η v)) (Icc l p))
    (hY : ∀ v ∈ Ioo l p, HasDerivWithinAt Y (dY v) (Ioi v) v)
    (hη : ∀ v ∈ Ioo l p, HasDerivWithinAt η (dη v) (Ioi v) v)
    (hi : IntegrableOn (ordinary n j Y η dY dη) (Icc l p)) :
    Y l * primitive n j (η l) - Y p * primitive n j (η p) ≤
      ∫ v in l..p, ordinary n j Y η dY dη v := by
  have hd (v) (hv : v ∈ Ioo l p) :=
    ((hY v hv).mul ((primitive_slope n j (η v)).comp_hasDerivWithinAt v (hη v hv))).neg
  have bound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hl hc.neg
    hd hi (fun _ _ => le_max_right _ _)
  simpa only [Pi.neg_apply,neg_sub_neg] using bound

/-- No monotonicity of the potential is assumed below a. -/
theorem adjacent_integral {V : Type} [DecidableEq V] {π : Finset V → ℝ}
    {time : V → ℝ} {L : List V} (Q : Finset V) (i : V) {a : ℝ}
    (anti : Antitone π) (interior : ∀ P, π P ∈ Ioo (0:ℝ) 1)
    (ord : Ordered time L) (gap : ∀ j ∈ L, time j ≤ 0 ∨ a ≤ time j)
    (n j : ℕ) (Y η dY dη : ℝ → ℝ)
    (mono : AntitoneOn (fun v => Y v * primitive n j (η v)) (Ico a 1)) :
    let l := threshold π time i Q L
    let p := π (run π time Q L)
    let p' := π (run π time (insert i Q) L)
    ContinuousOn (fun v => Y v * primitive n j (η v)) (Icc l p) →
    (∀ v ∈ Ioo l p, HasDerivWithinAt Y (dY v) (Ioi v) v) →
    (∀ v ∈ Ioo l p, HasDerivWithinAt η (dη v) (Ioi v) v) →
    IntegrableOn (ordinary n j Y η dY dη) (Icc l p) →
    Y p' * primitive n j (η p') - Y p * primitive n j (η p) ≤
      ∫ v in l..p, ordinary n j Y η dY dη v := by
  intro l p p' hc hY hη hi
  have le : l ≤ p := threshold_le_root anti ord i Q
  apply le_trans _ (ordinary_integral n j Y η dY dη le hc hY hη hi)
  refine sub_le_sub ?_ le_rfl
  rcases lt_or_ge l a with h | h
  · have e : p' = l := gap_eq anti (fun P => (interior P).1) ord gap h
    rw [e]
  · have h' : l ≤ p' := threshold_le_forced anti ord i Q
    exact mono ⟨h,le.trans_lt (interior _).2⟩ ⟨h.trans h',(interior _).2⟩ h'

end AllColours
