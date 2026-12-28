module

public import FixedProof.LastTools.Potential
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

/-!
# Exponential moment of the bisection error, and uniformity of the marked set
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LastTools

/-- The product normal law, one factor for each coordinate. -/
noncomputable abbrev gams : ℕ → Measure ℝ := fun _ => gam

lemma lmarg_le {S : Finset ℕ} {f g : (ℕ → ℝ) → ℝ≥0∞} {w : ℕ → ℝ} {c : ℝ≥0∞} (hg : Measurable g)
    (h : ∀ y, (∀ i ∉ S, y i = w i) → f y ≤ c * g y) :
    (∫⋯∫⁻_S, f ∂gams) w ≤ c * (∫⋯∫⁻_S, g ∂gams) w := by
  unfold lmarginal
  have e := lintegral_const_mul (μ := Measure.pi fun i : S => gams i) c
    (f := fun y => g (Function.updateFinset w S y)) (hg.comp measurable_updateFinset)
  rw [← e]
  refine lintegral_mono fun y => h _ fun i hi => ?_
  simp [Function.updateFinset, hi]

lemma lmarg_eq {S : Finset ℕ} {f g : (ℕ → ℝ) → ℝ≥0∞} {w : ℕ → ℝ} {c : ℝ≥0∞} (hg : Measurable g)
    (h : ∀ y, (∀ i ∉ S, y i = w i) → f y = c * g y) :
    (∫⋯∫⁻_S, f ∂gams) w = c * (∫⋯∫⁻_S, g ∂gams) w := by
  unfold lmarginal
  have e := lintegral_const_mul (μ := Measure.pi fun i : S => gams i) c
    (f := fun y => g (Function.updateFinset w S y)) (hg.comp measurable_updateFinset)
  rw [← e]
  refine lintegral_congr fun y => h _ fun i hi => ?_
  simp [Function.updateFinset, hi]

lemma measurable_qsplit (l k : ℕ) : Measurable (qsplit l k) := by
  refine measurable_of_Iic fun a => ?_
  have hS : ∀ b, MeasurableSet {x | Phi x ≤ ∑ j ∈ range (b + 1), hyp l k (l / 2) j} := fun b =>
    measurableSet_le continuous_Phi.measurable measurable_const
  have e : qsplit l k ⁻¹' Set.Iic a =
      (⋃ b ∈ Set.Iic a, {x | Phi x ≤ ∑ j ∈ range (b + 1), hyp l k (l / 2) j}) ∪
        ⋂ b, {x | Phi x ≤ ∑ j ∈ range (b + 1), hyp l k (l / 2) j}ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq, exists_prop]
    by_cases hx : ∃ b, Phi x ≤ ∑ j ∈ range (b + 1), hyp l k (l / 2) j
    · constructor
      · intro h
        exact Or.inl ⟨_, h, Nat.sInf_mem (s := {a : ℕ | Phi x ≤ ∑ b ∈ range (a + 1), hyp l k (l / 2) b}) hx⟩
      · rintro (⟨b, hb, h⟩ | h)
        · exact (Nat.sInf_le h).trans hb
        · obtain ⟨b, hb⟩ := hx; exact absurd hb (h b)
    · have hx' := not_exists.1 hx
      have h0 : qsplit l k x = 0 := by
        have : {a : ℕ | Phi x ≤ ∑ b ∈ range (a + 1), hyp l k (l / 2) b} = ∅ := by
          ext b; simpa using hx' b
        unfold qsplit qhyp; rw [this, Nat.sInf_empty]
      rw [h0]; exact ⟨fun _ => Or.inr hx', fun _ => Nat.zero_le _⟩
  rw [e]
  exact (MeasurableSet.biUnion (Set.to_countable _) fun b _ => hS b).union
    (MeasurableSet.iInter fun b => (hS b).compl)

/-- Substitution of a measurable count into a family of measurable functions. -/
lemma measurable_subst {β : Type*} [MeasurableSpace β] {f : ℕ → (ℕ → ℝ) → β} (hf : ∀ a, Measurable (f a))
    {q : (ℕ → ℝ) → ℕ} (hq : Measurable q) : Measurable fun w => f (q w) w :=
  (measurable_from_prod_countable_right (f := fun z : ℕ × (ℕ → ℝ) => f z.1 z.2) hf).comp
    (hq.prodMk measurable_id)

lemma measurable_maj (C p : ℝ) (l : ℕ) : ∀ α k i : ℕ, Measurable (maj C p l α k i) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k i
    by_cases h1 : l ≤ 1
    · have : maj C p l α k i = fun _ => 0 := by funext w; rw [maj, ite_eq_left h1]
      rw [this]; exact measurable_const
    have hq : Measurable fun w : ℕ → ℝ => qsplit l k (w (α + l / 2)) :=
      (measurable_qsplit l k).comp (measurable_pi_apply _)
    have h0 : Measurable fun w : ℕ → ℝ =>
        tent l i * (C * (1 + w (α + l / 2) ^ 2 + (k - l * p) ^ 2 / l)) := by fun_prop
    by_cases h2 : i ≤ l / 2
    · have : maj C p l α k i = fun w => tent l i * (C * (1 + w (α + l / 2) ^ 2 + (k - l * p) ^ 2 / l)) +
          maj C p (l / 2) α (qsplit l k (w (α + l / 2))) i w := by
        funext w; rw [maj, ite_eq_right h1, ite_eq_left h2]
      rw [this]
      exact h0.add (measurable_subst (f := fun a => maj C p (l / 2) α a i) (fun a => ih _ (by omega) _ _ _) hq)
    · have : maj C p l α k i = fun w => tent l i * (C * (1 + w (α + l / 2) ^ 2 + (k - l * p) ^ 2 / l)) +
          maj C p (l - l / 2) (α + l / 2) (k - qsplit l k (w (α + l / 2))) (i - l / 2) w := by
        funext w; rw [maj, ite_eq_right h1, ite_eq_right h2]
      rw [this]
      exact h0.add (measurable_subst (f := fun a => maj C p (l - l / 2) (α + l / 2) (k - a) (i - l / 2))
        (fun a => ih _ (by omega) _ _ _) hq)

/-- **Exponential moment of the error**, over any set of coordinates containing those inside the interval. -/
theorem exp_moment {C c p : ℝ} (hc : 0 < c) (hC : 0 < C) (hcC : c * (2322 * C) = 1 / 4) (l : ℕ) :
    ∀ (α k i : ℕ) (S : Finset ℕ) (w : ℕ → ℝ), (∀ m, α < m → m < α + l → m ∈ S) → k ≤ l → i ≤ l →
    (∫⋯∫⁻_S, (fun y => ENNReal.ofReal (Real.exp (c * maj C p l α k i y))) ∂gams) w ≤
      ENNReal.ofReal (Real.exp (pot C c p l k i)) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k i S w hS hk hi
    have hmeas : ∀ l α k i, Measurable fun y => ENNReal.ofReal (Real.exp (c * maj C p l α k i y)) :=
      fun l α k i => ((measurable_maj C p l α k i).const_mul c).exp.ennreal_ofReal
    by_cases h1 : l ≤ 1
    · have h2 := lmarg_le (S := S) (w := w) (c := ENNReal.ofReal (Real.exp (pot C c p l k i)))
        (f := fun y => ENNReal.ofReal (Real.exp (c * maj C p l α k i y))) (g := fun _ => 1)
        measurable_const fun y _ => by
          have h3 : bd l i = 0 := by unfold bd; omega
          rw [maj, ite_eq_left h1, pot, h3]; simp
      refine h2.trans ?_
      simp [lmarginal]
    have hm : α + l / 2 ∈ S := hS _ (by omega) (by omega)
    set m := α + l / 2 with hmd
    set r := √((bd l i : ℝ) / l) with hr
    have hr1 : r ≤ 1 := Real.sqrt_le_one.2 (div_le_one_of_le₀
      (by exact_mod_cast (by unfold bd; omega : bd l i ≤ l)) (Nat.cast_nonneg _))
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    rw [lmarginal_erase _ (hmeas _ _ _ _) hm]
    have step : ∀ x : ℝ, (∫⋯∫⁻_(S.erase m), (fun y => ENNReal.ofReal (Real.exp (c * maj C p l α k i y))) ∂gams)
        (Function.update w m x) ≤ ENNReal.ofReal (Real.exp (pot C c p l k i - 3 * (r / 4))) *
          ENNReal.ofReal (Real.exp (r / 4 * (1 + x ^ 2))) := by
      intro x
      obtain ⟨a1, a2, a3⟩ := qsplit_support hk x
      have hp := pot_child (p := p) hc hC hcC (by omega : 2 ≤ l) hk hi x
      have hy : ∀ y : ℕ → ℝ, (∀ j ∉ S.erase m, y j = Function.update w m x j) → y m = x := fun y hy => by
        rw [hy m (notMem_erase _ _), Function.update_self]
      by_cases h2 : i ≤ l / 2
      · rw [ite_eq_left h2] at hp
        refine (lmarg_le (c := ENNReal.ofReal (Real.exp (c * (tent l i *
          (C * (1 + x ^ 2 + (k - l * p) ^ 2 / l)))))) (hmeas (l / 2) α (qsplit l k x) i)
          fun y hyy => ?_).trans ?_
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
          refine le_of_eq ?_
          conv_lhs => rw [maj, ite_eq_right h1, ite_eq_left h2]
          rw [← hmd, hy y hyy]
        · refine (mul_le_mul_right (ih _ (by omega) α (qsplit l k x) i (S.erase m) _
            (fun j h3 h4 => mem_erase.2 ⟨by omega, hS j h3 (by omega)⟩) a1 h2) _).trans ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hp)
      · rw [ite_eq_right h2] at hp
        refine (lmarg_le (c := ENNReal.ofReal (Real.exp (c * (tent l i *
          (C * (1 + x ^ 2 + (k - l * p) ^ 2 / l)))))) (hmeas (l - l / 2) m (k - qsplit l k x) (i - l / 2))
          fun y hyy => ?_).trans ?_
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
          refine le_of_eq ?_
          conv_lhs => rw [maj, ite_eq_right h1, ite_eq_right h2]
          rw [← hmd, hy y hyy]
        · refine (mul_le_mul_right (ih _ (by omega) m (k - qsplit l k x) (i - l / 2) (S.erase m) _
            (fun j h3 h4 => mem_erase.2 ⟨by omega, hS j (by omega) (by omega)⟩) a3 (by omega)) _).trans ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hp)
    refine (lintegral_mono step).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (lintegral_exp_sq (by positivity) (by linarith)) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]

/-- The product of the three uniform laws. -/
lemma hyp_mul_uniform {l k s a : ℕ} (ha : a ≤ s) (hak : a ≤ k) (hs : s ≤ l) (h : k - a ≤ l - s) (hk : k ≤ l) :
    hyp l k s a * (1 / (s.choose a : ℝ)) * (1 / ((l - s).choose (k - a) : ℝ)) = 1 / (l.choose k : ℝ) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hak
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d, rfl⟩ : ∃ d, l = a + b + (c + d) := ⟨l - (a + b) - c, by omega⟩
  unfold hyp
  rw [ite_eq_left ha, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    show a + b + (c + d) - (a + c) = b + d by omega]
  have e : (((a + b + (c + d)).choose (a + c) : ℕ) : ℝ) =
      (a + c + (b + d)).factorial / ((a + c).factorial * (b + d).factorial) := by
    rw [show a + b + (c + d) = a + c + (b + d) by ring, Nat.cast_add_choose]
  rw [e, Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose,
    Nat.cast_add_choose, show a + c + (b + d) = a + b + (c + d) by ring]
  have f : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have := f a; have := f b; have := f c; have := f d; have := f (a + b); have := f (c + d)
  have := f (a + c); have := f (b + d); have := f (a + b + (c + d))
  field_simp

lemma measurableSet_bld (l : ℕ) : ∀ (α k : ℕ) (D : Finset ℕ), MeasurableSet {w | bld l α k w = D} := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k D
    by_cases h1 : l ≤ 1
    · have : {w : ℕ → ℝ | bld l α k w = D} = {w | (if k = 0 then ∅ else Ico α (α + l)) = D} := by
        ext w; rw [Set.mem_ofPred_eq, bld, ite_eq_left h1]; rfl
      rw [this]; exact MeasurableSet.const _
    have hq : Measurable fun w : ℕ → ℝ => qsplit l k (w (α + l / 2)) :=
      (measurable_qsplit l k).comp (measurable_pi_apply _)
    have : {w : ℕ → ℝ | bld l α k w = D} = ⋃ a : ℕ, ⋃ D₁ : Finset ℕ, ⋃ D₂ : Finset ℕ, ⋃ _ : D₁ ∪ D₂ = D,
        {w | qsplit l k (w (α + l / 2)) = a} ∩ ({w | bld (l / 2) α a w = D₁} ∩
          {w | bld (l - l / 2) (α + l / 2) (k - a) w = D₂}) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
      rw [bld, ite_eq_right h1]
      constructor
      · intro h; exact ⟨_, _, _, h, rfl, rfl, rfl⟩
      · rintro ⟨a, D₁, D₂, h, rfl, rfl, rfl⟩; exact h
    rw [this]
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun D₁ => MeasurableSet.iUnion fun D₂ =>
      MeasurableSet.iUnion fun _ => ?_
    exact (hq (measurableSet_singleton a)).inter ((ih _ (by omega) _ _ _).inter (ih _ (by omega) _ _ _))

end LastTools
