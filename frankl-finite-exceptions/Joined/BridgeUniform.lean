module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Joined.BridgeBisectionLaw

@[expose] public section

/-! Uniformity of the binary split construction, adapted from
earlier work on this problem.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Diffuse

noncomputable abbrev gam : Measure ℝ := gaussianReal 0 1
noncomputable abbrev gams : ℕ → Measure ℝ := fun _ => gam

private theorem split_atom_mixture {l k s a : ℕ}
    (ha : a ≤ s) (hak : a ≤ k) (h : k-a ≤ l-s) (hk : k ≤ l) :
    splitAtom l s k a * (1 / (s.choose a : ℝ)) *
      (1 / ((l-s).choose (k-a) : ℝ)) = 1 / (l.choose k : ℝ) := by
  have hL : (s.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have hR : ((l-s).choose (k-a) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have hT : (l.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [splitAtom, ite_eq_left hak]
  field_simp

lemma lmarg_eq {S : Finset ℕ} {f g : (ℕ → ℝ) → ℝ≥0∞} {w : ℕ → ℝ} {c : ℝ≥0∞} (hg : Measurable g)
    (h : ∀ y, (∀ i ∉ S, y i = w i) → f y = c * g y) :
    (∫⋯∫⁻_S, f ∂gams) w = c * (∫⋯∫⁻_S, g ∂gams) w := by
  unfold lmarginal
  have e := lintegral_const_mul (μ := Measure.pi fun i : S => gams i) c
    (f := fun y => g (Function.updateFinset w S y)) (hg.comp measurable_updateFinset)
  rw [← e]
  refine lintegral_congr fun y => h _ fun i hi => ?_
  simp [Function.updateFinset, hi]

/-- The indicator of the event that the marked set is `D`. -/
noncomputable def ind (l α k : ℕ) (D : Finset ℕ) (y : ℕ → ℝ) : ℝ≥0∞ :=
  if bridgeBuild l α k y = D then 1 else 0

lemma measurable_ind (l α k : ℕ) (D : Finset ℕ) : Measurable (ind l α k D) :=
  Measurable.ite ((measurable_bridgeBuild l α k) (measurableSet_singleton D)) measurable_const measurable_const

/-- `F` does not depend on the coordinates strictly between `α` and `α + l`. -/
def Free (F : (ℕ → ℝ) → ℝ≥0∞) (α l : ℕ) : Prop :=
  ∀ y y' : ℕ → ℝ, (∀ m, ¬(α < m ∧ m < α + l) → y m = y' m) → F y = F y'

lemma Free.mono {F : (ℕ → ℝ) → ℝ≥0∞} {α l α' l' : ℕ} (h : Free F α l) (h1 : α ≤ α')
    (h2 : α' + l' ≤ α + l) : Free F α' l' :=
  fun y y' hy => h y y' fun m hm => hy m fun h3 => hm ⟨by omega, by omega⟩

lemma lmarg_free {F : (ℕ → ℝ) → ℝ≥0∞} {α l m : ℕ} (h : Free F α l) (h1 : α < m) (h2 : m < α + l)
    (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    (∫⋯∫⁻_S, F ∂gams) (Function.update w m x) = (∫⋯∫⁻_S, F ∂gams) w := by
  unfold lmarginal
  refine lintegral_congr fun y => h _ _ fun j hj => ?_
  have : j ≠ m := by rintro rfl; exact hj ⟨h1, h2⟩
  by_cases hS : j ∈ S <;> simp [Function.updateFinset, hS, this]

lemma bridgeBuild_eq_iff {l α k : ℕ} (hl : 1 < l) (hk : k ≤ l) {D : Finset ℕ} (y : ℕ → ℝ) :
    bridgeBuild l α k y = D ↔ splitChildCount l k (y (α + l / 2)) = (D.filter fun x => x < α + l / 2).card ∧
      bridgeBuild (l / 2) α (D.filter fun x => x < α + l / 2).card y = D.filter (fun x => x < α + l / 2) ∧
      bridgeBuild (l - l / 2) (α + l / 2) (k - (D.filter fun x => x < α + l / 2).card) y =
        D.filter (fun x => ¬ x < α + l / 2) := by
  have e : bridgeBuild l α k y = bridgeBuild (l / 2) α (splitChildCount l k (y (α + l / 2))) y ∪
      bridgeBuild (l - l / 2) (α + l / 2) (k - splitChildCount l k (y (α + l / 2))) y := by
    rw [bridgeBuild, ite_eq_right (by omega)]
  obtain ⟨a1, a2, a3⟩ := splitChildCount_support hk (y (α + l / 2))
  constructor
  · intro h
    have s1 := bridgeBuild_subset (l / 2) α (splitChildCount l k (y (α + l / 2))) y
    have s2 := bridgeBuild_subset (l - l / 2) (α + l / 2) (k - splitChildCount l k (y (α + l / 2))) y
    have f1 : D.filter (fun x => x < α + l / 2) = bridgeBuild (l / 2) α (splitChildCount l k (y (α + l / 2))) y := by
      rw [← h, e, filter_union, filter_eq_self.2 fun x hx => (mem_Ico.1 (s1 hx)).2,
        filter_eq_empty_iff.2 fun x hx => by have := (mem_Ico.1 (s2 hx)).1; omega, union_empty]
    have f2 : D.filter (fun x => ¬ x < α + l / 2) =
        bridgeBuild (l - l / 2) (α + l / 2) (k - splitChildCount l k (y (α + l / 2))) y := by
      rw [← h, e, filter_union, filter_eq_empty_iff.2 fun x hx => by
        have := (mem_Ico.1 (s1 hx)).2; omega, filter_eq_self.2 fun x hx => by
        have := (mem_Ico.1 (s2 hx)).1; omega, empty_union]
    have f3 : (D.filter fun x => x < α + l / 2).card = splitChildCount l k (y (α + l / 2)) := by
      rw [f1, bridgeBuild_card _ _ _ _ a1]
    rw [f3]; exact ⟨rfl, f1.symm, f2.symm⟩
  · rintro ⟨h1, h2, h3⟩
    rw [e, h1, h2, h3, filter_union_filter_not_eq]

/-- **Uniformity**, in a form that allows induction over disjoint intervals. -/
theorem uniform_aux (l : ℕ) : ∀ (α k : ℕ) (D S : Finset ℕ) (w : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ≥0∞),
    Measurable F → Free F α l → (∀ m, α < m → m < α + l → m ∈ S) → k ≤ l → D ⊆ Ico α (α + l) →
    D.card = k → (∫⋯∫⁻_S, (fun y => ind l α k D y * F y) ∂gams) w =
      ENNReal.ofReal (1 / (l.choose k : ℝ)) * (∫⋯∫⁻_S, F ∂gams) w := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k D S w F hF hfree hS hk hD hDk
    by_cases h1 : l ≤ 1
    · refine lmarg_eq hF fun y _ => ?_
      have hb : bridgeBuild l α k y = D := by
        rw [bridgeBuild, ite_eq_left h1]
        split_ifs with h2
        · rw [h2] at hDk; exact (card_eq_zero.1 hDk).symm
        · refine (eq_of_subset_of_card_le hD ?_).symm
          rw [hDk, Nat.card_Ico]; omega
      have hch : l.choose k = 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · exact Nat.choose_zero_right _
        · have : k = l := by omega
          rw [this, Nat.choose_self]
      rw [ind, ite_eq_left hb, hch]; simp
    have hl1 : 1 < l := by omega
    have hm : α + l / 2 ∈ S := hS _ (by omega) (by omega)
    set m := α + l / 2 with hmd
    set D₁ := D.filter fun x => x < m with hD1
    set D₂ := D.filter fun x => ¬ x < m with hD2
    set a := D₁.card with ha
    have hcard : a + D₂.card = k := by rw [← hDk]; exact card_filter_add_card_filter_not _
    have sub1 : D₁ ⊆ Ico α (α + l / 2) := fun x hx => by
      have h2 := mem_filter.1 hx; have := mem_Ico.1 (hD h2.1); exact mem_Ico.2 ⟨this.1, h2.2⟩
    have sub2 : D₂ ⊆ Ico m (m + (l - l / 2)) := fun x hx => by
      have h2 := mem_filter.1 hx; have := mem_Ico.1 (hD h2.1); exact mem_Ico.2 ⟨by omega, by omega⟩
    have ha1 : a ≤ l / 2 := by have := card_le_card sub1; rw [Nat.card_Ico] at this; omega
    have ha2 : k - a ≤ l - l / 2 := by have := card_le_card sub2; rw [Nat.card_Ico] at this; omega
    set A := (∫⋯∫⁻_(S.erase m), F ∂gams) w with hA
    have hSF : (∫⋯∫⁻_S, F ∂gams) w = A := by
      rw [lmarginal_erase _ hF hm]
      have : ∀ x, (∫⋯∫⁻_(S.erase m), F ∂gams) (Function.update w m x) = A := fun x =>
        lmarg_free hfree (by omega) (by omega) _ _ _
      rw [lintegral_congr this]; simp
    have hmeas : ∀ l α k D, Measurable fun y => ind l α k D y * F y := fun l α k D =>
      (measurable_ind l α k D).mul hF
    set Q : ℝ≥0∞ := ENNReal.ofReal (1 / ((l / 2).choose a : ℝ)) *
      (ENNReal.ofReal (1 / ((l - l / 2).choose (k - a) : ℝ)) * A) with hQ
    have step : ∀ x : ℝ, (∫⋯∫⁻_(S.erase m), (fun y => ind l α k D y * F y) ∂gams)
        (Function.update w m x) = {x | splitChildCount l k x = a}.indicator (fun _ => Q) x := by
      intro x
      have hy : ∀ y : ℕ → ℝ, (∀ j ∉ S.erase m, y j = Function.update w m x j) → y m = x := fun y hy => by
        rw [hy m (notMem_erase _ _), Function.update_self]
      by_cases hx : splitChildCount l k x = a
      · rw [Set.indicator_of_mem (by exact hx)]
        have hfree2 : Free (fun y => ind (l - l / 2) m (k - a) D₂ y * F y) α (l / 2) := by
          intro y y' hyy
          have h3 : bridgeBuild (l - l / 2) m (k - a) y = bridgeBuild (l - l / 2) m (k - a) y' :=
            bridgeBuild_congr _ _ _ _ _ fun j h4 h5 => hyy j (by omega)
          have h4 := (hfree.mono (α' := α) (l' := l / 2) le_rfl (by omega)) y y' hyy
          simp only [ind, h3, h4]
        have e1 := lmarg_eq (S := S.erase m) (w := Function.update w m x) (c := 1)
          (f := fun y => ind l α k D y * F y)
          (g := fun y => ind (l / 2) α a D₁ y * (ind (l - l / 2) m (k - a) D₂ y * F y))
          ((measurable_ind _ _ _ _).mul (hmeas _ _ _ _)) fun y hyy => by
            have h3 := bridgeBuild_eq_iff (α := α) hl1 hk (D := D) y
            rw [← hmd, hy y hyy, ← hD1, ← hD2, ← ha] at h3
            rw [one_mul, ← mul_assoc]
            congr 1
            unfold ind
            by_cases h4 : bridgeBuild (l / 2) α a y = D₁ <;> by_cases h5 : bridgeBuild (l - l / 2) m (k - a) y = D₂ <;>
              simp [h3, h4, h5, hx]
        rw [e1, one_mul, ih (l / 2) (by omega) α a D₁ (S.erase m) _ _ (hmeas _ _ _ _) hfree2
          (fun j h3 h4 => mem_erase.2 ⟨by omega, hS j h3 (by omega)⟩) ha1 sub1 rfl,
          ih (l - l / 2) (by omega) m (k - a) D₂ (S.erase m) _ F hF (hfree.mono (by omega) (by omega))
          (fun j h3 h4 => mem_erase.2 ⟨by omega, hS j (by omega) (by omega)⟩) ha2 sub2 (by omega),
          lmarg_free hfree (by omega) (by omega)]
      · rw [Set.indicator_of_notMem (by exact hx)]
        have e1 := lmarg_eq (S := S.erase m) (w := Function.update w m x) (c := 0)
          (f := fun y => ind l α k D y * F y) (g := fun _ => 0) measurable_const fun y hyy => by
            have h3 := bridgeBuild_eq_iff (α := α) hl1 hk (D := D) y
            rw [← hmd, hy y hyy, ← hD1, ← hD2, ← ha] at h3
            simp [ind, h3, hx]
        rw [e1, zero_mul]
    have hms : MeasurableSet {x | splitChildCount l k x = a} := (splitChildCount_cdf_measurable l k) (measurableSet_singleton a)
    rw [lmarginal_erase _ (hmeas _ _ _ _) hm, lintegral_congr step, hSF, lintegral_indicator_const hms]
    have e2 : gam {x | splitChildCount l k x = a} = ENNReal.ofReal (splitAtom l (l / 2) k a) :=
      splitChildCount_atom hk a
    change Q * gam {x | splitChildCount l k x = a} = _
    rw [e2, hQ, ← split_atom_mixture ha1 (by omega) ha2 hk,
      ENNReal.ofReal_mul (by have := splitAtom_nonneg l (l / 2) k a; positivity),
      ENNReal.ofReal_mul (splitAtom_nonneg _ _ _ _)]
    ring

end Diffuse
