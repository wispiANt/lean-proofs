module

public import Joined.WindowMerge.StartScoreMonotonicity
public import Joined.WindowMerge.TripleDrift

@[expose] public section

open MeasureTheory Set
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
def edgeReading (v : Fin 3 → ℝ) (both : Bool) (s : ℝ) (x : StartOneTriple) : ℝ :=
  v (startOneTripleAStrict x s)+(if both then v (startOneTripleBStrict s x 0) else 0)

theorem edge_reading_bound (v : Fin 3 → ℝ) (both : Bool) (s : ℝ) :
    ClipBound univ (edgeReading v both s) := by
  have ha := ClipBound.of_finite univ v _ (start_A_strict_measurable s)
  have hb := ClipBound.of_finite univ (fun i => if both then v i else 0) _
    (start_B_strict_measurable s 0)
  obtain ⟨ha,A,hA,h₁⟩ := ha
  obtain ⟨hb,B,hB,h₂⟩ := hb
  exact ⟨ha.add hb,A+B,add_nonneg hA hB,fun x hx =>
    (abs_add_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))⟩

theorem edge_middle_identity (v : Fin 3 → ℝ) (x : StartOneTriple) (s t : ℝ) :
    v (startOneTripleBStrict s x t) =
      edgeReading v true (s+t) x-edgeReading v false s x := by
  have h : tripleSecond ≠ tripleThird := by decide
  by_cases hi : x.2.1 = tripleSecond
  · simp only [edgeReading,startOneTripleAStrict,startOneTripleBStrict,hi,h,true_and,
      false_and,ite_false,ite_true,Bool.false_eq_true,add_zero]
    split_ifs <;> ring
  simp [edgeReading,startOneTripleAStrict,startOneTripleBStrict,hi]

theorem edge_reading_monotone (v : Fin 3 → ℝ) (both : Bool) (x : StartOneTriple)
    (hx : (x.2.1 = tripleSecond → v (x.1 1) < v (x.1 0)) ∧
      (x.2.1 = tripleThird → v (x.1 2) < v (x.1 1))) :
    Antitone (fun s => edgeReading v both s x) := by
  intro s t hst
  cases both
  · simp only [edgeReading,Bool.false_eq_true,ite_false,add_zero]
    exact (strict_A_antitone v x hx.1 hst).elim (fun h => (congrArg v h).le) le_of_lt
  · have h₁ := edge_middle_identity v x 0 s
    have h₂ := edge_middle_identity v x 0 t
    rw [zero_add] at h₁ h₂
    linarith [((start_middle_score_monotone v x (fun h => (hx.1 h).le)
      (fun h => (hx.2 h).le)).2 0 hst : v (startOneTripleBStrict 0 x t) ≤ v (startOneTripleBStrict 0 x s))]

theorem edge_reading_average (v : Fin 3 → ℝ) (κ L R s : ℝ) (both : Bool)
    (hs : s ∈ Icc L R) (hκ : 0 ≤ κ)
    (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2)) :
    (∫ x, edgeReading v both s x ∂startOneTripleMeasure v κ L R) =
      𝔼 e : StartLetters, (1-κ*s*(v (e 0)-v (e 2)))*(v (e 0)+(if both then v (e 1) else 0)) := by
  let μ := startOneTripleMeasure v κ L R
  haveI : IsProbabilityMeasure μ := start_one_triple_probability _ _ _ _ (hs.1.trans hs.2) hκ hu
  let w := fun i => if both then v i else 0
  have ha := (ClipBound.of_finite univ v _ (start_A_strict_measurable s)).all_integrable μ
  have hb := (ClipBound.of_finite univ w _ (start_B_strict_measurable s 0)).all_integrable μ
  have h₀ := strict_chronological_orientation_pairing v κ L R s 0 hs.1 hs.2
    (by simpa using hs.1) (by simpa using hs.2) hκ hu
  have h₁ := h₀ v (fun _ => 1)
  have h₂ := h₀ (fun _ => 1) w
  simp only [one_mul,mul_one] at h₁ h₂
  unfold edgeReading
  rw [integral_add ha hb,h₁,h₂,Fintype.expect_eq_sum_div_card,← Finset.sum_add_distrib,
    Finset.sum_div]
  have hc : Fintype.card StartLetters = 6 := by
    rw [Fintype.card_perm,Fintype.card_fin]; decide
  rw [hc,Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [merge_orientation_mass]
  unfold w
  ring

theorem edge_reading_drift (v : Fin 3 → ℝ) (κ L R s : ℝ) (both : Bool)
    (h₀ : L ≤ 0) (h₁ : 0 ≤ R) (hs : s ∈ Icc L R)
    (hκ : 0 ≤ κ)
    (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2)) :
    (∫ x, edgeReading v both s x-edgeReading v both 0 x ∂startOneTripleMeasure v κ L R) =
      -κ*s*tripleDrift v := by
  let μ := startOneTripleMeasure v κ L R
  haveI : IsProbabilityMeasure μ := start_one_triple_probability _ _ _ _ (h₀.trans h₁) hκ hu
  let F (e : StartLetters) := (v (e 0)-v (e 2))*(v (e 0)+(if both then v (e 1) else 0))
  let G (e : StartLetters) := (v (e 2)-v (e 0))*(v (e 2)+(if both then v (e 1) else 0))
  have he : (𝔼 e, F e) = 𝔼 e, G e := by
    let σ := Equiv.swap (0 : Fin 3) 2
    refine Fintype.expect_equiv (Equiv.equivCongr σ.symm (Equiv.refl (Fin 3))) _ _ ?_
    intro e
    rfl
  have hd : (𝔼 e, F e) = tripleDrift v := by
    have ht : (𝔼 e, F e)+(𝔼 e, G e) = 2*tripleDrift v := by
      rw [← Finset.expect_add_distrib,tripleDrift,Finset.mul_expect]
      refine Finset.expect_congr rfl fun e _ => ?_
      change F e+G e = 2*((v (e 0)-v (e 2))^2/2)
      unfold F G; ring
    linarith
  rw [integral_sub ((edge_reading_bound v both s).all_integrable μ)
      ((edge_reading_bound v both 0).all_integrable μ),
    edge_reading_average v κ L R s both hs hκ hu,edge_reading_average v κ L R 0 both ⟨h₀,h₁⟩ hκ hu,
    ← hd,← Finset.expect_sub_distrib,Finset.mul_expect]
  refine Finset.expect_congr rfl fun e _ => ?_
  unfold F; ring
theorem chronological_edge_increment (v : Fin 3 → ℝ) (κ L R τ s : ℝ) (both : Bool)
    (h₀ : L ≤ 0) (h₁ : 0 ≤ R) (hs : s ∈ Icc L R)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2)) :
    let μ := startOneTripleMeasure v κ L R
    let X x := edgeReading v both s x-edgeReading v both 0 x
    (∫ x, X x ∂μ) = -κ*s*tripleDrift v ∧
    (∫ x, (X x)^2 ∂μ) ≤ 4*τ*κ*|s| *tripleDrift v := by
  intro μ X
  haveI : IsProbabilityMeasure μ := start_one_triple_probability _ _ _ _ (h₀.trans h₁) hκ hu
  have he : (∫ x, X x ∂μ) = -κ*s*tripleDrift v :=
    edge_reading_drift v κ L R s both h₀ h₁ hs hκ hu
  have hx : ClipBound univ X := (edge_reading_bound v both s).sub (edge_reading_bound v both 0)
  have hi := hx.all_integrable μ
  have hi₂ : Integrable (fun x => X x^2) μ := by
    simp only [sq]
    exact (hx.mul hx).all_integrable μ
  have hb (x : StartOneTriple) (r : ℝ) : |edgeReading v both r x| ≤ 2*τ := by
    unfold edgeReading
    refine (abs_add_le _ _).trans ?_
    split_ifs
    · exact (add_le_add (hv _) (hv _)).trans_eq (two_mul _).symm
    rw [abs_zero,add_zero]
    exact (hv _).trans (by linarith)
  have hh (x : StartOneTriple) : X x^2 ≤ (4*τ)*|X x| := by
    have h : |X x| ≤ 4*τ := (abs_sub _ _).trans (by linarith [hb x s,hb x 0])
    simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg (X x))
  refine ⟨he,(integral_mono hi₂ (hi.abs.const_mul _) hh).trans_eq ?_⟩
  rw [integral_const_mul]
  rcases le_total s 0 with h|h
  · have hsign : (fun x => |X x|) =ᵐ[μ] X :=
      (start_strict_gap_ae v κ L R).mono fun x hg => abs_of_nonneg
        (sub_nonneg.mpr (edge_reading_monotone v both x hg h))
    rw [integral_congr_ae hsign,he,abs_of_nonpos h]
    ring
  · have hsign : (fun x => |X x|) =ᵐ[μ] fun x => -X x :=
      (start_strict_gap_ae v κ L R).mono fun x hg => abs_of_nonpos
        (sub_nonpos.mpr (edge_reading_monotone v both x hg h))
    rw [integral_congr_ae hsign,integral_neg,he,abs_of_nonneg h]
    ring
end
end WindowMerge
