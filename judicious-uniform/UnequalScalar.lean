module

public import Combine

@[expose] public section

open Finset MeasureTheory TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours

theorem iid_gap {r : ℕ} (C : Clock r) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1)
    (flat : C.h c = C.h 0) (V : Type) [Fintype V] :
    ∀ᵐ t : V → ℝ ∂iid C.distribution.measure, ∀ i, t i ≤ 0 ∨ c ≤ t i := by
  have null : C.distribution.measure (Set.Ioc 0 c) = 0 := by
    rw [C.distribution.measure_Ioc,C.dist_eq hc,C.dist_eq (by simp : (0:ℝ) ∈ Set.Icc 0 1),
      flat,sub_self,ENNReal.ofReal_zero]
  have ok : ∀ᵐ v ∂C.distribution.measure, v ≤ 0 ∨ c ≤ v := by
    rw [ae_iff]
    refine measure_mono_null ?_ null
    intro v hv
    change ¬(v ≤ 0 ∨ c ≤ v) at hv
    exact ⟨lt_of_not_ge (not_or.mp hv).1,le_of_not_ge (not_or.mp hv).2⟩
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : V => C.distribution.measure) i).quasiMeasurePreserving.ae ok

def UnequalScalar (r : ℕ) (a b : ℝ) : Prop :=
  ∃ (C : Clock r) (D : Rates) (d : ℕ → ℕ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ D.H p ∧ a/b-(a/b-1)*y C a p ≤ D.H p ∧ 0 ≤ D.R p ∧
      (p < C.h p → Ceiling (r-1) (p/(1-p)) (1-C.τ p) (D.R p / C.τ p))) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, potential r b D.H p ≤ y C a p) ∧
    D.Smooth C b ∧ Limits C (D.cost C b) (D.late C b) d (2^r*a^r)

theorem intersections_of_scalar {r : ℕ} {a b : ℝ} (h : UnequalScalar r a b) :
    Intersections r a b := by
  obtain ⟨C,D,d,hp,hd,sm,lim⟩ := h
  refine ⟨C,D.H,D.R,D.z,hp,hd,?_⟩
  intro V _ _ T w ht hw _ large π hπ U hu
  have e : ∅ ∈ T ∧ 1 ≤ 2^r * w ∅ := by
    by_cases he : ∅ ∈ T
    · refine ⟨he,le_of_lt ?_⟩
      simpa [Clock.total,Clock.coeff,C.h1,he] using large
    · norm_num [Clock.total,he] at large
  let L := (T.biUnion id).toList
  let f := fun t => ∑ S ∈ T, account C T w π U L (D.cost C b) (D.late C b) S t
  let g := fun t => paddedTilt C D.R (multiplier r b D.H) T w π U L D.z t -
    potential r b D.H (π (forced π U L t ∅))
  have hb (S) (hs : S ∈ T) := account_bound hπ hw e.1 e.2 lim hs (ht S hs) (ht U hu) L
  have hi : Integrable f (iid C.distribution.measure) :=
    integrable_finsetSum _ (fun S hs => (hb S hs).1)
  have eq : f =ᵐ[iid C.distribution.measure] fun t => max (g t) (f t) := by
    filter_upwards [iid_gap C sm.gap.1 sm.gap.2 V] with t hgap
    exact (max_eq_right (sm.dominate lim.reg hπ hw (ht U hu) L t hgap)).symm
  refine ⟨_,hi.congr eq,fun t => le_max_left _ _,?_⟩
  rw [← integral_congr_ae eq]
  unfold f
  rw [integral_finsetSum _ (fun S hs => (hb S hs).1),sum_filter]
  exact sum_le_sum fun S hs => by simpa only [mul_comm (w S)] using (hb S hs).2

theorem of_unequal_scalar
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (unequal : ∀ r : ℕ, 4 ≤ r → ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      4/3 ≤ a/b → a/b ≤ 2 → UnequalScalar r a b) : Statement :=
  of_intersections equal fun r hr a b ha hb hab lo hi =>
    intersections_of_scalar (unequal r hr a b ha hb hab lo hi)

end AllColours
