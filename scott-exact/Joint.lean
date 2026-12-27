module

public import Root

@[expose] public section

/-! Interface to Sections 4–7. A law on the final accepted set suffices,
since that set determines the root and both loads. -/
open Finset
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]

def discount (T : Family V) (w z : Finset V → ℝ) :=
  ∑ S ∈ T, ∑ U ∈ T, w S * z U * (1 - (if Disjoint S U then 0 else 1) / 128)

def MeanBound {r : ℕ} (C : Clock r) (R : ℝ → ℝ) (T : Family V)
    (w z : Finset V → ℝ) (π : Finset V → ℝ) : Prop :=
  ∃ μ : Finset V → ℝ, (∀ Q, 0 ≤ μ Q) ∧ (∑ Q ∈ (T.biUnion id).powerset, μ Q) = 1 ∧
    ∑ Q ∈ (T.biUnion id).powerset, μ Q *
      charge r T w z Q (π Q) (C.h (π Q)) (C.τ (π Q)) (R (π Q)) ≤ discount T w z

/-- Clock and price estimates still required. The mean bound need only
hold on the nontrivial branch and has no discount hypothesis. -/
def JointBound (r : ℕ) : Prop :=
  ∃ (C : Clock r) (R : ℝ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p)) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (T : Family X) (w z : Finset X → ℝ),
      (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) → (∀ S ∈ T, 0 ≤ z S) →
      1 < C.total T w ∅ 1 → ∀ π, C.Roots T w π → MeanBound C R T w z π

lemma cheap_empty {r : ℕ} (C : Clock r) (T : Family V) (w : Finset V → ℝ) :
    red r T w 1 (fun _ => 0) = C.total T w ∅ 1 := by
  rw [red,traceLoad,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S = ∅
  · simp [h,Clock.coeff,C.h1]
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    rw [prod_eq_zero hi (show (fun _ : V => (0:ℝ)) i = 0 by rfl)]
    simp [h]

omit [DecidableEq V] in
lemma at_one {r : ℕ} {T : Family V} (ht : ∀ S ∈ T, S.card < r)
    (z : Finset V → ℝ) (x : V → ℝ) : blu r T z 1 x = 0 := by
  rw [blu,traceLoad,sub_self]
  rw [sum_eq_zero,mul_zero]
  intro S hS
  rw [zero_pow (Nat.sub_pos_of_lt (ht S hS)).ne',mul_zero,mul_zero]

lemma good_outcome {ι : Type} (A : Finset ι) (μ g : ι → ℝ)
    (hn : ∀ i, 0 ≤ μ i) (ht : ∑ i ∈ A, μ i = 1)
    (h : ∑ i ∈ A, μ i * g i ≤ 1) : ∃ i ∈ A, g i ≤ 1 := by
  by_contra! he
  obtain ⟨i,hi,hm⟩ : ∃ i ∈ A, 0 < μ i := by
    by_contra! h'
    have hz := sum_nonpos h'
    linarith
  have hs : ∑ i ∈ A, μ i < ∑ i ∈ A, μ i * g i := by
    apply sum_lt_sum (fun i hi => le_mul_of_one_le_right (hn i) (he i hi).le)
    exact ⟨i,hi,lt_mul_of_one_lt_right hm (he i hi)⟩
  linarith

theorem weighted_of_joint {r : ℕ} (hr : 2 ≤ r) (h : JointBound r) : Weighted r := by
  obtain ⟨C,R,hR,price,bound⟩ := h
  intro X _ _ T w z ht hw hz hd
  by_cases heavy : 1 < C.total T w ∅ 1
  · choose π hπ using C.exists_root (by omega) hw heavy
    have roots : C.Roots T w π := hπ
    obtain ⟨μ,hn,hs,hb⟩ := bound X T w z ht hw hz heavy π roots
    obtain ⟨Q,_,hQ⟩ := good_outcome _ μ _ hn hs (hb.trans hd)
    have hp := (roots Q).1
    exact of_charge hr ht hw hz hp (C.above _ hp) (C.budget _ hp)
      (hR _ hp) (price _ hp) (roots.mass_one ht Q) hQ
  · exact ⟨fun _ => 0,1,fun _ => Or.inl rfl,by simp,
      (cheap_empty C T w).le.trans (le_of_not_gt heavy), (at_one ht z _).le.trans zero_le_one⟩

end TwoColours
