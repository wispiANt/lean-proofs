module

public import DisjointCost

@[expose] public section

open MeasureTheory Finset TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours

def potential (r : ℕ) (b : ℝ) (H : ℝ → ℝ) (p : ℝ) := multiplier r b H p * (2^r*(1-p)^r)

def Intersections (r : ℕ) (a b : ℝ) : Prop :=
  ∃ (C : Clock r) (H R : ℝ → ℝ) (z : ℕ → ℝ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H p ∧ a/b-(a/b-1)*y C a p ≤ H p ∧ 0 ≤ R p ∧
      (p < C.h p → Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p / C.τ p))) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, potential r b H p ≤ y C a p) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (W : Finset V → ℝ),
      (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ W S) →
      (∑ S ∈ T, W S = 1/(2^r*a^r)) →
      1 < C.total T W ∅ 1 → ∀ π, C.Roots T W π → ∀ U ∈ T,
      ∃ G : (V → ℝ) → ℝ, Integrable G (iid C.distribution.measure) ∧
        (∀ σ, paddedTilt C R (multiplier r b H) T W π U (T.biUnion id).toList z σ -
          potential r b H (π (forced π U (T.biUnion id).toList σ ∅)) ≤ G σ) ∧
        (∫ σ, G σ ∂iid C.distribution.measure) ≤
          ∑ S ∈ T with ¬ Disjoint S U, (2^r*a^r)*W S

theorem bills {r : ℕ} {a b : ℝ} (ha : 0 < a) (h : Intersections r a b) :
    BillBound r a b := by
  obtain ⟨C,H,R,z,hp,hd,law⟩ := h
  refine ⟨C,H,R,z,hp,?_⟩
  intro V _ _ T W ht hw total large π roots U hu
  obtain ⟨G,hg,hc,he⟩ := law V T W ht hw total large π roots U hu
  let L := (T.biUnion id).toList
  let F := fun σ => potential r b H (π (forced π U L σ ∅))
  have hf : Integrable F (iid C.distribution.measure) :=
    integrable_outcome _ π (L.filter fun i => decide (i ∉ U)) (fun Q => potential r b H (π Q))
  refine ⟨fun σ => G σ + F σ,hg.add hf,fun σ => sub_le_iff_le_add.mp (hc σ),?_⟩
  rw [integral_add hg hf]
  have pay := disjoint_cost roots hw ht ha _ hd U L (fun S hS i hi =>
    mem_toList.mpr (mem_biUnion.mpr ⟨S,hS,hi⟩))
  refine (add_le_add he pay).trans (le_of_eq ?_)
  rw [add_comm,sum_filter_add_sum_filter_not,← mul_sum,total]
  field_simp

theorem of_intersections
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (unequal : ∀ r : ℕ, 4 ≤ r → ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      4/3 ≤ a/b → a/b ≤ 2 → Intersections r a b) : Statement :=
  of_bills equal fun r hr a b ha hb hs hl hu =>
    bills ha (unequal r hr a b ha hb hs hl hu)

end AllColours
