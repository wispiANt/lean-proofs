module
public import Critical.Phase
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

variable {d N : ℕ} {δ : ℝ}

def Certificate (p : Fin r → ℝ) (t d : ℕ) (ε η : ℝ) :=
  ∃ k N, d ≤ k ∧ 0 < N ∧ budget p k N < margin p d ε η ∧
    U p t d k N ε η + budget p k N < Mn p t d

theorem retained_bound (hp : Parameters p) (dk : d ≤ k) {u : ℝ} (hu : 0 ≤ u)
    (a : ∀ P, Admissible p t P → Witness t (ε/2) (η/2) (P d) → root P ≤ u) :
    U p t d k N ε η ≤ u := by
  unfold U
  rcases (best_spec p N (retained (k := k) p t d ε η)).1 with e|⟨X,⟨g,o,f,w⟩,e⟩
  · exact e.le.trans hu
  obtain ⟨P,h,y⟩ := approximate_level hp g.cube o f
  have b := actual_closure hp t h
  have l : P d = fromLevel p X d :=
    le_antisymm ((from_consistent p X).earlier hp b.law dk (by rw [at_level,y]))
      (b.law.earlier hp (from_consistent p X) dk (by rw [at_level,y]))
  have q : root P = objective p X := by
    rw [← y]
    exact prod_congr rfl fun i _ => b.law.base k i
  exact e.ge.trans (q.ge.trans (a P b (by rw [l]; exact w)))

theorem finite_certificate (hp : Parameters p) (he : 0 < ε) (ha : 0 < η) (hd : 0 < δ)
    (g : Rounding p ε η δ) : Phase p t d ↔ Certificate p t d ε η := by
  constructor
  · intro a
    obtain ⟨u,z,b,h⟩ := phase_gap hp a (half_pos he) (half_pos ha)
    have m : 0 < margin p d ε η := by unfold margin; have := base_pos hp; positivity
    have v := budget_limit hp
    obtain ⟨n,l,n',w,e⟩ := ((eventually_ge_atTop d).and ((eventually_gt_atTop 0).and
      ((v.eventually (gt_mem_nhds m)).and (v.eventually (gt_mem_nhds (sub_pos.mpr b)))))).exists
    refine ⟨n,n,l,n',w,?_⟩
    rw [phase_value hp a]
    exact (add_le_add (retained_bound hp l z h) le_rfl).trans_lt (by linarith)
  rintro ⟨k,N,l,n,w,e⟩ P h y
  by_contra b
  have f := detects hp h (maximizer_witness hp hd g h y b) l n w ha
  exact (f.trans_lt e).not_ge ((Mn_le_M hp t d).trans y.ge)

theorem certificate_complete (hp : Parameters p) (hr : 3 ≤ r) :
    ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ Rounding p ε η δ ∧
      (∀ t d, t ≤ d → (Phase p t d ↔ Certificate p t d ε η)) ∧
      ∀ t, (∀ P, Admissible p t P → root P = M p t → ∃ d, Binary P d) →
        ∃ d, t ≤ d ∧ Certificate p t d ε η ∧ Mn p t d = M p t := by
  obtain ⟨x,y,z,a,b,c,g⟩ := round_small hp hr
  refine ⟨x,y,z,a,b,c,g,fun _ _ _ => finite_certificate hp a b c g,fun t h => ?_⟩
  obtain ⟨d,l,u⟩ := uniform_phase hp a b c g h
  exact ⟨d,l,(finite_certificate hp a b c g).mp u,phase_value hp u⟩
end Critical.Cert
