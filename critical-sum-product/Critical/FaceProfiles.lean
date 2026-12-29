module
public import Critical.SortedTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

open Critical.Cert

theorem boolean_table (hp : Parameters p) {d : ℕ} (h : Phase p 1 d) (k : ℕ) :
    L p 1 k = M p 1 ↔ Mn p 1 k = M p 1 := by
  constructor
  · intro w
    obtain ⟨X,u,b,o,y⟩ := ordered_realization hp k
    let Y : Cells r (k+d) := fun i A => X i (front d A)
    have g : Ordered Y := by
      refine ⟨?_,fun i A a l b v t => front_move o i A a b l v t⟩
      intro i A B l
      apply o.1
      intro m hm
      exact mem_filter.mpr ⟨mem_univ _,l (mem_filter.mp hm).2⟩
    have j : tests p 1 Y := by
      have r := probs_tests hp (ignore_feasible (tests_table hp u b) d)
      have e : probs p (ignoreTail d (toTable p X)) = Y := by
        funext i A
        exact congrFun (congrFun (probs_table hp u) i) (front d A)
      rwa [e] at r
    have c : Y ∈ Set.Icc 0 1 := ⟨fun i A => u.1 i (front d A),fun i A => u.2 i (front d A)⟩
    obtain ⟨P,a,e⟩ := approximate_level hp c g j
    have z := actual_closure hp 1 a
    have f : P k = X := by
      funext i A
      rw [z.law.cond d,e]
      simp only [Y,front_glue]
      exact mean_const _ _
    have m : root P = M p 1 := by
      rw [← w,← y,← f]
      exact prod_congr rfl fun i _ => z.law.base k i
    have r := binary_mono hp z (Nat.le_add_left d k) (h P z m)
    apply (finite_iff hp 1 k).mpr
    refine ⟨P,z,?_,m⟩
    intro i A
    simpa only [e,Y,front_glue,f] using r i (glue A ∅)
  intro w
  obtain ⟨P,b,v,m⟩ := (finite_iff hp 1 k).mp w
  have g : tests p 1 (P k) := by
    intro A l
    by_cases y : ∃ i, P k i (A i) = 0
    · obtain ⟨i,e⟩ := y
      exact cone_zero (i := i) e _
    push Not at y
    exact (no_cover hp b A l (fun i => (v i _).resolve_left (y i))).elim
  refine le_antisymm (L_le_M hp _ _) ?_
  rw [← m]
  exact le_trans (show root P ≤ objective p (P k) from
    (prod_congr rfl (fun i _ => b.law.base k i)).le)
    (objective_le_L hp ⟨b.cube.1 k,b.cube.2 k⟩ g)

theorem face_profiles (hr : 3 ≤ r) (ha : 0 < α) (a : α ≤ 1/2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Phase p 1 (depth (1-p i) ε) ∧ ∀ k, L p 1 k = M p 1 ↔
        ∃ s ≤ k, ∃ D : Family s, Winner p i j D := by
  filter_upwards [resolve hr ha a] with ε h
  intro p i j hp ne e hx
  have R := h hp ne e hx
  refine ⟨R.phase hp,fun k => (boolean_table hp (R.phase hp) k).trans ?_⟩
  constructor
  · intro m
    obtain ⟨F,c,u⟩ := Mn_realized hp 1 k
    have y : Optimal p (fun i => dual (F i)) := by
      refine ⟨by simpa using c,?_⟩
      simpa only [Face.weight,← mass_dual (p _),dual_dual,CrossMany.score] using u.trans m
    obtain ⟨s,f,U,w,_⟩ := y.classify hp ne R
    exact ⟨s,by simpa using Fintype.card_le_of_injective f f.injective,U,w⟩
  rintro ⟨s,l,D,w⟩
  exact le_antisymm (Mn_le_M hp 1 k) (w.2.ge.trans
    ((score_le_Mn hp (One.paired_cross ne w.1)).trans (Mn_mono hp 1 l)))
end Critical.TwoRow
