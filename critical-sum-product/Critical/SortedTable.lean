module
public import Critical.SortGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem ordered_realization (hp : Parameters p) (k : ℕ) :
    ∃ X : Cells r k, X ∈ Set.Icc 0 1 ∧ tests p 1 X ∧ Ordered X ∧ objective p X = L p 1 k := by
  let S := (Set.Icc (0:Cells r k) 1 ∩ {X | tests p 1 X}) ∩ {X | L p 1 k ≤ objective p X}
  have c : IsCompact S := (isCompact_Icc.inter_right (tests_closed p 1 k)).inter_right
    (isClosed_le continuous_const (objective_cont p))
  obtain ⟨C,b,w⟩ := L_realized hp 1 k
  have y : probs p C ∈ S := ⟨⟨probs_cube p C,probs_tests hp b⟩,((objective_probs p C).trans w).ge⟩
  have l : Continuous (tablePot (k := k) (r := r)) := by unfold tablePot rowPot; fun_prop
  obtain ⟨X,⟨⟨u,h⟩,z⟩,q⟩ := c.exists_isMaxOn ⟨_,y⟩ l.continuousOn
  change L p 1 k ≤ objective p X at z
  refine ⟨X,u,h,⟨?_,?_⟩,le_antisymm (objective_le_L hp u h) z⟩
  · have a (m) (A : PointSet k) : ∃ B, A ⊆ B ∧ ∀ T, A ⊆ T → X m T ≤ X m B := by
      obtain ⟨B,t,g⟩ := exists_max_image (univ.filter fun T => A ⊆ T) (X m)
        ⟨A,by simp⟩
      exact ⟨B,(mem_filter.mp t).2,fun T v => g T (mem_filter.mpr ⟨mem_univ _,v⟩)⟩
    choose B d e using a
    let Y := fun m A => X m (B m A)
    have g : X ≤ Y := fun m A => e m A A (Subset.refl _)
    have f : Y ∈ S := by
      refine ⟨⟨⟨fun m A => u.1 m (B m A),fun m A => u.2 m (B m A)⟩,?_⟩,?_⟩
      · intro A t
        apply h (fun m => B m (A m))
        have v : univ.biUnion A ⊆ univ.biUnion (fun m => B m (A m)) := by
          intro x hx
          obtain ⟨m,l,p⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨m,l,d m _ p⟩
        exact lt_of_le_of_lt (Nat.sub_le_sub_left (card_le_card v) k) t
      exact z.trans (prod_le_prod₀ (fun m _ => sum_nonneg fun A _ =>
        mul_nonneg (wt_pos (hp.omit m) k A.card).le (u.1 m A))
        (fun m _ => mean_mono (hp.omit m) (g m)))
    have v (m) (A : PointSet k) : Y m A ≤ X m A := by
      by_contra! t
      apply (q f).not_gt
      have r (i T) (_ : T ∈ univ) : labelWeight T*X i T ≤ labelWeight T*Y i T :=
        mul_le_mul_of_nonneg_left (g i T) (label_pos T).le
      exact sum_lt_sum (fun i _ => sum_le_sum (r i))
        ⟨m,mem_univ _,sum_lt_sum (r m) ⟨A,mem_univ _,mul_lt_mul_of_pos_left t (label_pos A)⟩⟩
    exact fun m A T t => (e m A T t).trans (v m A)
  intro i A a ha b ab hb
  let Y := fun m => sortRow a b (X m)
  have f : Y ∈ S := by
    refine ⟨⟨cube_sort u a b,tests_sort h ab⟩,?_⟩
    change L p 1 k ≤ objective p Y
    simpa only [objective,Y,sort_mass] using z
  apply (sort_gain ab (X i)).2 _ A ⟨ha,hb⟩
  refine le_antisymm (sort_gain ab _).1 (le_of_not_gt fun t => (q f).not_gt ?_)
  exact sum_lt_sum (fun m _ => (sort_gain ab (X m)).1) ⟨i,mem_univ _,t⟩
end Critical.TwoRow
