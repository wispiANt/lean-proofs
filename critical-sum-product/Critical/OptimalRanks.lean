module
public import Critical.SumError
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF CrossMany Real Filter Topology Finset
namespace Critical.Corr
variable {r n t : ℕ} {p c u : Fin r → ℝ} {a : ℝ}

def actual (p : Fin r → ℝ) (U : Fin r → Family n) :=
  ranks p (fun i => μ (p i) (U i)) n

theorem feasible (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n)
    {U : Fin r → Family n} (h : Cross t U) (e : score p U = Mn p t n) :
    (∀ i, actual p U i ∈ Set.Icc (0:ℝ) n) ∧ 0 ≤ slack t n (actual p U) ∧
      Finite.H p n (actual p U) = Mn p t n := by
  let D := fun i => dual (U i)
  let V := fun i => down (D i)
  let W := fun i => dual (V i)
  have pos := (profile_of_cross hp ht hn h (e.symm ▸ Finite.Mn_pos hp hn)).interior
  have b : UnionBound (n-t) V := ((cross_iff hn U).mp h).downward
  have w : Cross t W := (cross_iff hn W).mpr (by simpa only [W,dual_dual] using b)
  have ne (i) : (D i).Nonempty := by
    by_contra g
    have j : μ (1-p i) (D i) = μ (p i) (U i) := mass_dual _ _
    rw [not_nonempty_iff_eq_empty.mp g] at j
    exact (pos i).1.ne (by simpa [μ] using j)
  have l (i) : μ (p i) (U i) ≤ μ (p i) (W i) := by
    rw [← mass_dual,← mass_dual (p i) (W i)]
    simp only [W,dual_dual]
    exact mass_mono (hp.omit i) (down_contains _)
  have eq (i) : μ (1-p i) (V i) = μ (p i) (U i) := by
    have d := log_le_log (prod_pos (s := univ) fun j _ => (pos j).1.trans_le (l j))
      ((score_le_Mn hp w).trans e.ge)
    unfold score at d
    rw [log_prod (fun j _ => ((pos j).1.trans_le (l j)).ne'),
      log_prod (fun j _ => (pos j).1.ne')] at d
    have q : μ (p i) (U i) = μ (p i) (W i) := by
      by_contra g
      exact d.not_gt (sum_lt_sum (fun j _ => log_le_log (pos j).1 (l j))
        ⟨i,mem_univ _,log_lt_log (pos i).1 ((l i).lt_of_ne g)⟩)
    simpa only [W,dual_dual] using (mass_dual (p i) (W i)).trans q.symm
  have spec (i) := rank_spec n (hp.omit i) (mass_mem (hp.omit i) (V i))
  simp_rw [eq] at spec
  refine ⟨fun i => ⟨?_,(spec i).1.2⟩,?_,?_⟩
  · obtain ⟨X,hX⟩ := ne i
    have s : ball univ 0 ⊆ V i := by
      intro Y hY
      have f : Y = ∅ := by simpa using hY
      exact down_closed _ _ (down_contains _ hX) _ (by simp [f])
    have z := (rank_strict n (hp.omit i)).monotoneOn (mass_mem (hp.omit i) _)
      (mass_mem (hp.omit i) _) (mass_mono (hp.omit i) s)
    rw [mass_ball (hp.omit i) (Nat.zero_le _),Nat.cast_zero,rank_F (hp.omit i)
      ⟨by norm_num,Nat.cast_nonneg _⟩,eq] at z
    exact z
  · have z := (rank_bound hp.rows ht hn _ hp.omit hp.critical V
      (fun i => (ne i).mono (down_contains _)) b).1
    simp_rw [eq,Nat.cast_sub hn] at z
    exact sub_nonneg.mpr z
  · exact (prod_congr rfl fun i _ => (spec i).2).trans e
end Critical.Corr
