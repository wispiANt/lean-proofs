module
public import Critical.Continuity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

theorem Support.pos (h : Support e p) (i) : 0 < p i := by
  by_cases u : i ∈ univ.map e
  · obtain ⟨j,_,rfl⟩ := mem_map.mp u
    exact (h.rows.valid j).1
  rw [h.off _ (mem_compl.mpr u)]
  exact zero_lt_one

theorem pair_slack (h : Support e p) (hs : 3 ≤ s) {i j} (ne : i ≠ j) : 1 < p i + p j := by
  by_cases u : i ∈ univ.map e
  · by_cases v : j ∈ univ.map e
    · obtain ⟨a,_,rfl⟩ := mem_map.mp u
      obtain ⟨b,_,rfl⟩ := mem_map.mp v
      have d : a ≠ b := fun f => ne (congrArg e f)
      have w := (One.rest_sum d (fun j => 1-(p ∘ e) j)).trans h.rows.critical
      have z := sum_pos (fun i _ => (h.rows.omit i).1) (One.rest_ne hs a b)
      simp only [Function.comp_apply] at w z
      linarith
    rw [h.off _ (mem_compl.mpr v)]
    linarith [h.pos i]
  rw [h.off _ (mem_compl.mpr u)]
  linarith [h.pos j]

def StrictPair (p : Fin r → ℝ) (x : ℝ) (i j : Fin r) :=
  (1-p i)*(1-p j)^(x-1) < (x-1)*(p i*p j)

theorem exponent (h : Support e p) (hs : 3 ≤ s) :
    ∃ x ∈ Set.Ioo (1:ℝ) 2, ∀ i j, i ≠ j → StrictPair p x i j := by
  have a (i j) : ∀ᶠ x in 𝓝 (2:ℝ), i ≠ j → StrictPair p x i j := by
    by_cases d : i = j
    · exact Eventually.of_forall fun _ u => (u d).elim
    have b : ContinuousAt (fun x : ℝ => (1-p i)*(1-p j)^(x-1)) 2 :=
      continuousAt_const.mul (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
        (Or.inr (by norm_num)))
    have c : ContinuousAt (fun x : ℝ => (x-1)*(p i*p j)) 2 := by fun_prop
    have w : StrictPair p 2 i j := by
      unfold StrictPair
      rw [show (2:ℝ)-1=1 by norm_num,rpow_one]; linarith [pair_slack h hs d]
    exact (b.eventually_lt c w).mono fun _ g _ => g
  have u : ∀ᶠ x in 𝓝 (2:ℝ), ∀ i j, i ≠ j → StrictPair p x i j :=
    eventually_all.mpr fun i => eventually_all.mpr (a i)
  have w : ∀ᶠ x in 𝓝[<] (2:ℝ), x ∈ Set.Ioo (1:ℝ) 2 := Ioo_mem_nhdsLT (by norm_num)
  exact (w.and (u.filter_mono nhdsWithin_le_nhds)).exists

theorem eventually_good (h : Support e p) (hs : 3 ≤ s) (l : Tendsto a atTop (𝓝 p))
    (v : ∀ n, Parameters (a n)) :
    ∃ x ∈ Set.Ioo (1:ℝ) 2, ∀ᶠ n in atTop, ∀ i j, i ≠ j → Good (1-a n i) (1-a n j) x := by
  obtain ⟨x,b,g⟩ := exponent h hs
  refine ⟨x,b,eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  by_cases d : i = j
  · exact Eventually.of_forall fun _ u => (u d).elim
  have f := tendsto_pi_nhds.mp l
  have w : ∀ᶠ n in atTop, StrictPair (a n) x i j :=
    ((tendsto_const_nhds.sub (f i)).mul
      ((tendsto_const_nhds.sub (f j)).rpow_const (Or.inr (sub_nonneg.mpr b.1.le)))).eventually_lt
        (tendsto_const_nhds.mul ((f i).mul (f j))) (g i j d)
  filter_upwards [w] with n hn _
  have q := ((v n).omit j).1
  have y := mul_le_mul_of_nonneg_right (show (1-a n i)*(1-a n j)^(x-1) ≤
    (x-1)*(a n i*a n j) from le_of_lt hn) (rpow_nonneg q.le (2-x))
  rw [mul_assoc (1-a n i),← rpow_add q,show x-1+(2-x)=1 by ring,rpow_one] at y
  unfold Good strength
  rw [sub_sub_cancel,sub_sub_cancel]
  linarith only [y]
end Critical.Face
