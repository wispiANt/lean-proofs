module
public import Critical.GridLimit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

variable {d N : ℕ} {P Q : Data r}

theorem approximant (hp : Parameters p) (h : Admissible p t P) (k : ℕ) (hn : 0 < N) :
    ∃ Y : Cells r k, Grid p N Y ∧ Ordered Y ∧ tests p t Y ∧ Y ≤ P k ∧
      loss p (P k) Y ≤ budget p k N := by
  obtain ⟨i,e⟩ := error_min hp k
  obtain ⟨X,a,b,u,l,v,z⟩ := trim_one hp h k i
  obtain ⟨Y,g,f,w,m,o⟩ := rounded_grid hp hn a u
  refine ⟨Y,g,o b,f,w.trans l,?_⟩
  have q : loss p (P k) X ≤ error p k := by
    unfold loss
    rw [sum_eq_single i]
    · exact (v i).trans e.le
    · intro j _ ne
      rw [z j ne,sub_self]
    simp
  rw [show loss p (P k) Y = loss p (P k) X + loss p X Y by
    unfold loss; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring]
  exact add_le_add q m

theorem cell_cost (hp : Parameters p) (a : Consistent p P) (b : Consistent p Q)
    (dk : d ≤ k) (l : Q k ≤ P k) (i) (A : PointSet d) :
    base p ^ d * (P d i A - Q d i A) ≤ loss p (P k) (Q k) := by
  have m := a.earlier hp b dk l
  have u (j) (B : PointSet d) := mul_nonneg (show 0 ≤ atomMass (1-p j) B from
    (wt_pos (hp.omit j) _ _).le) (sub_nonneg.mpr (m j B))
  have e (j) : avg (p j) (P k j) - avg (p j) (Q k j) =
      ∑ B, atomMass (1-p j) B*(P d j B-Q d j B) := by
    rw [← a.base k,← b.base k,a.base d,b.base d]
    simp only [avg,mul_sub,sum_sub_distrib]
  unfold loss
  simp_rw [e]
  exact (mul_le_mul_of_nonneg_right (base_atom hp i A) (sub_nonneg.mpr (m i A))).trans
    ((single_le_sum (fun B _ => u i B) (mem_univ A)).trans
      (single_le_sum (fun j _ => sum_nonneg (fun B _ => u j B)) (mem_univ i)))

def retained (p : Fin r → ℝ) (t d : ℕ) (ε η : ℝ) (X : Cells r k) :=
  Ordered X ∧ tests p t X ∧ Witness t (ε/2) (η/2) (fromLevel p X d)

def U (p : Fin r → ℝ) (t d k N : ℕ) (ε η : ℝ) :=
  best p N (retained (k := k) p t d ε η)

def margin (p : Fin r → ℝ) (d : ℕ) (ε η : ℝ) := (1/2:ℝ)*base p^d*min ε η

theorem detects (hp : Parameters p) (h : Admissible p t P) (w : Witness t ε η (P d))
    (hd : d ≤ k) (hn : 0 < N) (he : budget p k N < margin p d ε η) (ha : 0 < η) :
    root P ≤ U p t d k N ε η + budget p k N := by
  obtain ⟨Y,g,o,f,l,m⟩ := approximant hp h k hn
  have a : root P = objective p (P k) := prod_congr rfl fun i _ => h.law.base k i
  have b := (objective_loss hp (show P k ∈ Set.Icc 0 1 from ⟨h.cube.1 k,h.cube.2 k⟩) g.cube l).trans m
  rw [a]
  refine (sub_le_iff_le_add'.mp b).trans (add_le_add (best_bound p g ⟨o,f,?_⟩) le_rfl)
  obtain ⟨A,z,u⟩ := w
  refine ⟨A,z,fun i => ?_⟩
  have y : fromLevel p Y k ≤ P k := by rwa [at_level]
  have x := cell_cost hp h.law (from_consistent p Y) hd y i (A i)
  rw [at_level] at x
  have d' := (x.trans m).trans he.le
  have c := pow_pos (base_pos hp) d
  have v : P d i (A i) - fromLevel p Y d i (A i) ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ c
    unfold margin at d'
    linarith only [d',mul_le_mul_of_nonneg_left (min_le_left ε η) c.le]
  have j := h.law.earlier hp (from_consistent p Y) hd y i (A i)
  exact ⟨by linarith [(u i).1],by linarith [(u i).2]⟩
end Critical.Cert
