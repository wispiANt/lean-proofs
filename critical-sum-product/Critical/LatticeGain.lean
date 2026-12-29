module
public import Critical.LatticeCaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology EF Finset CrossMany
namespace Critical.Lattice
variable {r k t : ℕ} {p : Fin r → ℝ} {C : Table r k}
variable {a : ℕ → Caps r k} {l : ℕ → ℕ} {b : Caps r k}

def density (p : ℝ) : Entry → ℝ
  | .real c => φ (c/σ p)/σ p
  | _ => 0
def weight (p : Fin r → ℝ) (C : Table r k) (i : Fin r) (A : PointSet k) :=
  atomMass (1-p i) A*density (p i) (C i A)/row (p i) (C i)
def gain (p : Fin r → ℝ) (C : Table r k) (b : Caps r k) (i : Fin r) :=
  ∑ A, weight p C i A*(Edge.K (1-p i) (coord (C i A)/σ (p i))-b i A)

theorem atom_pos (hp : Parameters p) (i) (A : PointSet k) : 0 < atomMass (1-p i) A := by
  rw [atomMass,sub_sub_cancel]
  exact mul_pos (pow_pos (hp.omit i).1 _) (pow_pos (hp.valid i).1 _)

theorem row_pos (hp : Parameters p) (v : 0 < value p C) (i) : 0 < row (p i) (C i) := by
  refine lt_of_le_of_ne ?_ fun e => v.ne' (prod_eq_zero (mem_univ i) e.symm)
  rw [row_sum]
  apply sum_nonneg
  intro A _
  apply mul_nonneg (atom_pos hp i A).le
  cases C i A with
  | neg => exact le_rfl
  | pos => exact zero_le_one
  | real c => exact (Phi_mem _).1.le

theorem section_first (hp : Parameters p) (hl : Tendsto l atTop atTop)
    (ha : Aligned p C l a) (b : Caps r k) (i) (A : PointSet k) :
    First l (fun n => μ (1-p i) (sectionAt (l n) (a n i A-b i A) (C i A)))
      (probability (p i) (C i A))
      (density (p i) (C i A)*(Edge.K (1-p i) (coord (C i A)/σ (p i))-b i A)) := by
  have h := ha i A
  cases e : C i A with
  | neg => simp [First,sectionAt,density,probability,μ]
  | pos => simp [First,sectionAt,density,probability,mass_univ]
  | real c =>
    rw [e,coord] at h
    have j : Tendsto (fun n => ((a n i A-b i A:ℤ):ℝ)-Corr.base (1-p i) c (l n))
        atTop (𝓝 (-(b i A:ℝ))) := by
      have z := h.neg.sub_const (b i A:ℝ)
      rw [neg_zero,zero_sub] at z
      apply z.congr'
      filter_upwards with n
      rw [Int.cast_sub,Corr.base]; ring
    simpa only [sectionAt,density,probability,coord,normalMass,sigma_compl,← sub_eq_add_neg] using
      cap_first (hp.omit i) hl (fun n => a n i A-b i A) c _ j

theorem row_first (hp : Parameters p) (v : 0 < value p C) (hl : Tendsto l atTop atTop)
    (ha : Aligned p C l a) (b : Caps r k) (i) :
    First l (fun n => μ (p i) (build C (l n) (a n-b) i)) (row (p i) (C i))
      (gain p C b i*row (p i) (C i)) := by
  have d := tendsto_finsetSum univ (fun A _ =>
    (show Tendsto _ _ _ from section_first hp hl ha b i A).const_mul (atomMass (1-p i) A))
  have e : gain p C b i*row (p i) (C i) = ∑ A, atomMass (1-p i) A*
      (density (p i) (C i A)*(Edge.K (1-p i) (coord (C i A)/σ (p i))-b i A)) := by
    rw [gain,sum_mul]
    refine sum_congr rfl fun A _ => ?_
    have := row_pos hp v i
    unfold weight; field_simp
  unfold First
  rw [e]
  apply d.congr'
  filter_upwards with n
  rw [← mass_dual,mass_split (k := k),row_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [fiber_build,Pi.sub_apply,Pi.sub_apply]; ring

theorem log_first (hp : Parameters p) (v : 0 < value p C) (hl : Tendsto l atTop atTop)
    (ha : Aligned p C l a) (b : Caps r k) :
    First l (fun n => log (score p (build C (l n) (a n-b)))) (log (value p C))
      (∑ i, gain p C b i) := by
  have d (i) : First l (fun n => log (μ (p i) (build C (l n) (a n-b) i)))
      (log (row (p i) (C i))) (gain p C b i) := by
    have z := (row_pos hp v i).ne'
    have e := (row_first hp v hl ha b i).chain hl (hasDerivAt_log z)
    rwa [mul_assoc,mul_inv_cancel₀ z,mul_one] at e
  unfold First at *
  apply (tendsto_finsetSum univ fun i _ => d i).congr'
  filter_upwards [eventually_all.mpr (fun i => ((row_first hp v hl ha b i).limit hl).eventually
    (lt_mem_nhds (row_pos hp v i)))] with n hn
  rw [score,value,log_prod (fun i _ => (hn i).ne'),log_prod (fun i _ => (row_pos hp v i).ne'),
    ← sum_sub_distrib,mul_sum]

theorem improve (hp : Parameters p) (h : Feasible t C) (v : 0 < value p C)
    (hb : Allowed t C b) (g : 0 < ∑ i, gain p C b i) :
    ∃ n, ∃ U : Fin r → Family n, Cross t U ∧ value p C < score p U := by
  obtain ⟨l,a,hl,ha⟩ := aligned p C
  have d := log_first hp v hl ha b
  unfold First at d
  obtain ⟨n,e,z,u⟩ := ((build_cross hp h hl ha hb).and ((d.eventually (lt_mem_nhds g)).and
    (eventually_all.mpr (fun i => ((row_first hp v hl ha b i).limit hl).eventually
      (lt_mem_nhds (row_pos hp v i)))))).exists
  refine ⟨_,_,e,?_⟩
  exact (log_lt_log_iff v (prod_pos fun i _ => u i)).mp
    (sub_pos.mp (pos_of_mul_pos_right z (sqrt_nonneg _)))
end Critical.Lattice
