module
public import Critical.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

variable {a x : ℝ} {N : ℕ}

def grid (a : ℝ) (N : ℕ) : Finset ℝ :=
  insert 0 ((Icc (-((N:ℤ)^2)) ((N:ℤ)^2)).image fun j : ℤ => normalMass a ((j:ℝ)/N))

def mesh (a : ℝ) (N : ℕ) := 1/((N:ℝ)*σ a*√(2*π)) + Φ (-(N:ℝ)/σ a)

theorem grid_mem (a : ℝ) (N : ℕ) {y : ℝ} (h : y ∈ grid a N) : y ∈ Set.Icc (0:ℝ) 1 := by
  rcases mem_insert.mp h with rfl|g
  · exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨_,_,rfl⟩ := mem_image.mp g
  exact Set.Ioo_subset_Icc_self (Phi_mem _)

theorem normal_step (ha : a ∈ Set.Ioo (0:ℝ) 1) (hn : 0 < N) (j : ℤ) :
    normalMass a (((j+1:ℤ):ℝ)/N)-normalMass a ((j:ℝ)/N) ≤ 1/((N:ℝ)*σ a*√(2*π)) := by
  have s := sigma_pos ha
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have u : (j:ℝ)/N/σ a < ((j+1:ℤ):ℝ)/N/σ a :=
    div_lt_div_of_pos_right (div_lt_div_of_pos_right (by push_cast; linarith) n) s
  obtain ⟨z,_,g⟩ := exists_hasDerivAt_eq_slope Φ φ u Phi_cont.continuousOn (fun t _ => Phi_deriv t)
  have h := (div_le_iff₀ (sub_pos.mpr u)).mp (g.ge.trans (phi_max z))
  refine h.trans_eq ?_
  rw [phi_formula]
  push_cast
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero,mul_one]
  field_simp
  ring

theorem grid_close (ha : a ∈ Set.Ioo (0:ℝ) 1) (hn : 0 < N) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ y ∈ grid a N, y ≤ x ∧ x-y ≤ mesh a N := by
  have s := sigma_pos ha
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have z : 0 ≤ 1/((N:ℝ)*σ a*√(2*π)) := by positivity
  let f := fun j : ℤ => normalMass a ((j:ℝ)/N)
  let D := (N:ℤ)^2
  have l : f (-D) = Φ (-(N:ℝ)/σ a) := by
    unfold f D normalMass
    push_cast
    congr 2
    field_simp
  by_cases e : f (-D) ≤ x
  · have u : -D ≤ D := neg_le_self (sq_nonneg _)
    obtain ⟨j,h,b⟩ := exists_max_image ((Icc (-D) D).filter fun j => f j ≤ x) id
      ⟨-D,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,u⟩,e⟩⟩
    obtain ⟨d,m⟩ := mem_filter.mp h
    refine ⟨f j,mem_insert_of_mem (mem_image.mpr ⟨j,d,rfl⟩),m,?_⟩
    unfold mesh
    rcases (mem_Icc.mp d).2.eq_or_lt with rfl|v
    · have g : f D = Φ ((N:ℝ)/σ a) := by
        unfold f D normalMass
        push_cast
        congr 2
        field_simp
      rw [g,neg_div]
      linarith [Phi_symm ((N:ℝ)/σ a),hx.2]
    have q : x < f (j+1) := by
      by_contra! q
      have b' : j+1 ≤ j := b _ (mem_filter.mpr ⟨mem_Icc.mpr (by have := mem_Icc.mp d; omega),q⟩)
      omega
    exact (sub_le_sub q.le (le_refl (f j))).trans ((normal_step ha hn j).trans
      (le_add_of_nonneg_right (Phi_mem _).1.le))
  exact ⟨0,mem_insert_self _ _,hx.1,by unfold mesh; linarith⟩
end Critical.Cert
