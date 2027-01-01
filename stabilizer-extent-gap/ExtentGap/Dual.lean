module
public import ExtentGap.Overlap
public import Mathlib.Analysis.LocallyConvex.HahnBanach

noncomputable section
@[expose] public section
open Classical
namespace ExtentGap
variable {α : Type} {op : α → α → α}

def atomic (op : α → α → α) (v : α → ℂ) := sInf (costs op v)

theorem atomic_le {v : α → ℂ} {r : ℝ} (hr : r ∈ costs op v) : atomic op v ≤ r :=
  csInf_le ⟨0, fun _ => cost_nonneg⟩ hr

theorem cost_add {v w : α → ℂ} {r t : ℝ} (hr : r ∈ costs op v) (ht : t ∈ costs op w) :
    r + t ∈ costs op (v + w) := by
  obtain ⟨k,s,c,hs,he,rfl⟩ := hr
  obtain ⟨l,u,d,hu,hf,rfl⟩ := ht
  refine ⟨k+l, Fin.append s u, Fin.append c d, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa using hs i
    | right i => simpa using hu i
  · intro p
    simp [Fin.sum_univ_add, he p, hf p]
  · simp [Fin.sum_univ_add]

theorem cost_scale {v : α → ℂ} {r : ℝ} (hr : r ∈ costs op v) (z : ℂ) :
    ‖z‖ * r ∈ costs op (z • v) := by
  obtain ⟨k,s,c,hs,he,rfl⟩ := hr
  refine ⟨k,s,fun i => z * c i,hs,?_,?_⟩
  · intro p
    simp only [Pi.smul_apply, smul_eq_mul, he p, Finset.mul_sum, mul_assoc]
  · simp [Finset.mul_sum]

variable [Fintype α] (hop : ∀ x, op (op x x) x = x)
include hop

theorem atomic_nonneg (v : α → ℂ) : 0 ≤ atomic op v :=
  le_csInf (costs_nonempty hop v) fun _ => cost_nonneg

theorem atomic_zero : atomic op 0 = 0 := by
  refine le_antisymm (atomic_le ?_) (atomic_nonneg hop _)
  exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, by simp⟩

theorem atomic_add (v w : α → ℂ) : atomic op (v + w) ≤ atomic op v + atomic op w := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (costs_nonempty hop v)
  intro r hr
  rw [sub_le_iff_le_add, add_comm r, ← sub_le_iff_le_add]
  exact le_csInf (costs_nonempty hop w) fun _ ht =>
    sub_le_iff_le_add.mpr ((atomic_le (cost_add hr ht)).trans_eq (by rw [add_comm]))

theorem atomic_scale (z : ℂ) (v : α → ℂ) : atomic op (z • v) ≤ ‖z‖ * atomic op v := by
  by_cases hz : z = 0
  · simp [hz, atomic_zero hop]
  rw [← div_le_iff₀' (norm_pos_iff.mpr hz)]
  exact le_csInf (costs_nonempty hop v) fun _ hr =>
    (div_le_iff₀' (norm_pos_iff.mpr hz)).mpr (atomic_le (cost_scale hr z))

def atomicSeminorm (hop' : ∀ x, op (op x x) x = x) : Seminorm ℂ (α → ℂ) :=
  Seminorm.ofSMulLE (atomic op) (atomic_zero hop') (atomic_add hop') (atomic_scale hop')

theorem norming (v : α → ℂ) :
    ∃ g : Module.Dual ℂ (α → ℂ), g v = (atomic op v : ℂ) ∧
      ∀ s, Stabilizer op s → ‖g s‖ ≤ 1 := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv, atomic_zero hop], by simp⟩
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ _ v hv
  let p := atomicSeminorm hop
  let f := (p v : ℂ) • e.symm.toLinearMap
  have hf (t : ℂ) : f (e t) = (p v : ℂ) * t := by simp [f]
  have he (t : ℂ) : (e t).val = t • v := rfl
  have h : ∀ x, ‖f x‖ ≤ p x.val := by
    intro x
    obtain ⟨t,rfl⟩ := e.surjective x
    rw [hf, he, show p (t • v) = ‖t‖ * p v from p.smul' t v, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (apply_nonneg p _), mul_comm]
  obtain ⟨g,hg,hle⟩ := Module.Dual.exists_extension_of_le_seminorm _ f (p := p) h
  refine ⟨g, ?_, fun s hs => (hle s).trans (atomic_le (unit_cost hs))⟩
  change g v = (p v : ℂ)
  simpa only [he, one_smul, hf, mul_one] using hg (e 1)

end ExtentGap
