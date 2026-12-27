module

public import SixGlue
public import SixBudget
public import Growth

@[expose] public section

open Set
noncomputable section
namespace TwoColours.Six

def growth (v h d : ℝ) := 6-v*dt v/tau v-5*v*d/h

def Regular (v h d : ℝ) : Prop :=
  v ≤ h ∧ 0 < d ∧ d*(1-v) ≤ 1-h ∧ 0 < growth v h d

/-- Pass local affine checks to the full rank-six clock while preserving
an arbitrary pointwise predicate, for example a table of price bounds. -/
theorem assemble {P : ℝ → ℝ → ℝ → ℝ → Prop} {h0 : ℝ} (hz : 0 < h0)
    (hs : Segment (fun v h d R => 0 < v → Regular v h d ∧ P v h d R) 0 1 h0 1) :
    ∃ (D : ClockData 6) (R : ℝ → ℝ), D.τ = tau ∧ ∀ v ∈ Ioo (0:ℝ) 1,
      D.m v = growth v (D.h v) (D.dh v) ∧ P v (D.h v) (D.dh v) (R v) := by
  obtain ⟨h,d,R,hc,ha,hb,hd⟩ := hs
  have localData (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :=
    (hd v (Ioo_subset_Ico_self hv)).2 hv.1
  have slope (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) := (hd v (Ioo_subset_Ico_self hv)).1
  refine ⟨{
    h := h
    τ := tau
    dh := d
    m := fun v => growth v (h v) (d v)
    hc := hc
    tc := tau_cont
    h0 := hz.trans_eq ha.symm
    h1 := hb
    budget := fun _ hv => tau_mem hv
    slope := slope
    speed := fun _ hv => (localData _ hv).1.2.1
    growth := fun _ hv => (localData _ hv).1.2.2.2
    above := fun _ hv => (localData _ hv).1.1
    upper := fun _ hv => (localData _ hv).1.2.2.1
    beta := ?_ },R,rfl,fun v hv => ⟨rfl,(localData v hv).2⟩⟩
  intro v hv
  have hv0 := hv.1
  have ht := (tau_mem (Ioo_subset_Ico_self hv)).1
  have hh := hv0.trans_le (localData v hv).1.1
  apply ClockData.growth_formula (r := 6) (by decide) (P := -(v*dt v/tau v))
    hv0 hh (slope v hv)
  · refine (tau_deriv hv).congr_deriv ?_
    field_simp
  · norm_num [growth,sub_eq_add_neg]

end TwoColours.Six
