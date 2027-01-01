module
public import ExtentGap.Transfer

noncomputable section
@[expose] public section
open Classical Finset Topology
namespace ExtentGap
variable {α : Type} [Fintype α] {op : α → α → α}

theorem extent_continuous (hop : ∀ x, op (op x x) x = x) : Continuous (extent op) := by
  suffices Continuous (atomicSeminorm hop) from this.pow 2
  apply Seminorm.continuous (r := 1)
  have hc : Continuous fun v : α → ℂ => ∑ x, ‖v x‖ :=
    continuous_finsetSum _ fun x _ => (continuous_apply x).norm
  refine Filter.mem_of_superset ((isOpen_lt hc (continuous_const (y := (1:ℝ)))).mem_nhds
    (x := 0) (by simp)) ?_
  intro v hv
  rw [Seminorm.mem_ball_zero]
  apply lt_of_le_of_lt _ hv
  change atomic op v ≤ _
  apply atomic_le
  let e := (Fintype.equivFin α).symm
  refine ⟨_, fun i => basisState (e i), fun i => v (e i),
    fun _ => basis_stabilizer hop _, ?_, (Equiv.sum_comp e (fun x => ‖v x‖)).symm⟩
  intro p
  rw [Equiv.sum_comp e (fun x => v x * basisState x p)]
  simp [basisState]

def units (n : ℕ) := {v : Bits n → ℂ | pairing v v = 1}

theorem compact_units (n : ℕ) : IsCompact (units n) := by
  have hc : Continuous fun v : Bits n → ℂ => pairing v v :=
    continuous_finsetSum _ fun x _ => (continuous_apply x).star.mul (continuous_apply x)
  apply (isCompact_closedBall (0 : Bits n → ℂ) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  have h := (single_le_sum (f := fun i => ‖v i‖^2) (fun i _ => sq_nonneg _) (mem_univ x)).trans_eq
    (unit_sq (v := v) hv)
  exact le_of_sq_le_sq (by simpa using h) zero_le_one

theorem compact_ratios (m n : ℕ) : IsCompact (ratios m n) := by
  let f := fun p : (Bits m → ℂ) × (Bits n → ℂ) => ratio p.1 p.2
  have he : ratios m n = f '' (units m ×ˢ units n) := by
    ext r
    exact ⟨fun ⟨u,v,hu,hv,h⟩ => ⟨(u,v),⟨hu,hv⟩,h.symm⟩,
      fun ⟨p,hp,h⟩ => ⟨p.1,p.2,hp.1,hp.2,h.symm⟩⟩
  rw [he]
  apply ((compact_units m).prod (compact_units n)).image_of_continuousOn
  have ht : Continuous (fun p : (Bits m → ℂ) × (Bits n → ℂ) => tensor p.1 p.2) :=
    continuous_pi fun x => ((continuous_apply x.1).comp continuous_fst).mul
      ((continuous_apply x.2).comp continuous_snd)
  apply ContinuousOn.div (((extent_continuous bits_op).comp continuous_fst).mul
    ((extent_continuous bits_op).comp continuous_snd)).continuousOn
    ((extent_continuous pair_op).comp ht).continuousOn
  intro p hp
  have h : pairing (tensor p.1 p.2) (tensor p.1 p.2) = 1 := by
    rw [tensor_pairing, show pairing p.1 p.1 = 1 from hp.1,
      show pairing p.2 p.2 = 1 from hp.2, mul_one]
  exact (zero_lt_one.trans_le (unit_extent pair_op h)).ne'

theorem attained (n : ℕ) : gap n ∈ ratios n n :=
  (compact_ratios n n).sSup_mem ⟨1,one_mem _ _⟩

end ExtentGap
