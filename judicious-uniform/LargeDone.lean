module

public import ClockRegular

@[expose] public section

open Set Real TwoColours MeasureTheory
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {a b L : ℝ}

-- As in Kernels.
lemma primitive_mono (n j : ℕ) : MonotoneOn (primitive n j) (Set.Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  refine intervalIntegral.integral_mono_interval le_rfl ha.1 hab ?_
    ((show Continuous (fun u : ℝ => u^j*(1-u)^(n-j-1)) by fun_prop).intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr (hx.2.trans hb.2)) _)

namespace Parameters
variable (P : Parameters r a b L)

lemma boundary_anti (j : ℕ) :
    AntitoneOn ((rates P.clock a b L).boundary P.clock b j) (Ico a 1) := by
  have he (v) (hv : v ∈ Ico a 1) : eta P.clock v ∈ Icc (0:ℝ) 1 := by
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨P.ha.trans_le hv.1,hv.2⟩
    have hm := (P.clock.hm (Ioo_subset_Icc_self hv') (by simp) hv.2.le).trans_eq P.clock.h1
    exact ⟨div_nonneg (sub_nonneg.mpr (P.clock.above _ hv')) (sub_pos.mpr hv.2).le,
      (div_le_one (sub_pos.mpr hv.2)).mpr (by linarith)⟩
  intro x hx y hy hxy
  have hs : Ico a 1 ⊆ Ico (0:ℝ) 1 := Ico_subset_Ico P.ha.le le_rfl
  have h2 := P.toSplit.Y_anti r (hs hx) (hs hy) hxy
  have h3 := primitive_mono (r-1) j (he y hy) (he x hx) (P.eta_anti (hs hx) (hs hy) hxy)
  have h4 : 0 ≤ primitive (r-1) j (eta P.clock y) := by
    simpa [primitive] using primitive_mono (r-1) j (by simp : (0:ℝ) ∈ Icc 0 1)
      (he y hy) (he y hy).1
  have h5 : 0 ≤ Y r a b x := by
    rw [P.toSplit.Y_eq _ hx.2]
    exact (one_div_pos.mpr (P.toSplit.den_pos r hx.2)).le
  exact mul_le_mul h2 h3 h4 h5

theorem smooth : (rates P.clock a b L).Smooth P.clock b := by
  refine ⟨?_,?_,fun j _ => P.boundary_anti j,?_,fun v _ => flatH_der _ _,
    fun v hv => (P.toSplit.Y_der r hv.2).hasDerivWithinAt,
    fun v hv => P.eta_der hv,?_⟩
  · exact ⟨⟨P.ha.le,P.toSplit.top.trans (by norm_num)⟩,(max_eq_left P.ae).trans (max_eq_left P.ep.le).symm⟩
  · intro j _ p _
    simp only [rates]
    split
    · exact sub_le_sub_left (le_max_left _ _) _
    · exact le_rfl
  · intro j _
    exact (P.Y_cont.mul ((prim_cont _ j).comp_continuousOn P.eta_cont)).mono Ioo_subset_Ico_self
  · intro j _ l p hl _ hp
    have sub : Icc l p ⊆ Icc 0 p := Icc_subset_Icc hl.le le_rfl
    exact ⟨(P.dens_int hp j).mono_set sub,(P.extra_int hp j).mono_set sub⟩

include P
theorem scalar : UnequalScalar r a b :=
  P.toSplit.scalar P.size P.sq rfl (fun _ _ => rfl) P.smooth P.mass
    (fun j _ _ hp => (P.dens_int hp.2 j).add (P.extra_int hp.2 j))

end Parameters

theorem clockInputs (hr : 1024 ≤ r) (s : Split a b) : ClockInputs r a b := by
  have he := sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  have hl : 32 ≤ √(r:ℝ) := by
    have hr' : (1024:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [sqrt_nonneg (r:ℝ)]
  let P : Parameters r a b √(r:ℝ) := ⟨s,hl,he⟩
  exact ⟨P.clock,rfl,fun _ _ => rfl,P.smooth,P.mass,
    fun j _ _ hp => (P.dens_int hp.2 j).add (P.extra_int hp.2 j)⟩

end AllColours.Large
namespace AllColours

theorem unequal_from_1024 {r : ℕ} (hr : 1024 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  obtain ⟨C,hc,hh,sm,hm,hint⟩ := Large.clockInputs hr s
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  have hr' : (1024:ℝ) ≤ r := by exact_mod_cast hr
  exact s.scalar (by nlinarith [Real.sqrt_nonneg (r:ℝ)]) he hc hh sm hm hint

theorem unequal_from_1296 {r : ℕ} (hr : 1296 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := unequal_from_1024 (by omega) s

theorem unequal_from_2116 {r : ℕ} (hr : 2116 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := unequal_from_1024 (by omega) s

theorem unequal_from_4900 {r : ℕ} (hr : 4900 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := unequal_from_1024 (by omega) s

theorem of_bounded
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 1024 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_unequal_scalar equal
  intro r hr a b ha hb hab lo hi
  have s : Large.Split a b := ⟨ha,hb,hab,lo,hi⟩
  rcases lt_or_ge r 1024 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_1024 h s

end AllColours
