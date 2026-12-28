module

public import BoundedRates

@[expose] public section

open Set Real Filter Topology TwoColours MeasureTheory
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

include P in
lemma potD_cont : ContinuousOn (potD r a b d) (Ioo 0 1) := by
  have hw := P.wc.mono Ioo_subset_Ico_self
  have h : ContinuousOn (fun v => (a/b-1)*(a^r/weight r a b d v)) (Ioo 0 1) :=
    continuousOn_const.mul (continuousOn_const.div hw (fun _ hv => (P.wpos hv).ne'))
  have h1 : ContinuousOn (raw r a b d) (Ioo 0 1) := continuousOn_const.sub h
  have h2 : ContinuousOn (rawD r a b d) (Ioo 0 1) := h.mul P.speed_cont
  unfold potD multiplier
  fun_prop

lemma dens_int (hp : p < 1) (j : ℕ) :
    IntegrableOn ((P.rates R).density P.clock b j) (Icc 0 p) := by
  let F := ordinary (r-1) j (potential r b P.H) (eta P.clock)
    (potD r a b d) (de (a := a) (w := w))
  have hs : Icc P.z p ⊆ Ioo 0 1 := fun _ hv => ⟨P.zp.trans_le hv.1,hv.2.trans_lt hp⟩
  have he := P.ec.mono (hs.trans Ioo_subset_Ico_self)
  have hi := (Large.prim_cont (r-1) j).comp_continuousOn he
  have hq : ∀ x ∈ Icc P.z p, (1-x)^2 ≠ 0 := fun _ hx => pow_ne_zero _ (sub_pos.mpr (hs hx).2).ne'
  have hd : ContinuousOn (de (a := a) (w := w)) (Icc P.z p) := by
    unfold de
    apply ContinuousOn.div _ _ hq
    · unfold slope ramp; fun_prop
    · fun_prop
  have hy := P.Y_cont.mono hs
  have hc : ContinuousOn F (Icc P.z p) := by
    have h1 : ContinuousOn (fun _ => (1:ℝ)) (Icc P.z p) := continuousOn_const
    have hm := ((P.potD_cont.mono hs).mul hi).add (hy.mul (((he.pow j).mul
      ((h1.sub he).pow (r-1-j-1))).mul hd))
    exact (show ContinuousOn (fun _ => (0:ℝ)) (Icc P.z p) from continuousOn_const).sup hm.neg
  have ha : IntegrableOn ((Ici P.z).indicator F) (Icc 0 p) := by
    rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    exact hc.integrableOn_Icc.mono_set (fun _ hx => ⟨hx.1,hx.2.2⟩)
  refine ha.congr ?_
  filter_upwards with v
  by_cases h : v < P.z
  · simp [Rates.density,ordinary,
      rates,dY,H,h,potential,multiplier]
  · rw [indicator_of_mem (show v ∈ Ici P.z from le_of_not_gt h)]
    simp only [F,ordinary,Rates.density,rates,dY,ite_eq_right h]

lemma extra_int (_hp : p < 1) (j : ℕ) :
    IntegrableOn ((P.rates R).extra P.clock b j p) (Icc 0 p) := by
  let D := P.rates R
  let k := r-1-j
  let S := {v | D.z j p ^ k < (1-ramp a w v)^k}
  have hs : MeasurableSet S :=
    measurableSet_lt measurable_const ((continuous_const.sub (hc (a := a) (w := w))).pow _).measurable
  let f := fun c v => D.weight P.clock b j p * ((1-ramp a w v)^(k-1)*slope a w v) * (1+c)
  have hf (c : ℝ) : IntegrableOn (f c) (Icc 0 p) :=
    (show Continuous (f c) by unfold f ramp slope; fun_prop).continuousOn.integrableOn_Icc
  have hi : IntegrableOn (S.piecewise (f (R p)) (f 0)) (Icc 0 p) :=
    Integrable.piecewise hs.nullMeasurableSet (Integrable.integrableOn (hf _)) (Integrable.integrableOn (hf _))
  refine hi.congr ?_
  filter_upwards with v
  rw [Set.piecewise]
  change (if D.z j p ^ k < (1-ramp a w v)^k then _ else _) =
    D.weight P.clock b j p * ((1-ramp a w v)^(k-1)*slope a w v) *
    (1+if D.z j p ^ k < (1-ramp a w v)^k then R p else 0)
  split <;> rfl

lemma surv (j : ℕ) (p : ℝ) : 1-P.clock.h p ≤ (P.rates R).z j p := by
  simp only [rates]
  split
  · apply sub_le_sub_left
    rcases le_total p a with h|h
    · exact ((P.left le_rfl).1.trans (P.left h).1.symm).le
    exact P.hm h
  exact le_rfl

theorem smooth : (P.rates R).Smooth P.clock b := by
  refine ⟨⟨Ioo_subset_Icc_self P.ap,(P.left le_rfl).1.trans (P.left P.ha.le).1.symm⟩,
    fun j _ p _ => P.surv R j p,fun j _ => P.boundary_anti R j,?_,
    fun v _ => (ramp_der a w v).hasDerivWithinAt,fun _ hv => P.Y_der hv,
    fun _ hv => (P.ed hv.2).hasDerivWithinAt,?_⟩
  · intro j _
    exact P.Y_cont.mul ((Large.prim_cont _ j).comp_continuousOn (P.ec.mono Ioo_subset_Ico_self))
  · intro j _ l p hl _ hp
    have sub : Icc l p ⊆ Icc 0 p := Icc_subset_Icc hl.le le_rfl
    exact ⟨(P.dens_int R hp j).mono_set sub,(P.extra_int R hp j).mono_set sub⟩

end AllColours.Bounded.Data
