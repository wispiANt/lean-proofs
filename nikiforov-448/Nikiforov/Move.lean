module

public import Nikiforov.Path

public section
open Filter Set Topology
namespace Nikiforov.Balanced

/-- A positive rightward variation throughout the open interval suffices.
The left endpoint only needs continuity. -/
theorem advance (f : ℝ → ℝ) (hf : Continuous f) {d : ℝ} (hd : 0 < d)
    (hl : ∀ s e, 0 < s → s < e → e ≤ d → ∃ u ∈ Icc s e, f s < f u) :
    f 0 < f d := by
  have h (s : ℝ) (hs : 0 < s) (h' : s < d) : f s < f d := by
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h'.le)
      hf.continuousOn
    have he : t = d := by
      by_contra hne
      obtain ⟨u,hu,hu'⟩ := hl t d (hs.trans_le ht.1) (lt_of_le_of_ne ht.2 hne) le_rfl
      exact hu'.not_ge (hm (show u ∈ Icc s d from ⟨ht.1.trans hu.1,hu.2⟩))
    subst t
    obtain ⟨u,hu,hf'⟩ := hl s d hs h' le_rfl
    exact hf'.trans_le (hm hu)
  have hm : 0 < d/2 := by linarith
  have hmd : d/2 < d := by linarith
  refine lt_of_le_of_lt ?_ (h _ hm hmd)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.continuousAt.continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hm).filter_mono nhdsWithin_le_nhds]
    with s hs h₂
  obtain ⟨t,h₁,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h₂.le) hf.continuousOn
  have he : t = d/2 := by
    by_contra hne
    obtain ⟨u,hu,hu'⟩ := hl t (d/2) (lt_of_lt_of_le hs h₁.1)
      (lt_of_le_of_ne h₁.2 hne) hmd.le
    exact hu'.not_ge (hmax ⟨h₁.1.trans hu.1,hu.2⟩)
  subst t
  exact hmax (left_mem_Icc.mpr h₂.le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (z : ι → ℝ) (a b : ι) (hz : ∀ i, 0 ≤ z i) {p : ℝ} (hp : 2 < p)
include hp hz

theorem local_move (hy : 0 < z b) (h : z b < z a) {d : ℝ} (hd : 0 < d) :
    ∃ t ∈ Icc (0:ℝ) d, value p z < value p (shift z a b t) := by
  have hder : HasDerivAt (fun t => lower p z (shift z a b t))
      (p*(z a-z b) * ∑ i, W z a b i * |lam z i|^(p-2)) 0 := by
    unfold lower
    have h₀ (i : ι) := (((form_deriv z a b hy h i).sub_const (lam z i)).const_mul
      (grad p (lam z i))).const_add (|lam z i|^p)
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h₀ i) using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold W weight grad
    have hx := sub_pos.mpr h
    field_simp
  have hpos := mul_pos (mul_pos (show 0 < p by linarith) (sub_pos.mpr h))
    (transfer z a b hz hy h hp)
  obtain ⟨t,ht,h₁,h₂⟩ := (hder.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos) |>.and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and ((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds))).exists
  rw [zero_add, smul_eq_mul, shift_zero] at ht
  have h₃ : 0 < t := h₁
  have he : lower p z z = value p z := by simp [lower,form_self,value]
  rw [he] at ht
  exact ⟨t,⟨h₃.le,h₂.le⟩,(sub_pos.mp (pos_of_mul_pos_right ht (inv_pos.mpr h₃).le)).trans_le
    (lower_le hp _ _)⟩

theorem move {d : ℝ} (hd : 0 < d) (hgap : z b + 2*d ≤ z a) :
    value p z < value p (shift z a b d) := by
  have hne : a ≠ b := by rintro rfl; linarith
  have hc : Continuous (shift z a b) := by
    apply continuous_pi
    intro i
    simp only [shift]
    split_ifs <;> fun_prop
  have h₀ := hz b
  conv_lhs => rw [← shift_zero z a b]
  apply advance (fun t => value p (shift z a b t)) ((value_cont hp).comp hc) hd
  intro s e hs hse he
  have hn (i : ι) : 0 ≤ shift z a b s i := by
    unfold shift
    split_ifs with hi hj
    · subst i; linarith
    · subst i; linarith
    exact hz i
  have hy : 0 < shift z a b s b := by simp only [shift,ite_eq_right hne.symm,ite_true]; linarith
  have h : shift z a b s b < shift z a b s a := by
    simp [shift,hne.symm]
    linarith
  obtain ⟨t,ht,hlt⟩ := local_move (shift z a b s) a b hn hp hy h (sub_pos.mpr hse)
  rw [shift_add] at hlt
  exact ⟨s+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,hlt⟩

end Nikiforov.Balanced
