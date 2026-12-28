module

public import Joined.Recover.Lemma102
public import Joined.Window.Diagonal

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The slow window choice after Lemma 10.2, made simultaneously for the
tail count and the diverging scaled relative width. -/
theorem exists_local_width_scale (s : Sequence) (hb : s.Base) (hd : DeviationRegime s) :
    ∃ ρ : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ LocalWidthScale s ρ := by
  let p (i : ℕ) := peakAtom (s.params i)
  let r (q : ℕ) : ℝ := 1/(16*((q : ℝ)+1))
  let f (q i : ℕ) := distantAtomMass (s.params i) (r q)/p i
  let z (q i : ℕ) := r q*(s.params i).ϑ*(s.params i).lam
  have hp (i : ℕ) : 0 < p i := peak_atom_positive _ (hb.1 i).1
  have hr (q : ℕ) : 0 < r q := by dsimp [r]; positivity
  have hr' (q : ℕ) : r q < 1/8 := by
    dsimp [r]
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hf₀ (q i : ℕ) : 0 ≤ f q i :=
    div_nonneg (Finset.sum_nonneg fun j _ => pure_atom_zero_or_pos _ _) (hp i).le
  have hMass (q : ℕ) := width_concentration s hb hd (r q) (hr q) (hr' q)
  have hf (q : ℕ) : Tendsto (f q) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hMass q (ε/2) (by positivity)] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hf₀ q i)]
    change |distantAtomMass (s.params i) (r q)| ≤ ε/2*|p i| at hi
    rw [abs_of_pos (hp i)] at hi
    have h := (div_le_iff₀ (hp i)).mpr
      (show distantAtomMass (s.params i) (r q) ≤ ε/2*p i by
        exact (le_abs_self _).trans hi)
    exact h.trans_lt (by linarith)
  obtain ⟨hLv,_,_⟩ := width_deviation_divergence s hb hd
  have hz (q : ℕ) : Tendsto (z q) atTop atTop := by
    simpa only [z,mul_left_comm,mul_assoc,mul_comm] using
      hLv.const_mul_atTop (hr q)
  let t (q i : ℕ) := f q i + 1/z q i
  have ht (q : ℕ) : Tendsto (t q) atTop (𝓝 0) := by
    have h := (hf q).add (tendsto_inv_atTop_zero.comp (hz q))
    simpa only [t,one_div,add_zero,Function.comp_apply] using h
  obtain ⟨Q,hQ,hdiag⟩ := exists_slow_diagonal t ht
  let ρ (i : ℕ) := r (Q i)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hQ
    have hc : Tendsto (fun _ : ℕ => (1/16 : ℝ)) atTop (𝓝 (1/16)) := tendsto_const_nhds
    have hh' : Tendsto (fun i => (1/16 : ℝ)*(1/((Q i : ℝ)+1))) atTop (𝓝 ((1/16 : ℝ)*0)) := hc.mul hh
    rw [mul_zero] at hh'
    convert hh' using 1
    ext i
    dsimp [ρ,r,Function.comp_def]
    field_simp [show ((Q i : ℝ)+1) ≠ 0 by positivity]
  have hzpos : ∀ᶠ i in atTop, 0 < z (Q i) i := by
    filter_upwards [hLv.eventually (eventually_ge_atTop 1)] with i hi
    change 0 < r (Q i)*(s.params i).ϑ*(s.params i).lam
    rw [mul_assoc,mul_comm (s.params i).ϑ]
    exact mul_pos (hr _) (lt_of_lt_of_le zero_lt_one hi)
  have hF : Tendsto (fun i => f (Q i) i) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiag
      (Eventually.of_forall fun i => hf₀ _ _) (hzpos.mono fun i hi =>
        show f (Q i) i ≤ f (Q i) i+1/z (Q i) i from le_add_of_nonneg_right (one_div_nonneg.mpr hi.le))
  have hInv : Tendsto (fun i => 1/z (Q i) i) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiag
      (hzpos.mono fun _ hi => by positivity)
      (Eventually.of_forall fun i => le_add_of_nonneg_left (hf₀ _ i))
  have hzQ : Tendsto (fun i => z (Q i) i) atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    have hh := hInv.eventually_lt_const (show 0 < 1/(max B 1) by positivity)
    filter_upwards [hh,hzpos] with i h₁ h₂
    have h' : max B 1 < z (Q i) i := by
      have hp : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      change 1/z (Q i) i < 1/max B 1 at h₁
      rwa [div_lt_div_iff₀ h₂ hp,one_mul,one_mul] at h₁
    exact (le_max_left _ _).trans h'.le
  refine ⟨ρ,fun i => hr _,hρ,hzQ,?_⟩
  intro ε hε
  filter_upwards [hF.eventually_lt_const hε] with i hi
  have hh := (div_lt_iff₀ (hp i)).mp hi
  have hmass : 0 ≤ distantAtomMass (s.params i) (ρ i) :=
    Finset.sum_nonneg fun j _ => pure_atom_zero_or_pos _ _
  rw [abs_of_nonneg hmass,abs_of_pos (hp i)]
  exact hh.le

end Window.Recover
