module

public import Chord.PoissonEnvelope

@[expose] public section

/-! Compare a fractional Poisson chord with the benchmark.
At equality, both of its ranks must attain the benchmark. -/

open Set

namespace Chord

theorem poissonStar_lt_benchmark_of_fractional {k : ℕ} {b x c l : ℝ}
    (hc : 1 < c) (hl : 0 < l) (hkb : (k : ℝ) < b) (hx : x = c*(b+l)) :
    poissonStar k (x-b) < Vinf c l := by
  obtain ⟨j,hjk,he⟩ := exists_poissonStar_rank k (x-b)
  rw [he]
  have hc₀ := zero_lt_one.trans hc
  have hjb : (j : ℝ) < b := (Nat.cast_le.mpr hjk).trans_lt hkb
  have hgap := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hjb)
  have hh : c*((j : ℝ)+l) < (j : ℝ)+(x-b) := by rw [hx]; nlinarith only [hgap]
  have hcj : 0 ≤ c*((j : ℝ)+l) := by positivity
  exact (poisCDF_strictAntiOn j (mem_Ici.mpr hcj) (mem_Ici.mpr (hcj.trans hh.le)) hh).trans_le
    (le_ciSup (poisson_benchmark_bddAbove hc₀ hl) j)

theorem poissonChordLevel_le_benchmark {k : ℕ} {f x c l : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hf : f ∈ Ioo 0 1) (hx : x = c*((k : ℝ)+f+l)) :
    let p := poissonChordLevel k (Ioo_subset_Ico_self hf) x
    p ≤ Vinf c l ∧ (p = Vinf c l →
      poisQuantile k p = c*((k : ℝ)+l) ∧
      poisQuantile (k+1) p = c*((k : ℝ)+1+l)) := by
  let p := poissonChordLevel k (Ioo_subset_Ico_self hf) x
  let a := c*((k : ℝ)+l)
  let b := c*((k : ℝ)+1+l)
  let u := poisQuantile k p
  let v := poisQuantile (k+1) p
  have hc₀ := zero_lt_one.trans_le hc
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hx₀ : 0 < x := hx.symm ▸ mul_pos hc₀ (by linarith only [Nat.cast_nonneg (α := ℝ) k,hf.1,hl])
  obtain ⟨hp,hX⟩ := poissonChordLevel_spec (k := k) (Ioo_subset_Ico_self hf) hx₀
  have hE : (1-f)*u+f*v = x := hX
  have hE' : (1-f)*a+f*b = x := by unfold a b; rw [hx]; ring
  have hu := poisQuantile_spec k hp
  have hv := poisQuantile_spec (k+1) hp
  have hVa : poisCDF k a ≤ Vinf c l := le_ciSup (poisson_benchmark_bddAbove hc₀ hl) k
  have hVb : poisCDF (k+1) b ≤ Vinf c l := by
    have h : poisCDF (k+1) (c*(((k+1 : ℕ) : ℝ)+l)) ≤ Vinf c l :=
      le_ciSup (poisson_benchmark_bddAbove hc₀ hl) (k+1)
    simpa only [Nat.cast_succ,b] using h
  have hleft : a ≤ u ∨ b ≤ v := by
    by_contra! h
    have hh := add_lt_add
      (mul_lt_mul_of_pos_left h.1 (sub_pos.mpr hf.2)) (mul_lt_mul_of_pos_left h.2 hf.1)
    rw [hE,hE'] at hh
    exact (lt_irrefl _) hh
  refine ⟨?_,fun he => ?_⟩
  · rcases hleft with h | h
    · exact hu.2.symm.trans_le (((poisCDF_strictAntiOn k).antitoneOn (mem_Ici.mpr ha.le)
        (mem_Ici.mpr hu.1.le) h).trans hVa)
    · exact hv.2.symm.trans_le (((poisCDF_strictAntiOn (k+1)).antitoneOn (mem_Ici.mpr hb.le)
        (mem_Ici.mpr hv.1.le) h).trans hVb)
  · have hua : u ≤ a := by
      by_contra! h
      have hlt := poisCDF_strictAntiOn k (mem_Ici.mpr ha.le) (mem_Ici.mpr hu.1.le) h
      rw [hu.2,he] at hlt
      exact hlt.not_ge hVa
    have hvb : v ≤ b := by
      by_contra! h
      have hlt := poisCDF_strictAntiOn (k+1) (mem_Ici.mpr hb.le) (mem_Ici.mpr hv.1.le) h
      rw [hv.2,he] at hlt
      exact hlt.not_ge hVb
    have hcoef := sub_pos.mpr hf.2
    have haeq : u = a := by
      by_contra h
      have hh := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hua.lt_of_ne h) hcoef)
        (mul_le_mul_of_nonneg_left hvb hf.1.le)
      rw [hE,hE'] at hh
      exact (lt_irrefl _) hh
    have hbeq : v = b := by
      rw [haeq] at hE
      exact (mul_left_cancel₀ hf.1.ne') (by linarith only [hE,hE'])
    exact ⟨haeq,hbeq⟩

end Chord
