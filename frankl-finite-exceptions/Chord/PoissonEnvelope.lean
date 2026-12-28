module

public import Chord.PoissonChordLevel
public import Chord.PoissonUnitDeficitRank
public import Chord.PoissonFiniteKernel

@[expose] public section

/-! Both Poisson envelope bounds at the closed cutoff, from the finite
limit, including the unit-deficit boundary. -/

open Set MeasureTheory

namespace Chord
open IntensityApproximation

noncomputable def poissonStar (k : ℕ) (δ : ℝ) : ℝ :=
  (Finset.range (k+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos k)⟩
    (fun j => poisCDF j ((j : ℝ)+δ))

theorem le_poissonStar {k j : ℕ} (hj : j ≤ k) (δ : ℝ) :
    poisCDF j ((j : ℝ)+δ) ≤ poissonStar k δ :=
  Finset.le_sup' (fun j => poisCDF j ((j : ℝ)+δ)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem exists_poissonStar_rank (k : ℕ) (δ : ℝ) :
    ∃ j ≤ k, poissonStar k δ = poisCDF j ((j : ℝ)+δ) := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos k)⟩
    (fun j => poisCDF j ((j : ℝ)+δ))
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),he⟩

theorem poissonStar_mem_Ioo (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : poissonStar k δ ∈ Ioo 0 1 := by
  obtain ⟨j,_,he⟩ := exists_poissonStar_rank k δ
  rw [he]
  exact poisCDF_mem_Ioo j (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hδ)

theorem poissonStar_le_chord_at_unit_deficit (k : ℕ) {f : ℝ} (hf : f ∈ Ico 0 1) :
    poissonStar k 1 ≤ poissonChordLevel k hf ((k : ℝ)+f+1) := by
  let q := poisCDF k ((k : ℝ)+1)
  let x := (k : ℝ)+f+1
  have hx : 0 < x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) k,hf.1]
  have hq : q ∈ Ioo (0 : ℝ) 1 := poisCDF_mem_Ioo k (by positivity)
  have hs : poissonStar k 1 ≤ q := by
    obtain ⟨j,hj,he⟩ := exists_poissonStar_rank k 1
    rw [he]
    exact poisCDF_rank_le_at_unit_deficit hj
  have hu := poisQuantile_eq_of_cdf k hq (by positivity : 0 < (k : ℝ)+1) rfl
  have hv : (k : ℝ)+2 ≤ poisQuantile (k+1) q := by
    by_contra! h
    have he := (poisCDF_strictAntiOn (k+1)).antitoneOn
      (mem_Ici.mpr (poisQuantile_spec (k+1) hq).1.le)
      (mem_Ici.mpr (by positivity : (0 : ℝ) ≤ k+2)) h.le
    rw [(poisQuantile_spec (k+1) hq).2] at he
    exact (poisCDF_succ_at_unit_deficit_gt k).not_ge he
  have hX : x ≤ poissonChord k f q := by
    unfold poissonChord
    rw [hu]
    have he : x = (1-f)*((k : ℝ)+1)+f*((k : ℝ)+2) := by dsimp [x]; ring
    rw [he]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hv hf.1)
  obtain ⟨hp,hpX⟩ := poissonChordLevel_spec (k := k) hf hx
  apply hs.trans
  by_contra! h
  have hh := poissonChord_strictAntiOn (k := k) hf hp hq (show poissonChordLevel k hf x < q from h)
  rw [hpX] at hh
  exact hh.not_ge hX

theorem poisson_cutoff_le_envelope (hfinite : FiniteChordEnvelope)
    {P ν : Measure ℝ} [IsProbabilityMeasure P] (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P 1 ν id)
    {k : ℕ} (hk : 0 < k) {f b : ℝ} (hf : f ∈ Ico 0 1) (hb : b = k+f)
    (hbelow : b < moment ν) :
    let x := moment ν
    let C := poissonChordLevel k hf x
    let S := poissonStar k (x-b)
    P.real (Iic b) ≤ max C S ∧ (1 ≤ x-b → P.real (Iic b) ≤ C) := by
  let x := moment ν
  let C := poissonChordLevel k hf x
  let S := poissonStar k (x-b)
  have hb₀ : 0 ≤ b := hb ▸ add_nonneg (Nat.cast_nonneg _) hf.1
  have hx₀ := hb₀.trans_lt hbelow
  have hsI := poissonStar_mem_Ioo k (sub_pos.mpr hbelow)
  obtain ⟨hcI,hC⟩ := poissonChordLevel_spec (k := k) hf hx₀
  have hC' : poissonChord k f C = x := hC
  have hle {r : ℝ} (hr : r ∈ Ioo 0 1) (hCr : C ≤ r) (hS : S ≤ r ∨ 1 < x-b) :
      P.real (Iic b) ≤ r := by
    by_contra! he
    obtain ⟨p,hp⟩ := exists_between (show r < min 1 (P.real (Iic b)) from lt_min hr.2 he)
    have hpI : p ∈ Ioo 0 1 := ⟨hr.1.trans hp.1,hp.2.trans_le (min_le_left _ _)⟩
    have hCh : poissonChord k f p < x := by
      rw [← hC']
      exact poissonChord_strictAntiOn (k := k) hf hcI hpI (hCr.trans_lt hp.1)
    have hAlt : (∀ j ≤ k, poisCDF j ((j : ℝ)+(x-b)) < p) ∨ 1 < x-b := hS.imp
      (fun hh j hj => (le_poissonStar hj (x-b)).trans_lt (hh.trans_lt hp.1)) id
    exact (hp.2.trans_le (min_le_right _ _)).not_ge
      (poisson_cutoff_le_of_chord_margin hfinite hν hs hP hk hf hb hpI hbelow hAlt hCh)
  change P.real (Iic b) ≤ max C S ∧ (1 ≤ x-b → P.real (Iic b) ≤ C)
  refine ⟨hle ⟨hcI.1.trans_le (le_max_left _ _),max_lt hcI.2 hsI.2⟩
    (le_max_left _ _) (Or.inl (le_max_right _ _)),?_⟩
  intro hδ
  refine hle hcI le_rfl ?_
  rcases hδ.eq_or_lt with he | he
  · have he' : x = (k : ℝ)+f+1 := by rw [← hb]; linarith only [he]
    exact Or.inl (by
      change poissonStar k (x-b) ≤ poissonChordLevel k hf x
      rw [← he,he']
      exact poissonStar_le_chord_at_unit_deficit k hf)
  · exact Or.inr he

end Chord
