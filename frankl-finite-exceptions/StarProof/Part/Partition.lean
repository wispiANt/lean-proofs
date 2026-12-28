module

public import StarProof.Part.CaseB
public import StarProof.Part.CaseC

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {V : Finset ℕ} {D : ι → Finset ℕ → Prop} {u : ℕ}

theorem small (l : ℕ) (I : Finset ι) (V : Finset ℕ) (hI : I.card = l) (hV : V.card = l * u) (hl : 1 ≤ l)
    (h1 : (l:ℝ) * avg V u (mn D I) < 1) : Rainbow u I V D := by
  refine finish l I V hI hV.ge ?_
  have : (I.card:ℝ) = l := by rw [hI]
  rw [avg_mn, this] at h1
  have : (0:ℝ) < l := by exact_mod_cast hl
  field_simp at h1
  exact h1

theorem inv_rainbow (hu : 1 ≤ u) (l : ℕ) (hl : 37 ≤ l) : ∀ (I : Finset ι) (V : Finset ℕ) (τ : ℝ),
    Inv D l u I V τ → Rainbow u I V D := by
  induction l, hl using Nat.le_induction with
  | base =>
    intro I V τ h
    refine small _ I V h.hI h.hV (by norm_num) ?_
    have h1 := (mean_le_pot (D := D) (I := I) (V := V) (u := u) (τ := τ)).trans h.I1
    push_cast at *
    norm_num at *; linarith
  | succ l hl ih =>
    intro I V τ h
    by_cases h1 : ((l:ℝ)+1) * avg V u (mn D I) < 1
    · exact small _ I V h.hI h.hV (by omega) (by push_cast; exact h1)
    push Not at h1
    have hH : 0 < avg V u (mn D I) := by
      by_contra hn; push Not at hn
      have : ((l:ℝ)+1) * avg V u (mn D I) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      linarith
    have r : Rate l (1 / (l:ℝ)) := ⟨hl, rfl⟩
    have g := h.gr r hu
    have key : ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
      by_cases h2 : ∃ i ∈ I, 0.4 < avg V u (ms D i)
      · obtain ⟨i, hi, h2⟩ := h2
        exact h.caseA1 r hi g h2
      push Not at h2
      by_cases h3 : ∃ i ∈ I, 0.30 < avg V u (ms D i)
      · obtain ⟨i, hi, h3⟩ := h3
        exact h.caseA2 r hi g h3 h2
      push Not at h3
      rcases le_total 0.28 (ld V u (mn D I)) with h4 | h4
      · exact h.caseB r g hH h3 h4
      by_cases h5 : ∃ i ∈ I, 0.145 < avg V u (ms D i)
      · obtain ⟨i, hi, h5⟩ := h5
        exact h.caseA3 r hi g h5 h3 h4
      push Not at h5
      exact h.caseC r g h5 h4
    obtain ⟨i, hi, P, hP, hc, hD, τ', h'⟩ := key
    exact Rainbow.add hi hP hc hD (ih _ _ _ h')

/-- **The partition lemma** -/
theorem partition (hu : 1 ≤ u) (I : Finset ι) (V : Finset ℕ) (hI : 2 ≤ I.card) (hV : V.card = I.card * u)
    (hinc : ∀ i ∈ I, Inc V (ms D i)) (hx : ∀ i ∈ I, avg V u (ms D i) ≤ 0.60)
    (hH : (∑ i ∈ I, avg V u (ms D i)) / I.card ≤ 0.02 + 0.24/((I.card:ℝ)-1))
    (hK : 20 * ∑ i ∈ I, avg V u (ms D i) ≤ ∑ i ∈ I, (1 - ld V u (ms D i))) :
    Rainbow u I V D := by
  have hIR : (2:ℝ) ≤ I.card := by exact_mod_cast hI
  have hI0 : (0:ℝ) < I.card := by linarith
  rw [← avg_mn] at hH
  rcases Nat.lt_or_ge I.card 37 with h | h
  · refine small I.card I V rfl hV (by omega) ?_
    have h37 : (I.card:ℝ) ≤ 37 := by exact_mod_cast h.le
    refine (mul_le_mul_of_nonneg_left hH hI0.le).trans_lt ?_
    set x : ℝ := (I.card : ℝ)
    have hx1 : 0 < x - 1 := by linarith
    have e : x * (0.02 + 0.24/(x-1)) = (x * (x - 1) * 0.02 + 0.24 * x) / (x - 1) := by field_simp
    rw [e, div_lt_one hx1]
    norm_num at *; nlinarith [mul_nonneg (sub_nonneg.mpr hIR) (sub_nonneg.mpr h37)]
  · have hhR : (37:ℝ) ≤ I.card := by exact_mod_cast h
    have hh : 20 * avg V u (mn D I) ≤ 1 - ld V u (mn D I) := by
      rw [avg_mn, ld_mn, ← mul_div_assoc, div_le_iff₀ hI0, sub_mul, div_mul_cancel₀ _ hI0.ne']
      rw [sum_sub_distrib] at hK
      simpa using hK
    have hG : pot D I V u 0.60 = avg V u (mn D I) := by
      have : Gam D I V u 0.60 = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [max_eq_right (by linarith [hx j hj])]; norm_num
      rw [pot, this, mul_zero, add_zero]
    refine inv_rainbow hu I.card h I V 0.60 ⟨rfl, hV, hinc, le_rfl, by rw [hG]; exact hH, by rw [hG]; exact hh, ?_⟩
    rw [hG]
    have : 0.24 / ((I.card:ℝ) - 1) ≤ 0.24 / 36 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at *; linarith

end Parts
