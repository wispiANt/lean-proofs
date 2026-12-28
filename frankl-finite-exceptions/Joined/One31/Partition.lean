module

public import Joined.One31.Low
public import Joined.One31.Weight

@[expose] public section

open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {V : Finset ℕ} {F : Finset ℕ → ℝ} {u l : ℕ} {D : Finset ℕ → Prop}

/-- indicator of "missing", for one family -/
noncomputable def ng (D : Finset ℕ → Prop) : Finset ℕ → ℝ := ms (fun _ : ℕ => D) 0

theorem ng01 (A : Finset ℕ) : ng D A = 0 ∨ ng D A = 1 := by
  unfold ng ms; split_ifs <;> simp

theorem small (I : Finset ℕ) (V : Finset ℕ) (hI : I.card = l) (hV : V.card = l * u)
    (h1 : (l:ℝ) * avg V u (ng D) < 1) : Rainbow u I V (fun _ => D) := by
  refine finish l I V hI hV.ge ?_
  change ∑ _i ∈ I, avg V u (ng D) < 1
  rwa [sum_const, hI, nsmul_eq_mul]

theorem steps (hu : 1 ≤ u) (l : ℕ) (hl : 13 ≤ l) : ∀ (I : Finset ℕ) (V : Finset ℕ), I.card = l → V.card = l * u →
    Inc V (ng D) → avg V u (ng D) ≤ 0.0577 + 0.23/((l:ℝ)-1) → (l = 13 ∨ 6 * avg V u (ng D) ≤ 1 - ld V u (ng D)) →
    Rainbow u I V (fun _ => D) := by
  induction l, hl using Nat.le_induction with
  | base =>
    intro I V hI hV _ h _
    refine small I V hI hV ?_
    push_cast at *
    norm_num at *; linarith
  | succ l hl ih =>
    intro I V hI hV hF h h6
    by_cases h1 : ((l+1:ℕ):ℝ) * avg V u (ng D) < 1
    · exact small I V hI hV h1
    push Not at h1
    have h6 : 6 * avg V u (ng D) ≤ 1 - ld V u (ng D) := h6.resolve_left (by omega)
    have hh0 : 0 < avg V u (ng D) := by
      by_contra hn; push Not at hn
      have : ((l+1:ℕ):ℝ) * avg V u (ng D) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      linarith
    have r : Rate l (1 / (l:ℝ)) := ⟨hl, rfl⟩
    have g : Gr V (l+1) u (top V) (top (V.erase (top V))) :=
      { two (by rw [hV]; nlinarith) with hu := hu, hl := by omega, hV := hV }
    have hlR := r.lR
    have e1 : ((l+1:ℕ):ℝ) - 1 = l := by push_cast; ring
    rw [e1] at h
    have hq : (0.23:ℝ) / l ≤ 0.23/13 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlR
    have hH : avg V u (ng D) ≤ 0.076 := by norm_num at *; linarith
    have key : ∃ P ⊆ V, P.card = u ∧ ng D P = 0 ∧ avg (V \ P) u (ng D) ≤ 0.0577 + 0.23/((l:ℝ)-1) ∧
        (l = 13 ∨ 6 * avg (V \ P) u (ng D) ≤ 1 - ld (V \ P) u (ng D)) := by
      rcases le_total 0.225 (ld V u (ng D)) with h2 | h2
      · obtain ⟨P, p1, p2, p3, p4, p5⟩ := low r g ng01 hF hH h6 (by linarith) h2
        refine ⟨P, p1, p2, p3, p4.trans (h.trans ?_), .inr p5⟩
        have : 0.23 / (l:ℝ) ≤ 0.23 / ((l:ℝ) - 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        linarith
      · obtain ⟨P, p1, p2, p3, p4, p5⟩ := high r g ng01 hF hH h2
        have h3 : avg (V \ P) u (ng D) ≤ 0.0577 + 0.23/((l:ℝ)-1) := by
          refine p4.trans ?_
          have : 0.23 / (l:ℝ) + 0.23 * (1 / (l:ℝ))^2 ≤ 0.23 / ((l:ℝ) - 1) := by
            rw [le_div_iff₀ (by linarith)]
            have : (0.23 / (l:ℝ) + 0.23 * (1 / (l:ℝ))^2) * ((l:ℝ) - 1) = 0.23 - 0.23 * (1 / (l:ℝ))^2 := by
              field_simp; ring
            rw [this]
            have : 0 ≤ 0.23 * (1 / (l:ℝ))^2 := by positivity
            linarith
          linarith
        refine ⟨P, p1, p2, p3, h3, ?_⟩
        rcases hl.eq_or_lt with h4 | h4
        · exact .inl h4.symm
        · right
          have h5 : (14:ℝ) ≤ l := by exact_mod_cast h4
          have : 0.23 / ((l:ℝ) - 1) ≤ 0.23 / 13 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          norm_num at *; linarith
    obtain ⟨P, hP, hPc, hD, k1, k2⟩ := key
    obtain ⟨i, hi⟩ : I.Nonempty := card_pos.mp (by omega)
    refine Rainbow.add hi hP hPc (ms_lt (D := fun _ : ℕ => D) (i := i) ?_) (ih (I.erase i) (V \ P) ?_ ?_ (hF.mono sdiff_subset) k1 k2)
    · change ng D P < 1
      rw [hD]; exact zero_lt_one
    · rw [card_erase_of_mem hi, hI]; rfl
    · rw [card_sdiff_of_subset hP, hPc, hV, Nat.add_mul, one_mul, Nat.add_sub_cancel]

/-- **The partition lemma** for one family on a finite set of naturals, `u ≥ 1` -/
theorem partition (hu : 1 ≤ u) (hl : 2 ≤ l) (I : Finset ℕ) (hI : I.card = l) (hV : V.card = l * u)
    (hF : Inc V (ng D)) (hH : avg V u (ng D) ≤ 0.0577 + 0.23/((l:ℝ)-1))
    (h6 : 6 * avg V u (ng D) ≤ 1 - ld V u (ng D)) : Rainbow u I V (fun _ => D) := by
  rcases Nat.lt_or_ge l 13 with h | h
  · refine small I V hI hV ?_
    have hl2 : (2:ℝ) ≤ l := by exact_mod_cast hl
    have h13 : (l:ℝ) ≤ 13 := by exact_mod_cast h.le
    refine (mul_le_mul_of_nonneg_left hH (by linarith)).trans_lt ?_
    set x : ℝ := (l : ℝ)
    have hx1 : 0 < x - 1 := by linarith
    have e : x * (0.0577 + 0.23/(x-1)) = (x * (x - 1) * 0.0577 + 0.23 * x) / (x - 1) := by field_simp
    rw [e, div_lt_one hx1]
    norm_num at *; nlinarith [mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr h13)]
  · exact steps hu l h I V hI hV hF hH (.inr h6)

end One31
