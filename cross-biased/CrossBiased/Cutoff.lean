module

public import CrossBiased.Comparison

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q D : ℝ} {R : Rows n} {S : Point n}

def quadratic (s D : ℝ) := 7*s*D*(D-2) ≤ 3*(s-D)^2

theorem quadratic_root {s : ℝ} (hs : 4 ≤ s) (hD : 0 ≤ D) (h : quadratic s D) :
    D ≤ 3*s/(Real.sqrt (21*s+7)-4) := by
  have he := Real.sq_sqrt (show 0 ≤ 21*s+7 by linarith)
  have hr := Real.sqrt_nonneg (21*s+7)
  have hp : 0 < Real.sqrt (21*s+7)-4 := by nlinarith
  apply (le_div_iff₀ hp).mpr
  have hsq : (D*Real.sqrt (21*s+7))^2 ≤ (3*s+4*D)^2 := by
    rw [mul_pow,he]
    unfold quadratic at h
    linarith only [h]
  have hle : D*Real.sqrt (21*s+7) ≤ 3*s+4*D := by nlinarith
  linarith

theorem quadratic_small {s : ℝ} (hs : 4 ≤ s) (h₁ : 1 ≤ D) (h₂ : D ≤ s)
    (h : quadratic s D) : 7*(D-1)^2 < 3*s := by
  rcases le_total D 2 with hd|hd
  · nlinarith
  have h₃ := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2*s-D-2 by linarith)
  unfold quadratic at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ s by linarith)
  linarith only [h,h₃,hs]

theorem mean_cutoff (hd : Domain n t p q) (hw : Wins t p q R)
    (hs : 4 ≤ S.card) (hD : 1 ≤ D) (h₀ : S.card*(1-p-q)+((t : ℝ)-1) ≤ D)
    (h₁ : (S.card*p+D)*mu p R.1 ≤ moment p R.1 S)
    (h₂ : (S.card*q+D)*mu q R.2 ≤ moment q R.2 S) :
    quadratic S.card D ∧ D ≤ S.card ∧
    D ≤ 3*S.card/(Real.sqrt (21*S.card+7)-4) ∧ 7*(D-1)^2 < 3*S.card := by
  have hs' : (4 : ℝ) ≤ S.card := by exact_mod_cast hs
  have h : quadratic S.card D := by
    have hpos : 0 < D := by linarith
    rcases le_or_gt D 2 with hh|hh
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr hh)) (by positivity)
    · exact comparison hd hw hh h₀ h₁ h₂
  have hx := pos_of_mul_pos_left (wins_pos hd hw)
    (mu_nonneg hd.2.2.2.2.1 hd.2.2.2.2.2 R.2)
  have hl := le_of_mul_le_mul_right (h₁.trans (moment_le hd.2.2.1 hd.2.2.2.1 _ _)) hx
  have he : D ≤ (S.card : ℝ) := le_trans
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hd.2.2.1.le)) hl
  exact ⟨h,he,quadratic_root hs' (by linarith) h,quadratic_small hs' hD he h⟩

theorem cutoff_all (hd : Domain n t p q) (ht : 2 ≤ t) (hw : Wins t p q R)
    (r : Representation t R) (s : ℕ) (hs : r.S.card ≤ s) (hm : s ≤ (active R).card) :
    let E := s*(1-p-q)+(components t r.S.card r.f : ℝ)*((t : ℝ)-1)
    E ≤ 3*s/(Real.sqrt (21*s+7)-4) ∧ 7*(E-1)^2 < 3*s := by
  intro E
  obtain ⟨S,hS,hU,hc⟩ := exists_subsuperset_card_eq (core_active hd hw r.coreA) hs hm
  obtain ⟨hx,hy⟩ := means hd hw r S hS hU
  have h₁ : (S.card*p+E)*mu p R.1 ≤ moment p R.1 S := by
    rw [hc] at hx ⊢
    unfold E
    linarith only [hx]
  have h₂ : (S.card*q+E)*mu q R.2 ≤ moment q R.2 S := by
    rw [hc] at hy ⊢
    unfold E
    linarith only [hy]
  obtain ⟨Z,hz⟩ := r.flat
  have hp : (1 : ℝ) ≤ components t r.S.card r.f := by
    exact_mod_cast (show 1 ≤ components t r.S.card r.f from parts_pos hz)
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h₃ : S.card*(1-p-q)+((t : ℝ)-1) ≤ E := by
    rw [hc]
    unfold E
    exact add_le_add le_rfl (le_mul_of_one_le_left (by linarith) hp)
  have hδ : 0 < 1-p-q := by linarith [hd.2.2.2.1,hd.2.2.2.2.2]
  have h₄ : 1 ≤ E := le_trans (by
    have : 0 ≤ (S.card : ℝ)*(1-p-q) := by positivity
    linarith) h₃
  have h₅ : 4 ≤ S.card := by have := (core_minimum hd hw r).1; omega
  have h := (mean_cutoff hd hw h₅ h₄ h₃ h₁ h₂).2.2
  rwa [hc] at h
end CrossBiased
