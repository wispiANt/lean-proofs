module

public import CrossBiased.Cutoff

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q : ℝ} {R : Rows n}

theorem simple_cut {m δ u : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hu : 1 ≤ u)
    (h : 7*(m*δ+u-1)^2 < 3*m) :
    m < 3/(7*δ^2) ∧ u < 1+3/(28*δ) := by
  have h₁ : 7*(m*δ)^2 < 3*m := by nlinarith [mul_pos hm hδ]
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [h₁]
  · rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [h,sq_nonneg (m*δ-(u-1))]

theorem size_bounds (hd : Domain n t p q) (ht : 2 ≤ t) (hw : Wins t p q R)
    (r : Representation t R) : ((active R).card : ℝ) < 3/(7*(1-p-q)^2) ∧
      (t : ℝ) < 2+3/(28*(1-p-q)) := by
  have hδ : 0 < 1-p-q := by linarith [hd.2.2.2.1,hd.2.2.2.2.2]
  have hm : 0 < ((active R).card : ℝ) := by
    exact_mod_cast (show 0 < (active R).card by have := (core_minimum hd hw r).2; omega)
  obtain ⟨Z,hz⟩ := r.flat
  have hp : (1 : ℝ) ≤ components t r.S.card r.f := by
    exact_mod_cast (show 1 ≤ components t r.S.card r.f from parts_pos hz)
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := le_mul_of_one_le_left (show 0 ≤ (t : ℝ)-1 by linarith) hp
  have h₂ := (cutoff_all hd ht hw r _ (card_le_card (core_active hd hw r.coreA)) le_rfl).2
  obtain ⟨h₃,h₄⟩ := simple_cut hm hδ ((show 1 ≤ (t : ℝ)-1 by linarith).trans h₁) h₂
  exact ⟨h₃,by linarith⟩

theorem large_t_block (hd : Domain n t p q) (ht : (t : ℝ) ≥ 2+3/(28*(1-p-q))) :
    ∃ w, IsGreatest (blocks n t p q) w ∧ IsGreatest (products n t p q) w ∧
      ∀ T : Rows n, Wins t p q T ↔ Block t T ∧ score p q T = w := by
  have hδ : 0 < 1-p-q := by linarith [hd.2.2.2.1,hd.2.2.2.2.2]
  have ht' : 2 ≤ t := by
    exact_mod_cast (show (2 : ℝ) ≤ t from le_trans (le_add_of_nonneg_right (by positivity)) ht)
  apply block_of_shifted hd ht'
  rintro ⟨A,B⟩ ha hb hw
  by_contra h
  obtain ⟨r⟩ := represent_nonblock hd hw ha hb h
  exact ht.not_gt (size_bounds hd ht' hw r).2

theorem table_formula (hd : Domain n t p q) (ht : 2 ≤ t) :
    ∃ w, IsGreatest (table n t p q) w ∧ IsGreatest (products n t p q) w ∧
      ∀ T : Rows n, Wins t p q T ↔
        ∃ R, Seed t p q w R ∧ Relation.ReflTransGen (Inverse t) R T := by
  apply formula_of_shifted hd
  rintro ⟨A,B⟩ ha hb hw
  by_cases h : Block t (A,B)
  · exact ⟨.inl ⟨h,rfl⟩,.inl (block_score h)⟩
  obtain ⟨r⟩ := represent_nonblock hd hw ha hb h
  exact array_of_cutoffs hd hw r (size_bounds hd ht hw r).1
    (fun s hs hm => (cutoff_all hd ht hw r s hs hm).1)
end CrossBiased
