module

public import FT.BaseNorm

@[expose] public section

/-! Schur complement of the mixed two-family form and its equality case. -/
noncomputable section
open Module Finset
open scoped Classical

namespace FT.Base
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k l : ℕ}

omit [FiniteDimensional K V] in
theorem odds_eq (hk : k < finrank K V) :
    odds K V k = (qnum (Fintype.card K) k / qnum (Fintype.card K) (finrank K V)) /
      (1 - qnum (Fintype.card K) k / qnum (Fintype.card K) (finrank K V)) := by
  have hq : (1 : ℝ) < Fintype.card K := by linarith [card_ge_two K]
  have hp := qnum_pos hq ((Nat.zero_le k).trans_lt hk)
  unfold odds
  field_simp

private theorem high_upper {H : ℝ} (hp : 0 ≤ H)
    {p h : Gr K V k → ℝ} (hpt : p ∈ points K V k) (hh : high h)
    (htr : disjAvg k p = (-H) • p)
    (had : k + k ≤ finrank K V)
    (hsq : ip (disjAvg k h) (disjAvg k h) ≤ H * H / 4 * ip h h) :
    ip (disjAvg k (p+h)) (p+h) ≤ -H * ip p p + H/2 * ip h h := by
  have e := (ip_cs (disjAvg k h) h).trans (mul_le_mul_of_nonneg_right hsq (ip_self_nonneg h))
  have hle : ip (disjAvg k h) h ≤ H/2 * ip h h := by
    have hn := mul_nonneg (show 0 ≤ H/2 by positivity) (ip_self_nonneg h)
    exact le_of_sq_le_sq (by linarith only [e]) hn
  rw [disjAvg_add, ip_add_left, ip_add_right, ip_add_right,
    disjAvg_adjoint had h p, htr, ip_smul_left, ip_smul_left, ip_smul_right,
    ip_comm p h, hh p hpt]
  linarith

theorem ordered_estimate (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hl : 0 < l) (hlk : l ≤ k) (hn : 2*k ≤ finrank K V)
    (hc : ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A.val B.val)
    (htr : ∀ p ∈ points K V k, avg p = 0 → disjAvg k p = (-odds K V k) • p)
    (hdiag : ∀ h : Gr K V k → ℝ, high h →
      ip (disjAvg k h) (disjAvg k h) ≤ odds K V k * odds K V k / 4 * ip h h)
    (hlow : ∀ p : Gr K V k → ℝ, avg p = 0 →
      ip (disjAvg l p) (disjAvg l p) ≤ odds K V l * odds K V k * ip p p)
    (hhigh : ∀ h : Gr K V k → ℝ, high h →
      ip (disjAvg l h) (disjAvg l h) ≤ odds K V l * odds K V k / 4 * ip h h)
    (horth : ∀ p ∈ points K V k, ∀ h : Gr K V k → ℝ, high h → ip (disjAvg l h) (disjAvg l p) = 0) :
    ratio F * ratio G ≤ 1 ∧ (ratio F * ratio G = 1 →
      F.Nonempty ∧ G.Nonempty ∧
      dens F = qnum (Fintype.card K) k / qnum (Fintype.card K) (finrank K V) ∧
      dens G = qnum (Fintype.card K) l / qnum (Fintype.card K) (finrank K V) ∧
      ind F ∈ points K V k ∧ ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val) := by
  rcases eq_empty_or_nonempty F with rfl|hf
  · simp [ratio, dens]
  rcases eq_empty_or_nonempty G with rfl|hg
  · simp [ratio, dens]
  have : Nonempty (Gr K V k) := ⟨hf.choose⟩
  have : Nonempty (Gr K V l) := ⟨hg.choose⟩
  have hq : (1 : ℝ) < Fintype.card K := by linarith [card_ge_two K]
  have hn' := qnum_pos hq (show 0 < finrank K V by omega)
  have hk := hl.trans_le hlk
  let U := qnum (Fintype.card K) k / qnum (Fintype.card K) (finrank K V)
  let W := qnum (Fintype.card K) l / qnum (Fintype.card K) (finrank K V)
  have hu : 0 < U := div_pos (qnum_pos hq hk) hn'
  have hw : 0 < W := div_pos (qnum_pos hq hl) hn'
  have hwle : W ≤ U := div_le_div_of_nonneg_right (qnum_mono hq hlk) hn'.le
  have hu' : U < 1/2 := (div_lt_iff₀ hn').mpr (by linarith [two_mul_qnum_lt hq hk hn])
  have hoo : odds K V k = U/(1-U) := odds_eq (by omega)
  obtain ⟨p,h,he,hpt,hhi⟩ := point_split (center F)
  have hp : avg p = 0 := by
    have he' := center_avg F
    rw [he, ← ip_one_right, ip_add_left, ip_one_right, ip_one_right, high_avg_eq_zero hhi,
      add_zero] at he'
    exact he'
  have hnrm := center_norm F
  rw [he, sq_sum (hhi p hpt)] at hnrm
  have hd := high_upper (odds_nonneg (show k ≤ finrank K V by omega)) hpt hhi
    (htr p hpt hp) (by omega) (hdiag h hhi)
  rw [← he, center_disj F F (by omega)] at hd
  have hm : ip (disjAvg l (center F)) (disjAvg l (center F)) ≤
      odds K V k * odds K V l * (ip p p + ip h h / 4) := by
    rw [he, disjAvg_add, sq_sum (horth p hpt h hhi)]
    linarith only [hlow p hp, hhigh h hhi]
  have hmix := (ip_cs (disjAvg l (center F)) (center G)).trans
    (mul_le_mul_of_nonneg_right hm (ip_self_nonneg _))
  rw [center_disj F G (by omega), cross_zero F G hc, zero_sub, neg_sq, center_norm G] at hmix
  obtain ⟨hle,heq⟩ := two_family_scalar hu hw hwle hu' hoo
    (odds_eq (show l < finrank K V by omega)) (dens_pos F hf) (dens_pos G hg)
    (dens_le G) (ip_self_nonneg h) hnrm (by linarith only [hd, self_nonneg F]) hmix
  rw [ratio, ratio, div_mul_div_comm]
  refine ⟨(div_le_one (mul_pos hu hw)).mpr hle, fun he' => ?_⟩
  obtain ⟨ha,hb,hz⟩ := heq ((div_eq_one_iff_eq (mul_pos hu hw).ne').mp he').ge
  refine ⟨hf,hg,ha,hb,?_,zero_self F ?_⟩
  · rw [(ip_self_eq_zero _).mp hz, add_zero, center] at he
    rw [sub_eq_iff_eq_add.mp he]
    exact Submodule.add_mem _ hpt (Submodule.smul_mem _ _ one_mem_layer)
  · rw [hz, add_zero, ha] at hnrm
    have hh : -(U/(1-U)) * (U * (1-U)) = -(U*U) := by
      have hu1 : 0 < 1-U := by linarith
      field_simp
    rw [hz, hnrm, ha, hoo, mul_zero, add_zero, hh] at hd
    linarith only [hd, self_nonneg F]
end FT.Base
