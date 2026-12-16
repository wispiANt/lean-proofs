module

public import FT.ShadowTri
public import FT.BaseNorm

@[expose] public section

/-! The upper shadow preserves the ratio up to one, at every positive rank. -/
noncomputable section
open Finset Module
open scoped Classical
namespace FT
namespace Shadow

private lemma compare {u p a b : ℝ} (hu : 0 < u) (hup : u ≤ p) (hp : p < 1)
    (hb : 0 ≤ b) (h : a*(1-b) ≤ u*(1-p)/(p*(1-u)) * (1-a)*b) :
    min (a/u) 1 ≤ b/p := by
  have hpp := hu.trans_le hup
  have huu := sub_pos.mpr (hup.trans_lt hp)
  by_contra! he
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he
  rw [div_lt_div_iff₀ hpp hu] at h1
  rw [div_lt_one hpp] at h2
  field_simp at h
  rcases le_total a u with ha | ha
  · linarith only [h, mul_pos (sub_pos.mpr h1) huu,
      mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ha)) (sub_nonneg.mpr hup)]
  · have h0 := sub_pos.mpr (h2.trans hp)
    linarith only [h, mul_pos (mul_pos hu huu) (sub_pos.mpr h2),
      mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (mul_pos (mul_pos hpp h0) huu).le
        (mul_nonneg (mul_nonneg hb hu.le) (sub_pos.mpr hp).le))]

private lemma mult_eq {q : ℝ} {n k : ℕ} (hq : 1 < q) (hk : 0 < k) (hn : k+1 < n) :
    multiplier q n k 0 =
      (qnum q k/qnum q n) * (1-qnum q (k+1)/qnum q n) /
      ((qnum q (k+1)/qnum q n) * (1-qnum q k/qnum q n)) := by
  have hq' := lt_trans zero_lt_one hq
  have hp := qnum_pos hq (show 0 < n by omega)
  have hk' := qnum_pos hq (Nat.succ_pos k)
  have hd := qnum_pos hq (show 0 < n-k by omega)
  have hnp := sub_pos.mpr (show qnum q k < qnum q n from qnum_strictMono hq (by omega))
  have h₁ := qnum_add hq k (n-k)
  rw [Nat.add_sub_of_le (show k ≤ n by omega)] at h₁
  have h₂ := qnum_add hq k 1
  rw [qnum_one hq] at h₂
  unfold multiplier
  rw [Nat.sub_zero, Nat.zero_add, qnum_one hq]
  rw [show 1 - qnum q k / qnum q n = (qnum q n - qnum q k) / qnum q n by rw [sub_div, div_self hp.ne']]
  field_simp
  rw [h₂, h₁]
  ring

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ}

open Base

theorem support (F : Finset (Gr K V k)) :
    ip (up k (ind F)) (ind (shadow (k+1) F)) = avg (up k (ind F)) := by
  unfold ip
  congr 1
  ext A
  by_cases ha : A ∈ shadow (k+1) F
  · rw [show ind _ A = 1 from ite_eq_left ha, mul_one]
  · have hz : up k (ind F) A = 0 := by
      rw [up_apply]
      apply div_eq_zero_iff.mpr
      left
      apply sum_eq_zero
      intro B hb
      exact ite_eq_right fun h => ha ((mem_shadow _ _).mpr ⟨B,h,(mem_filter.mp hb).2⟩)
    rw [hz, zero_mul]

theorem cross_center (F : Finset (Gr K V k)) (hn : k < finrank K V) :
    ip (up k (center F)) (center (shadow (k+1) F)) = dens F * (1-dens (shadow (k+1) F)) := by
  have : Nonempty (Gr K V (k+1)) := gr_nonempty hn
  have hu : avg (up k (ind F)) = dens F := by
    rw [← ip_one_right, adjoint, down_one hn, ip_one_right, ind_avg]
  rw [center, center, map_sub, map_smul, up_one, ip_sub_left, ip_sub_right, ip_sub_right, support]
  simp only [ip_smul_left, ip_smul_right]
  simp only [ip_one_left, ip_one_right, ind_avg, hu, avg_one]
  ring

theorem step (F : Finset (Gr K V k)) (hk : 0 < k) (hn : k+1 < finrank K V) :
    min (ratio F) 1 ≤ ratio (shadow (k+1) F) := by
  have : Nonempty (Gr K V (k+1)) := gr_nonempty hn.le
  have : Nonempty (Gr K V k) := gr_nonempty (show k ≤ finrank K V by omega)
  have hq : (1:ℝ) < Fintype.card K := by linarith [card_ge_two K]
  have hN := qnum_pos hq (show 0 < finrank K V by omega)
  let G := shadow (k+1) F
  have hb : 0 ≤ dens G := by unfold dens; positivity
  have ha : 0 ≤ dens F := by unfold dens; positivity
  have hc := ip_cs (up k (center F)) (center G)
  rw [cross_center F (by omega), center_norm G] at hc
  have hs := up_bound (show k < finrank K V by omega) (center F) (center_avg F)
  have hu := hc.trans (mul_le_mul_of_nonneg_right hs
    (mul_nonneg hb (sub_nonneg.mpr (dens_le G))))
  rw [center_norm F, mult_eq hq hk hn] at hu
  unfold ratio
  apply compare (div_pos (qnum_pos hq hk) hN)
    (div_le_div_of_nonneg_right (qnum_mono hq (Nat.le_succ _)) hN.le)
    ((div_lt_one hN).mpr (qnum_strictMono hq hn)) hb
  by_cases hpos : 0 < dens F * (1-dens G)
  · apply (mul_le_mul_iff_right₀ hpos).mp
    unfold G at *
    linarith only [hu]
  have he : dens F * (1-dens G) = 0 := le_antisymm (not_lt.mp hpos)
    (mul_nonneg ha (sub_nonneg.mpr (dens_le G)))
  rw [he]
  have hu' := div_pos (qnum_pos hq hk) hN
  have hp' := div_pos (qnum_pos hq (Nat.succ_pos k)) hN
  have h1 := sub_pos.mpr ((div_lt_one hN).mpr (qnum_strictMono hq hn))
  have h2 := sub_pos.mpr ((div_lt_one hN).mpr (qnum_strictMono hq (show k < finrank K V by omega)))
  exact mul_nonneg (mul_nonneg (div_pos (mul_pos hu' h1) (mul_pos hp' h2)).le
    (sub_nonneg.mpr (dens_le F))) hb

end Shadow

theorem ratio_le_shadow {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k h : ℕ} (F : Finset (Gr K V k)) (hk : 0 < k)
    (hkh : k ≤ h) (hh : h < finrank K V) :
    min (ratio F) 1 ≤ ratio (shadow h F) := by
  induction h, hkh using Nat.le_induction with
  | base =>
    have he : shadow k F = F := by
      ext A
      rw [mem_shadow]
      refine ⟨?_, fun ha => ⟨A,ha,le_rfl⟩⟩
      rintro ⟨B,hB,he⟩
      have e : B = A := Subtype.ext (Submodule.eq_of_le_of_finrank_eq he
        (B.property.trans A.property.symm))
      exact e ▸ hB
    rw [he]
    exact min_le_left _ _
  | succ j hj ih =>
    apply le_trans (le_trans (le_min (ih (by omega)) (min_le_right _ _))
      (Shadow.step (shadow j F) (by omega) hh))
    have hsub : shadow (j+1) (shadow j F) ⊆ shadow (j+1) F := by
      intro A ha
      obtain ⟨B,hB,hba⟩ := (mem_shadow _ _).mp ha
      obtain ⟨C,hC,hcb⟩ := (mem_shadow _ _).mp hB
      exact (mem_shadow _ _).mpr ⟨C,hC,hcb.trans hba⟩
    have hq : (1:ℝ) < Fintype.card K := by linarith [card_ge_two K]
    unfold ratio dens
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _))
      (div_pos (qnum_pos hq (Nat.succ_pos _)) (qnum_pos hq (by omega))).le

end FT
