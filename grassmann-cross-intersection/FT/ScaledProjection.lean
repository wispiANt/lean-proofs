module

public import FT.Moment
public import FT.Spectrum
public import FT.BaseNorm

@[expose] public section

/-! Projection from a scaled support. At the equal-density boundary the
moment argument and the strict spectral gap recover a common point function. -/

noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {d k : ℕ} {ι : Type*}

namespace Scaled

variable {α : Type} [Fintype α] {s : ℝ} {F : Finset α}

def weight (F : Finset α) (s : ℝ) := (s / dens F) • ind F

lemma weight_avg (hs : 0 < s) (hF : s ≤ dens F) : avg (weight F s) = s := by
  rw [weight, ← ip_one_right, ip_smul_left, ip_one_right, Base.ind_avg,
    div_mul_cancel₀ _ (hs.trans_le hF).ne']

lemma weight_range (hs : 0 < s) (hF : s ≤ dens F) (A : α) :
    0 ≤ weight F s A ∧ weight F s A ≤ 1 := by
  by_cases h : A ∈ F
  · simpa [weight, ind, h] using And.intro (div_nonneg hs.le (hs.le.trans hF))
      ((div_le_one (hs.trans_le hF)).mpr hF)
  · simp [weight, ind, h]

lemma weight_support (A : α) (h : 0 < weight F s A) : A ∈ F := by
  by_contra hc
  simp [weight, ind, hc] at h

lemma weight_boolean (hs : 0 < s) (hF : s ≤ dens F)
    (hb : ∀ A, weight F s A = 0 ∨ weight F s A = 1) : weight F s = ind F := by
  ext A
  by_cases h : A ∈ F
  · have hp : 0 < weight F s A := by simpa [weight, ind, h] using div_pos hs (hs.trans_le hF)
    exact ((hb A).resolve_left hp.ne').trans (by simp [ind,h])
  · simp [weight, ind, h]

lemma weight_var [Nonempty α] (hs : 0 < s) (hF : s ≤ dens F) :
    ip (weight F s - s • 1) (weight F s - s • 1) ≤ s * (1-s) := by
  have hp := hs.trans_le hF
  have he : weight F s - s • 1 = (s / dens F) • Base.center F := by
    rw [weight, Base.center, smul_sub, smul_smul, div_mul_cancel₀ _ hp.ne']
  rw [he, ip_smul_left, ip_smul_right, Base.center_norm]
  field_simp
  linarith

lemma projected_var {G : Finset (Gr K V k)} (hd : 0 < d) (hk : 0 < k)
    (hn : d+k ≤ finrank K V) (hs : 0 < s) (hG : s ≤ dens G) :
    ip (disjAvg d (weight G s) - s • 1) (disjAvg d (weight G s) - s • 1) ≤
      odds K V d * odds K V k * (s * (1-s)) := by
  let := gr_nonempty (show k ≤ finrank K V by omega)
  have he : avg (weight G s - s • 1) = 0 := by
    rw [← ip_one_right, ip_sub_left, ip_smul_left, ip_one_right, ip_one_right, Base.avg_one,
      weight_avg hs hG, mul_one, sub_self]
  have h := disjAvg_sq hn hd hk he
  rw [disjAvg_sub, disjAvg_smul, disjAvg_one hn] at h
  exact h.trans (mul_le_mul_of_nonneg_left (weight_var hs hG)
    (mul_pos (odds_pos hd (by omega)) (odds_pos hk (by omega))).le)

end Scaled

open Scaled

theorem scaled_projection (I : Finset ι) (F : Finset (Gr K V d)) (b : ι → ℕ)
    (G : ∀ i, Finset (Gr K V (b i))) (s : ℝ) (δ L : ι → ℝ) (U : ℝ)
    (hd : 0 < d) (hdn : d ≤ finrank K V)
    (hb : ∀ i ∈ I, 0 < b i) (hn : ∀ i ∈ I, d + b i ≤ finrank K V)
    (hs : 0 < s ∧ s < 1) (hF : s ≤ dens F)
    (hδ : ∀ i ∈ I, 0 < δ i) (hG : ∀ i ∈ I, δ i ≤ dens (G i))
    (hL : ∀ i ∈ I, 0 ≤ L i ∧ L i < 1)
    (hc : ∀ i ∈ I, L i / ((1-s)*(1-L i)) < 1)
    (hK : ∑ i ∈ I, L i / ((1-s)*(1-L i)) ≤ 2)
    (hvar : ∀ i ∈ I, (δ i * L i)^2 * s / (1-s) =
      odds K V d * odds K V (b i) * (δ i * (1-δ i)))
    (hU : ∀ A ∈ F, (∏ i ∈ I, disjAvg d (ind (G i)) A) ≤ U) :
    (∏ i ∈ I, δ i * (1-L i)) ≤ U ∧
    (U ≤ (∏ i ∈ I, δ i * (1-L i)) → ∀ i ∈ I, 0 < L i →
      (∀ A, weight F s A = 0 ∨ weight F s A = 1) ∧
      disjAvg d (weight (G i) (δ i)) - δ i • 1 =
        (-(δ i * L i)/(1-s)) • (weight F s - s • 1)) := by
  let := gr_nonempty hdn
  refine projection_moment I (weight F s) (fun i => disjAvg d (weight (G i) (δ i)))
    s δ L U hs (weight_range hs.1 hF) (weight_avg hs.1 hF) hδ hL hc hK ?_ ?_ ?_
  · intro i hi
    rw [avg_disjAvg (hn i hi), weight_avg (hδ i hi) (hG i hi)]
  · intro i hi
    rw [hvar i hi]
    exact projected_var hd (hb i hi) (hn i hi) (hδ i hi) (hG i hi)
  · intro A hA
    refine le_trans ?_ (hU A (weight_support A hA))
    apply prod_le_prod₀
    · intro i hi
      rw [weight, disjAvg_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (div_nonneg (hδ i hi).le ((hδ i hi).le.trans (hG i hi)))
        (Base.disj_nonneg _ _)
    · intro i hi
      rw [weight, disjAvg_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left (Base.disj_nonneg _ _)
        ((div_le_one ((hδ i hi).trans_le (hG i hi))).mpr (hG i hi))

private lemma projected_same {F G : Finset (Gr K V d)} {s : ℝ}
    (hd : 0 < d) (hn : d+d ≤ finrank K V) (hs : 0 < s)
    (hF : dens F = s) (hG : s ≤ dens G)
    (he : disjAvg d (weight G s) - s • 1 = (-odds K V d) • (ind F - s • 1)) :
    G = F ∧ ind F ∈ points K V d := by
  let := gr_nonempty (show d ≤ finrank K V by omega)
  have ho := odds_pos hd (show d < finrank K V by omega)
  let g := weight G s - s • 1
  have hcenter : avg g = 0 := by
    rw [← ip_one_right]
    unfold g
    rw [ip_sub_left, ip_smul_left, ip_one_right, ip_one_right, Base.avg_one,
      weight_avg hs hG, mul_one, sub_self]
  have hgf : disjAvg d g = (-odds K V d) • Base.center F := by
    rw [Base.center, hF, ← he]
    unfold g
    rw [disjAvg_sub, disjAvg_smul, disjAvg_one hn]
  have hnorm : ip (disjAvg d g) (disjAvg d g) = odds K V d * odds K V d * ip g g := by
    refine le_antisymm (disjAvg_sq hn hd hd hcenter) ?_
    rw [hgf, ip_smul_left, ip_smul_right, Base.center_norm, hF, ← mul_assoc, neg_mul_neg]
    exact mul_le_mul_of_nonneg_left (weight_var hs hG) (mul_self_nonneg _)
  obtain ⟨hp, heig⟩ := disjAvg_sq_eq hn hd hcenter hnorm
  have hgeq : g = Base.center F := smul_right_injective _ (neg_ne_zero.mpr ho.ne')
    (heig.symm.trans hgf)
  rw [hgeq, Base.center, hF] at hp
  have hw : weight G s = ind F := by
    rw [Base.center, hF] at hgeq
    unfold g at hgeq
    simp only [sub_eq_add_neg] at hgeq
    exact add_right_cancel hgeq
  refine ⟨?_, by simpa using (Submodule.add_mem _ hp
      (Submodule.smul_mem (points K V d) s one_mem_layer))⟩
  ext A
  constructor
  · intro ha
    have : 0 < weight G s A := by simpa [weight, ind, ha] using div_pos hs (hs.trans_le hG)
    rw [hw] at this
    by_contra h
    simp [ind,h] at this
  · intro ha
    exact weight_support A (by rw [hw]; simp [ind,ha])

theorem scaled_projection_eq (I : Finset ι) (F : Finset (Gr K V d))
    (G : ι → Finset (Gr K V d)) (s L : ℝ)
    (hI : I.Nonempty) (hd : 0 < d) (hn : d+d ≤ finrank K V)
    (hs : 0 < s ∧ s < 1) (hF : s ≤ dens F) (hG : ∀ i ∈ I, s ≤ dens (G i))
    (hL : 0 < L ∧ L < 1) (hc : L / ((1-s)*(1-L)) < 1)
    (hK : (I.card : ℝ) * (L / ((1-s)*(1-L))) ≤ 2)
    (ho : s * L / (1-s) = odds K V d)
    (hU : ∀ A ∈ F, (∏ i ∈ I, disjAvg d (ind (G i)) A) ≤ (s * (1-L))^I.card) :
    dens F = s ∧ (∀ i ∈ I, G i = F) ∧ ind F ∈ points K V d ∧
      ∀ A ∈ F, disjAvg d (ind F) A = s * (1-L) := by
  have hv : (s * L)^2 * s / (1-s) = odds K V d * odds K V d * (s * (1-s)) := by
    rw [← ho]
    have := sub_pos.mpr hs.2
    field_simp
  have h := (scaled_projection I F (fun _ => d) G s (fun _ => s) (fun _ => L)
    ((s * (1-L))^I.card) hd (by omega) (fun _ _ => hd) (fun _ _ => hn) hs hF
    (fun _ _ => hs.1) hG (fun _ _ => ⟨hL.1.le, hL.2⟩) (fun _ _ => hc)
    (by simpa using hK) (fun _ _ => hv) hU).2 (by simp)
  obtain ⟨i,hi⟩ := hI
  have hw := weight_boolean hs.1 hF (h i hi hL.1).1
  have hF' : dens F = s := by rw [← Base.ind_avg, ← hw, weight_avg hs.1 hF]
  have same (j) (hj : j ∈ I) : G j = F ∧ ind F ∈ points K V d := by
    apply projected_same hd hn hs.1 hF' (hG j hj)
    rw [← ho, ← neg_div, ← hw]
    exact (h j hj hL.1).2
  refine ⟨hF', fun j hj => (same j hj).1, (same i hi).2, ?_⟩
  intro A hA
  have h₁ := (h i hi hL.1).2
  rw [(same i hi).1, hw] at h₁
  have hh := congrFun h₁ A
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    show ind F A = 1 by simp [ind,hA], div_mul_cancel₀ _ (sub_pos.mpr hs.2).ne'] at hh
  linarith
end FT
