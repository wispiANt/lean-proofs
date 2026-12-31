module
public import AsymmetricCovering.PrefixFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Embed the label alphabet in a slightly larger ring. -/
@[expose] public section
namespace AsymmetricCovering.Prefix
open Finset
noncomputable section

variable {t L : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def Labeling (t : ℕ) (η : ℝ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ (1+η)*t/2 ∧
    ∃ f : Word t → Fin L,
      (1-3*η)*(t:ℝ)/2 * 2^t ≤ ∑ x, ((upLabels f x).card:ℝ)

theorem label_embed {K : Type} [DecidableEq K] (e : Fin L ↪ K) (f : Word t → Fin L)
    (x : Word t) :
    (upLabels (e ∘ f) x).card = (upLabels f x).card := by
  have h : upLabels (e ∘ f) x = (upLabels f x).image e := by
    unfold upLabels; rw [image_image]; rfl
  rw [h,card_image_of_injective _ e.injective]

theorem size_bounds {K : Type} [DecidableEq K] [Fintype K] [Nonempty K] [CommRing K]
    {η : ℝ} (ht : 0 < t) (hη : 0 < η) (hu : η < 1/4)
    (m : ℕ) (f : Word t → K)
    (hf : (1-3*η)*(t:ℝ)/2 * 2^t ≤ ∑ x, ((upLabels f x).card:ℝ))
    (hk : (Fintype.card K:ℝ) ≤ (1+η)*t/2 + m.factorial) :
    (1-3*η)*t/2 ≤ (Fintype.card K:ℝ) ∧
    (1-3*η)/(1+η+2*m.factorial/t) ≤ labelMean f := by
  have ht' : (0:ℝ) < t := by positivity
  have hη' : 0 < 1-3*η := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^t by positivity)
    refine hf.trans ?_
    have h := sum_le_sum (s := univ) fun x _ =>
      (show ((upLabels f x).card:ℝ) ≤ Fintype.card K from Nat.cast_le.mpr (card_le_univ _))
    simpa [Word,mul_comm] using h
  · unfold labelMean
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ hf
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk
      (by positivity)) hη'.le)
    exact le_of_eq (by field_simp)

omit [DecidableEq D] in
theorem price_bound (A : Finset (Finset D)) (R : ℕ) {η : ℝ} (ht : 0 < t)
    (hm : 0 < Fintype.card D) (hu : η < 1/4) {q : ℝ} (hq : (1-3*η)*t/2 ≤ q) :
    A.card / (2^Fintype.card D * q^R) ≤
      2^R * norm A R / (((Fintype.card D * t : ℕ):ℝ)^R * (1-3*η)^R) := by
  have hη : 0 < 1-3*η := by linarith
  unfold norm
  rw [Nat.cast_mul]
  refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq R) (by positivity))) ?_
  rw [div_pow,mul_pow,mul_pow]
  exact le_of_eq (by field_simp)

theorem family (A : Finset (Finset D)) (R : ℕ) {η : ℝ}
    (hm : 0 < Fintype.card D) (ht : 0 < t) (hη : 0 < η) (hu : η < 1/4)
    (h : Labeling t η) :
    PrefixFamily (Fintype.card D*t) R
      (2^R * norm A R / (((Fintype.card D*t : ℕ):ℝ)^R * (1-3*η)^R))
      (slack (Fintype.card D) (error A R) η t) := by
  obtain ⟨L,hL,hL',f,hf⟩ := h
  obtain ⟨q,hq,hl,hq',hv⟩ := lift_modulus (Fintype.card D) L hL
  let : NeZero q := ⟨by omega⟩
  let e : Fin L ↪ ZMod q := (Fin.castLEEmb hl).trans
    (Fintype.equivFinOfCardEq (ZMod.card q)).symm.toEmbedding
  let v : D → ZMod q := fun i => ((Fintype.equivFin D i).val : ZMod q)
  have hv' : ∀ i j, i ≠ j → IsUnit (v j - v i) := fun i j h =>
    hv _ _ ((Fintype.equivFin D).injective.ne h)
  have hk : (Fintype.card (ZMod q):ℝ) ≤ (1+η)*t/2 + (Fintype.card D).factorial := by
    rw [ZMod.card]
    exact le_trans (by exact_mod_cast hq' : (q:ℝ) ≤ L + ((Fintype.card D).factorial:ℝ))
      (add_le_add_left hL' _)
  obtain ⟨hlo,hmean⟩ := size_bounds ht hη hu (Fintype.card D) (e ∘ f)
    (by simp_rw [label_embed]; exact hf) hk
  refine raw_family ht A (e ∘ f) v hv' R _ _ (price_bound A R ht hm hu hlo) ?_
  unfold slack
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hmean _) (Nat.cast_nonneg _)) _

end
end AsymmetricCovering.Prefix
