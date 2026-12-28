module

public import FixedProof.Locate.Master
public import FixedProof.Locate.Var
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Averages over weighted designs

`ρ` is a weight of mean one. It is `Free` if it does not depend on the arrangement of the packet labels.
-/

open Finset
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ}

/-! ## The 3/2 power -/

section
variable {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ}

lemma pw_tangent {q m : ℝ} (hq : 0 ≤ q) (hm : 0 < m) : pw q ≤ 3 / 4 * (q ^ 2 / √m) + 1 / 4 * pw m := by
  unfold pw
  set a := √q with ha
  set b := √m with hb
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 < b := Real.sqrt_pos.2 hm
  have e1 : q = a ^ 2 := (Real.sq_sqrt hq).symm
  have e2 : m = b ^ 2 := (Real.sq_sqrt hm.le).symm
  rw [e1, e2]
  have h : a ^ 3 * b ≤ 3 / 4 * a ^ 4 + 1 / 4 * b ^ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - a * b), sq_nonneg (a * b - b ^ 2), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a - b), mul_nonneg a0 b0.le]
  have : a ^ 2 * a ≤ (3 / 4 * a ^ 4 + 1 / 4 * b ^ 4) / b := by rw [le_div_iff₀ b0]; linarith
  refine this.trans_eq ?_
  field_simp

/-- Jensen: `𝔼 q^{3/2} ≤ (𝔼 q²)^{3/4}` -/
lemma ex_pw_le (h0 : ∀ ω, 0 ≤ ρ ω) (h1 : 𝔼 ω, ρ ω = 1) {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) {M : ℝ} (hM : 0 ≤ M) (h : 𝔼 ω, ρ ω * q ω ^ 2 ≤ M ^ 2) :
    𝔼 ω, ρ ω * pw (q ω) ≤ pw M := by
  have key : ∀ m : ℝ, M < m → 𝔼 ω, ρ ω * pw (q ω) ≤ pw m := fun m hm => by
    have m0 : 0 < m := hM.trans_lt hm
    calc _ ≤ 𝔼 ω, (3 / 4 / √m * (ρ ω * q ω ^ 2) + 1 / 4 * pw m * ρ ω) := ex_mono fun ω => by
          have := mul_le_mul_of_nonneg_left (pw_tangent (hq ω) m0) (h0 ω)
          refine this.trans_eq ?_; ring
      _ = 3 / 4 / √m * (𝔼 ω, ρ ω * q ω ^ 2) + 1 / 4 * pw m := by rw [ex_add, ex_mul, ex_mul, h1, mul_one]
      _ ≤ 3 / 4 / √m * m ^ 2 + 1 / 4 * pw m := by gcongr; exact h.trans (by gcongr)
      _ = _ := by
        have : m ^ 2 / √m = pw m := by
          unfold pw; rw [div_eq_iff (Real.sqrt_pos.2 m0).ne', mul_assoc, Real.mul_self_sqrt m0.le, sq]
        rw [div_mul_eq_mul_div, mul_div_assoc, this]; ring
  have hc : Continuous pw := by unfold pw; fun_prop
  exact ge_of_tendsto (hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi M)) (Filter.eventually_of_mem self_mem_nhdsWithin key)

end

/-! ## Positions outside the packets -/

/-- the positions outside the packets -/
def np (L : Layout r n d h g) : Finset (Fin n) := (univ.image L.pk)ᶜ

lemma mem_np (L : Layout r n d h g) (x : Fin n) : x ∈ np L ↔ ∀ z, L.pk z ≠ x := by simp [np]

lemma card_np (L : Layout r n d h g) : (np L).card + r * L.k = n ∧ (np L).card < h + g + r := by
  have h1 : (univ.image L.pk).card = r * L.k := by
    rw [card_image_of_injective _ L.pk.injective, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have h2 := card_compl_add_card (univ.image L.pk)
  rw [Fintype.card_fin, h1] at h2
  have := L.few
  exact ⟨h2, by unfold np; omega⟩

lemma sum_pk_add_np (L : Layout r n d h g) (f : Fin n → ℝ) : ∑ z, f (L.pk z) + ∑ x ∈ np L, f x = ∑ x, f x := by
  rw [← sum_image (f := f) (s := univ) L.pk.injective.injOn]; exact sum_add_sum_compl _ _

/-- `Σ c²` over the labels outside the packets -/
def npSq (L : Layout r n d h g) (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := ∑ x ∈ np L, c (σ x) ^ 2

/-- the shift as a linear function of the labels outside the packets -/
lemma shiftR_eq [NeZero r] (L : Layout r n d h g) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) (i : Fin r) (σ : Equiv.Perm (Fin n)) :
    shiftR L c i σ = ∑ x ∈ L.S i, c (σ x) - (∑ x ∈ np L, c (σ x)) / r := by
  have h1 := sum_pk_add_np L fun x => c (σ x)
  rw [Equiv.sum_comp σ c, hc, ← univ_product_univ, sum_product] at h1
  unfold shiftR pmean
  rw [← sum_div]
  have : ∑ p, ∑ j, c (σ (L.pk (p, j))) = -∑ x ∈ np L, c (σ x) := by linarith
  rw [this]; ring

/-- a weight that does not see the arrangement of the packet labels -/
def Free (L : Layout r n d h g) (ρ : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∀ σ σ' : Equiv.Perm (Fin n), (∀ x ∈ np L, σ x = σ' x) → ρ σ = ρ σ'

/-- a design with small variance is rare -/
lemma svar_small [NeZero r] (hr : 3 ≤ r) (L : Layout r n d h g) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hn : (np L).card ≤ r * L.k) (h8 : 8 ≤ r * L.k)
    {ρ : Equiv.Perm (Fin n) → ℝ} (h0 : ∀ σ, 0 ≤ ρ σ) (h1 : 𝔼 σ, ρ σ = 1) (hf : Free L ρ) :
    𝔼 σ, ρ σ * (if svar L c σ < 1 / (4 * r ^ 2) then 1 else 0) ≤ (16 * r + 64) * γ ^ 2 + 4 * 𝔼 σ, ρ σ * npSq L c σ := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  -- extension of a permutation of the packet positions
  let ex : Equiv.Perm (Fin L.k × Fin r) → Equiv.Perm (Fin n) := fun π => π.viaFintypeEmbedding L.pk
  have ex1 : ∀ π z, ex π (L.pk z) = L.pk (π z) := fun π z => Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  have ex2 : ∀ π, ∀ x ∈ np L, ex π x = x := fun π x hx => Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
    rw [mem_np] at hx; rintro ⟨z, hz⟩; exact hx z hz)
  set G : Equiv.Perm (Fin n) → ℝ := fun σ => if svar L c σ < 1 / (4 * r ^ 2) then 1 else 0 with hG
  have step : 𝔼 σ, ρ σ * G σ = 𝔼 σ, ρ σ * 𝔼 π, G (σ * ex π) := by
    have : ∀ π, 𝔼 σ, ρ σ * G σ = 𝔼 σ, ρ σ * G (σ * ex π) := fun π => by
      refine (Fintype.expect_equiv (Equiv.mulRight (ex π)) _ _ fun σ => ?_).symm
      change ρ σ * G (σ * ex π) = ρ (σ * ex π) * G (σ * ex π)
      rw [hf σ (σ * ex π) fun x hx => by rw [Equiv.Perm.mul_apply, ex2 π x hx]]
    calc _ = 𝔼 _π : Equiv.Perm (Fin L.k × Fin r), 𝔼 σ, ρ σ * G σ := (Fintype.expect_const _).symm
      _ = 𝔼 π : Equiv.Perm (Fin L.k × Fin r), 𝔼 σ, ρ σ * G (σ * ex π) := expect_congr rfl fun π _ => this π
      _ = 𝔼 σ, 𝔼 π : Equiv.Perm (Fin L.k × Fin r), ρ σ * G (σ * ex π) := expect_comm _ _ _
      _ = _ := expect_congr rfl fun σ _ => ex_mul _ _
  have γ2 : 0 ≤ (16 * (r : ℝ) + 64) * γ ^ 2 := by positivity
  have pt : ∀ σ, 𝔼 π, G (σ * ex π) ≤ (16 * r + 64) * γ ^ 2 + 4 * npSq L c σ := fun σ => by
    have B0 : 0 ≤ npSq L c σ := sum_nonneg fun _ _ => sq_nonneg _
    have G1 : 𝔼 π, G (σ * ex π) ≤ 1 := ex_le fun π => by simp only [hG]; split <;> norm_num
    by_cases hB : npSq L c σ ≤ 1 / 4
    · have cardA : Fintype.card (Fin L.k × Fin r) = r * L.k := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
      have z := zsum_small hr h01 (b := fun z => c (σ (L.pk z))) (γ := γ) (fun z => hc.le _) (by rw [cardA]; exact h8) (by
        rw [cardA]
        have e1 := sum_pk_add_np L fun x => c (σ x)
        have e2 := sum_pk_add_np L fun x => c (σ x) ^ 2
        rw [Equiv.sum_comp σ c, hc.sum] at e1
        rw [Equiv.sum_comp σ fun x => c x ^ 2, hc.norm] at e2
        have e3 : (∑ x ∈ np L, c (σ x)) ^ 2 ≤ (np L).card * npSq L c σ := sq_sum_le_card_mul_sum_sq
        have K0 : (0 : ℝ) < ((r * L.k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r * L.k)
        have e4 : (∑ z, c (σ (L.pk z))) ^ 2 / ((r * L.k : ℕ) : ℝ) ≤ npSq L c σ := by
          rw [div_le_iff₀ K0, show ∑ z, c (σ (L.pk z)) = -∑ x ∈ np L, c (σ x) by linarith, neg_sq]
          refine e3.trans ?_
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) B0
        have e5 : ∑ z, c (σ (L.pk z)) ^ 2 = 1 - npSq L c σ := by unfold npSq; linarith
        rw [e5]; linarith)
      refine le_trans (ex_mono fun π => ?_) (z.trans (by linarith))
      have s1 := svar_ge L c (σ * ex π) h01
      have s2 : ∑ p, (c ((σ * ex π) (L.pk (p, i0))) - c ((σ * ex π) (L.pk (p, i1)))) ^ 2 = zsum r i0 i1 fun z => c (σ (L.pk (π z))) := by
        unfold zsum; simp only [Equiv.Perm.mul_apply, ex1]
      rw [s2] at s1
      simp only [hG]
      by_cases hz : zsum r i0 i1 (fun z => c (σ (L.pk (π z)))) < 1 / (2 * r)
      · rw [if_pos hz]; split <;> norm_num
      · rw [if_neg hz, if_neg]
        rw [not_lt] at hz ⊢
        refine le_trans ?_ s1
        rw [le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) hz
        field_simp; norm_num
    · push Not at hB; linarith
  rw [step]
  calc _ ≤ 𝔼 σ, ρ σ * ((16 * r + 64) * γ ^ 2 + 4 * npSq L c σ) := ex_mono fun σ => mul_le_mul_of_nonneg_left (pt σ) (h0 σ)
    _ = _ := by
      have : ∀ σ, ρ σ * ((16 * r + 64) * γ ^ 2 + 4 * npSq L c σ) = (16 * r + 64) * γ ^ 2 * ρ σ + 4 * (ρ σ * npSq L c σ) := fun σ => by ring
      rw [expect_congr rfl fun σ _ => this σ, ex_add, ex_mul, ex_mul, h1, mul_one]

/-- bad designs are rare -/
lemma bad_le [NeZero r] (hr : 3 ≤ r) (L : Layout r n d h g) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hn : (np L).card ≤ r * L.k) (h8 : 8 ≤ r * L.k)
    {ρ : Equiv.Perm (Fin n) → ℝ} (h0 : ∀ σ, 0 ≤ ρ σ) (h1 : 𝔼 σ, ρ σ = 1) (hf : Free L ρ) {κ : ℝ} (hκ : 0 < κ) :
    𝔼 σ, ρ σ * bad L c (1 / (4 * r ^ 2)) κ σ ≤ (16 * r + 64) * γ ^ 2 + 4 * 𝔼 σ, ρ σ * npSq L c σ + (∑ i, 𝔼 σ, ρ σ * shiftR L c i σ ^ 2) / κ ^ 2 := by
  have h2 := svar_small hr L hc hn h8 h0 h1 hf
  have pt : ∀ σ, bad L c (1 / (4 * r ^ 2)) κ σ ≤ (if svar L c σ < 1 / (4 * r ^ 2) then 1 else 0) + (∑ i, shiftR L c i σ ^ 2) / κ ^ 2 := fun σ => by
    have s0 : 0 ≤ (∑ i, shiftR L c i σ ^ 2) / κ ^ 2 := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    unfold bad
    split
    · split <;> linarith
    · rename_i hb
      split
      · linarith
      · rename_i hs
        rw [not_and_or] at hb
        have hb := hb.resolve_left fun h => hs (not_le.1 h)
        push Not at hb
        obtain ⟨i, hi⟩ := hb
        have : κ ^ 2 ≤ ∑ i, shiftR L c i σ ^ 2 := by
          refine le_trans ?_ (single_le_sum (f := fun i => shiftR L c i σ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
          rw [← sq_abs (shiftR L c i σ)]; gcongr
        rw [zero_add, one_le_div (by positivity)]; exact this
  calc _ ≤ 𝔼 σ, (ρ σ * (if svar L c σ < 1 / (4 * r ^ 2) then 1 else 0) + 1 / κ ^ 2 * ∑ i, ρ σ * shiftR L c i σ ^ 2) := ex_mono fun σ => by
        refine (mul_le_mul_of_nonneg_left (pt σ) (h0 σ)).trans_eq ?_
        rw [← mul_sum]; ring
    _ = _ + 1 / κ ^ 2 * ∑ i, 𝔼 σ, ρ σ * shiftR L c i σ ^ 2 := by rw [ex_add, ex_mul, expect_sum_comm]
    _ ≤ _ := by rw [one_div_mul_eq_div]; linarith

end Locate
