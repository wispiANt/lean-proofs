module

public import FT.SpectrumDefs

@[expose] public section

/-! Expanding disjointness in the containment filtration, without Möbius inversion. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {a j : ℕ}

def away (a : ℕ) (S : Submodule K V) (A : Gr K V a) : ℝ :=
  if Disjoint A.val S then 1 else 0

def leading (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => -(q^i) * leading q i

omit [Fintype K] in
lemma layer_mul_inc (P : Gr K V 1) {f : Gr K V a → ℝ} (hf : f ∈ layer K V a j) :
    f * inc a P.val ∈ layer K V a (j+1) := by
  induction hf using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨S,hS,rfl⟩ := hs
    have he : inc a S * inc a P.val = inc a (S ⊔ P.val) := by
      ext
      simp [inc, sup_le_iff, ite_and]
      split_ifs <;> rfl
    rw [he]
    apply inc_mem_layer
    have := Submodule.finrank_sup_add_finrank_inf_eq S P.val
    rw [P.property] at this
    omega
  | zero => simp
  | add f g _ _ hf hg =>
    rw [add_mul]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hf

section
variable (cnt : ∀ S : Submodule K V,
    ((inside 1 S).card : ℝ) = qnum (Fintype.card K) (finrank K S))
include cnt

lemma outside_count {S R : Submodule K V} (hRS : R ≤ S) :
    (((inside 1 S \ inside 1 R).card) : ℝ) =
      qnum (Fintype.card K) (finrank K S) - qnum (Fintype.card K) (finrank K R) := by
  have hsub : inside 1 R ⊆ inside 1 S := by
    simp only [inside, subset_iff, mem_filter, mem_univ, true_and]
    exact fun _ h => h.trans hRS
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), cnt, cnt]

lemma away_step {S R : Submodule K V} (hRS : R ≤ S) (hs : finrank K S = finrank K R + 1)
    (a : ℕ) : away a S = away a R -
      ∑ P ∈ inside 1 S \ inside 1 R, away a R * inc a P.val := by
  ext A
  rw [Pi.sub_apply, sum_apply]
  by_cases hr : Disjoint A.val R
  · have hsr : A.val ⊓ R = ⊥ := hr.eq_bot
    have hsum : (∑ P ∈ inside 1 S \ inside 1 R, (away a R * inc a P.val) A) =
        qnum (Fintype.card K) (finrank K (A.val ⊓ S : Submodule K V)) := by
      have he : ((inside 1 S \ inside 1 R).filter (fun P => P.val ≤ A.val)) =
          inside 1 (A.val ⊓ S) \ inside 1 (A.val ⊓ R) := by
        ext P
        simp [inside, le_inf_iff]
        tauto
      simp only [Pi.mul_apply, away, ite_eq_left hr, one_mul, inc, ← sum_filter]
      rw [he, sum_const, nsmul_eq_mul, mul_one, outside_count cnt (inf_le_inf_left _ hRS)]
      rw [Submodule.finrank_eq_zero.mpr hsr, qnum_zero, sub_zero]
    rw [hsum, away, away, ite_eq_left hr]
    split
    next h => rw [Submodule.finrank_eq_zero.mpr h.eq_bot, qnum_zero, sub_zero]
    next h =>
      have hlt : finrank K (A.val ⊓ S : Submodule K V) ≠ 0 :=
        fun he => h (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp he))
      have hm := Submodule.finrank_mono
        (sup_le (inf_le_right : A.val ⊓ S ≤ S) hRS)
      have hh := Submodule.finrank_sup_add_finrank_inf_eq (A.val ⊓ S) R
      rw [inf_assoc, inf_eq_right.mpr hRS, hsr, finrank_bot] at hh
      have hone : finrank K (A.val ⊓ S : Submodule K V) = 1 := by omega
      rw [hone, qnum_one (by linarith [card_ge_two K]), sub_self]
  · have h : ¬ Disjoint A.val S := fun h => hr (h.mono_right hRS)
    simp [away, hr, h]

variable (below : ∀ (S : Submodule K V) (i : ℕ), i ≤ finrank K S →
    ∃ R : Submodule K V, R ≤ S ∧ finrank K R = i)
include below

lemma away_leading {S : Submodule K V} (hS : finrank K S = j) (a : ℕ) :
    away a S - leading (Fintype.card K) j • inc a S ∈ layer K V a (j-1) := by
  induction j generalizing S with
  | zero =>
    have e := Submodule.finrank_eq_zero.mp hS
    subst S
    have he : away a (⊥ : Submodule K V) = 1 := by ext; simp [away]
    simp [leading, he]
  | succ j ih =>
    obtain ⟨R, hR, hr⟩ := below S j (by omega)
    let c := leading (Fintype.card K) j
    have hd : away a R - c • inc a R ∈ layer K V a (j-1) := ih hr
    have hd' : away a R ∈ layer K V a j := by
      have h := Submodule.add_mem _ (layer_mono (Nat.sub_le j 1) hd)
        (Submodule.smul_mem _ c (inc_mem_layer a hr.le))
      rwa [sub_add_cancel] at h
    let L := inside 1 S \ inside 1 R
    have hcount : (L.card : ℝ) = (Fintype.card K : ℝ)^j := by
      have hq : 1 < (Fintype.card K : ℝ) := by linarith [card_ge_two K]
      unfold L
      rw [outside_count cnt hR, hS, hr, qnum_add hq, qnum_one hq]
      ring
    have hterms : (∑ P ∈ L, (away a R * inc a P.val - c • inc a S)) ∈ layer K V a j := by
      apply Submodule.sum_mem
      intro P hP
      have hp : P.val ≤ S ∧ ¬ P.val ≤ R := by simpa [L, inside] using hP
      have hjoin : R ⊔ P.val = S := by
        have lt : R < R ⊔ P.val := lt_of_le_of_ne le_sup_left
          (fun e => hp.2 (e.symm ▸ (le_sup_right : P.val ≤ R ⊔ P.val)))
        exact Submodule.eq_of_le_of_finrank_eq (sup_le hR hp.1)
          (le_antisymm (Submodule.finrank_mono (sup_le hR hp.1))
            (by have := Submodule.finrank_lt_finrank_of_lt lt; omega))
      have hinc : inc a R * inc a P.val = inc a S := by
        rw [← hjoin]
        ext
        simp [inc, sup_le_iff, ite_and]
        split_ifs <;> rfl
      have hm : (away a R - c • inc a R) * inc a P.val ∈ layer K V a j := by
        cases j with
        | zero =>
          have he := Submodule.finrank_eq_zero.mp hr
          have he' : away a R = 1 := by ext; simp [away, he]
          rw [he', he]; simp [c, leading]
        | succ j => exact layer_mul_inc P hd
      rwa [sub_mul, smul_mul_assoc, hinc] at hm
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcount, smul_smul] at hterms
    rw [away_step cnt hR (by omega), leading, neg_mul, neg_smul, sub_neg_eq_add,
      sub_add]
    exact Submodule.sub_mem _ hd' hterms
end
end FT
