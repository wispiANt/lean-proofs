module

public import Mathlib
public import SquareDifference.Vendor.Sarkozy

@[expose] public section

/-!
# Finite Sárközy from the Furstenberg–Sárközy theorem

`Alweiss.finite_sarkozy`: for every `δ > 0` there is `M` such that every `A ⊆ range N`, `N ≥ M`,
with `δ N ≤ |A|` contains `a, a + d²` with `d > 0`.

Proof by contraposition. If it fails for `δ`, then arbitrarily long intervals carry dense sets with
no square difference. `extend` adds one such set (minus everything below a strict upper bound of the
old set `S` and minus `S + d²`, `d ≤ √N`) to `S`, keeping density `≥ δ/2` below the new `N`.
Iterating gives one infinite set of upper density `≥ δ/2` with no square difference, contradicting
`MathlibExt.Combinatorics.Additive.SarkozyWanted.furstenberg_sarkozy` (vendored from ATLAS,
`SquareDifference.Vendor.Sarkozy`).
-/

namespace Alweiss

open Finset

/-- No two members differ by a positive square. -/
def SqDiffFree (T : Finset ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ d : ℕ, 0 < d → b ≠ a + d * d

/-- The negation of the finite statement at density `δ`, in usable form. -/
def Counter (δ : ℝ) : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ A : Finset ℕ, A ⊆ range N ∧ δ * (N : ℝ) ≤ A.card ∧ SqDiffFree A

/-- **Extension lemma.** Under `Counter δ`, every finite `S` extends to `T ⊇ S` with at least
`δ/2 · N` members below some `N ≥ M`; square-difference freeness is preserved. -/
theorem extend {δ : ℝ} (hδ : 0 < δ) (hC : Counter δ) (S : Finset ℕ) (M : ℕ) :
    ∃ N : ℕ, ∃ T : Finset ℕ, M ≤ N ∧ S ⊆ T ∧ (SqDiffFree S → SqDiffFree T) ∧
      δ / 2 * (N : ℝ) ≤ ((T.filter (· < N)).card : ℝ) := by
  set K := S.card with hK
  set B := S.sup id + 1 with hB
  obtain ⟨L, hL⟩ := exists_nat_gt (8 * (K : ℝ) / δ)
  obtain ⟨P, hP⟩ := exists_nat_gt ((8 * (K : ℝ) + 4 * (B : ℝ)) / δ)
  obtain ⟨N, hMN, A, hAN, hAc, hAf⟩ := hC (max M (max (L * L) P))
  have hLLN : L * L ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hMN)
  have hPN : P ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMN)
  set s := Nat.sqrt N with hs
  set R : Finset ℕ := (S ×ˢ range (s + 1)).image (fun p => p.1 + p.2 * p.2) with hR
  set A' : Finset ℕ := (A \ range B) \ R with hA'
  refine ⟨N, S ∪ A', le_trans (le_max_left _ _) hMN, subset_union_left, ?_, ?_⟩
  · -- square-difference freeness
    intro hS
    unfold SqDiffFree at hS ⊢
    intro a ha b hb d hd hbd
    have hBa : ∀ x ∈ A', B ≤ x ∧ x ∈ A ∧ x ∉ R := by
      intro x hx
      rw [hA', mem_sdiff, mem_sdiff, mem_range, not_lt] at hx
      exact ⟨hx.1.2, hx.1.1, hx.2⟩
    have hSB : ∀ x ∈ S, x < B := fun x hx => Nat.lt_succ_of_le (le_sup (f := id) hx)
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hS a ha b hb d hd hbd
    · -- a old, b new: b = a + d² < N puts b in R
      obtain ⟨-, hbA, hbR⟩ := hBa b hb
      have hbN : b < N := mem_range.mp (hAN hbA)
      have hdd : d * d ≤ N := by
        rw [hbd] at hbN; exact le_trans (Nat.le_add_left _ _) hbN.le
      have hds : d ≤ s := Nat.le_sqrt.mpr hdd
      apply hbR
      rw [hR]
      exact mem_image.mpr ⟨(a, d), mem_product.mpr ⟨ha, mem_range.mpr (by omega)⟩, hbd.symm⟩
    · -- a new, b old: b = a + d² ≥ a ≥ B > b
      have h1 := (hBa a ha).1
      have h2 := hSB b hb
      have : a ≤ b := by rw [hbd]; exact Nat.le_add_right _ _
      omega
    · unfold SqDiffFree at hAf
      exact hAf a (hBa a ha).2.1 b (hBa b hb).2.1 d hd hbd
  · -- density
    have hcardR : R.card ≤ K * (s + 1) := by
      calc R.card ≤ (S ×ˢ range (s + 1)).card := card_image_le
        _ = K * (s + 1) := by rw [card_product, card_range]
    have e1 : A.card ≤ (A \ range B).card + B := by
      have := card_le_card_sdiff_add_card (s := A) (t := range B)
      rwa [card_range] at this
    have e2 : (A \ range B).card ≤ A'.card + R.card := card_le_card_sdiff_add_card
    have e1R : (A.card : ℝ) ≤ (A \ range B).card + B := by exact_mod_cast e1
    have e2R : ((A \ range B).card : ℝ) ≤ A'.card + R.card := by exact_mod_cast e2
    have hRR : (R.card : ℝ) ≤ K * (s + 1) := by exact_mod_cast hcardR
    have hsub : A' ⊆ (S ∪ A').filter (· < N) := by
      intro x hx
      have hx' := hx
      rw [hA'] at hx'
      have hxA : x ∈ A := (mem_sdiff.mp (mem_sdiff.mp hx').1).1
      exact mem_filter.mpr ⟨mem_union_right _ hx, mem_range.mp (hAN hxA)⟩
    have hA'le : (A'.card : ℝ) ≤ ((S ∪ A').filter (· < N)).card := by
      exact_mod_cast card_le_card hsub
    -- arithmetic
    have hLs : L ≤ s := Nat.le_sqrt.mpr hLLN
    have hLsN : L * s ≤ N := le_trans (Nat.mul_le_mul_right _ hLs) (Nat.sqrt_le N)
    have hLsNR : (L : ℝ) * s ≤ N := by exact_mod_cast hLsN
    have h8K : 8 * (K : ℝ) < L * δ := (div_lt_iff₀ hδ).mp hL
    have hPδ : 8 * (K : ℝ) + 4 * B < P * δ := (div_lt_iff₀ hδ).mp hP
    have hPNR : (P : ℝ) ≤ N := by exact_mod_cast hPN
    have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hKs : 8 * ((K : ℝ) * s) ≤ δ * N := by
      have i1 : (8 * (K : ℝ)) * s ≤ (L * δ) * s := mul_le_mul_of_nonneg_right h8K.le hsR
      have i2 : δ * ((L : ℝ) * s) ≤ δ * N := mul_le_mul_of_nonneg_left hLsNR hδ.le
      nlinarith
    have hKB : 8 * (K : ℝ) + 4 * B ≤ δ * N := by
      have : (P : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right hPNR hδ.le
      linarith
    nlinarith

/-- `n`-fold iteration of a growth step starting from the empty set. -/
def iter (f : Finset ℕ → ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | i + 1 => f (iter f i) (i + 1)

theorem iter_mono (f : Finset ℕ → ℕ → Finset ℕ) (hf : ∀ S M, S ⊆ f S M) {i j : ℕ} (h : i ≤ j) :
    iter f i ⊆ iter f j := by
  induction j, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih => exact ih.trans (hf _ _)

/-- **Finite Sárközy**, derived from ATLAS's infinite Furstenberg–Sárközy theorem. -/
theorem finite_sarkozy :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → δ * (N : ℝ) ≤ A.card →
      ∃ a b d : ℕ, a ∈ A ∧ b ∈ A ∧ 0 < d ∧ b = a + d * d := by
  intro δ hδ
  by_contra hno
  have hC : Counter δ := by
    unfold Counter
    intro M
    by_contra hM
    apply hno
    refine ⟨M, fun N hN A hA hc => ?_⟩
    by_contra hx
    exact hM ⟨N, hN, A, hA, hc, fun a ha b hb d hd hbd => hx ⟨a, b, d, ha, hb, hd, hbd⟩⟩
  choose Nf Tf hMN hST hSF hcard using extend hδ hC
  have hfree : ∀ i, SqDiffFree (iter Tf i) := by
    intro i
    induction i with
    | zero => intro a ha; simp [iter] at ha
    | succ i ih => exact hSF (iter Tf i) (i + 1) ih
  let U : Set ℕ := {n | ∃ i, n ∈ iter Tf i}
  have hdens : ∃ γ : ℝ, 0 < γ ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
      γ * (N : ℝ) ≤ ((MathlibExt.Combinatorics.Additive.SarkozyWanted.initialSegmentCount U N : ℕ) : ℝ) := by
    refine ⟨δ / 2, by linarith, fun M => ⟨Nf (iter Tf M) (M + 1), ?_, ?_⟩⟩
    · exact le_trans (Nat.le_succ M) (hMN _ _)
    · refine le_trans (hcard _ _) ?_
      have hsub : (Tf (iter Tf M) (M + 1)).filter (· < Nf (iter Tf M) (M + 1)) ⊆
          by classical exact (range (Nf (iter Tf M) (M + 1))).filter (fun n => n ∈ U) := by
        classical
        intro x hx
        rw [mem_filter] at hx
        exact mem_filter.mpr ⟨mem_range.mpr hx.2, ⟨M + 1, hx.1⟩⟩
      have hc := card_le_card hsub
      exact_mod_cast hc
  obtain ⟨a, b, k, ⟨i, ha⟩, ⟨j, hb⟩, hk, -, hab⟩ :=
    MathlibExt.Combinatorics.Additive.SarkozyWanted.furstenberg_sarkozy U hdens
  have ha' := iter_mono Tf hST (le_max_left i j) ha
  have hb' := iter_mono Tf hST (le_max_right i j) hb
  exact hfree (max i j) a ha' b hb' k hk hab

end Alweiss
