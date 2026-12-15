module

public import Mathlib
public import ErdosRothschild.Statement

@[expose] public section

/-!
# Red stars from `PerfectRed` on the canonical host

For `δ ≤ 1/(2r)` and `n = L + Σ m ≥ 4r² + 1` with `L ≤ 2r`, every colouring of `ErdosRothschild.host L m`
satisfying `ErdosRothschild.PerfectRed r δ` sends every small vertex `⟨none, x⟩` all-red to some whole large
part `some i`.
The witness block supplied by `PerfectRed` for `⟨none, x⟩` has size greater than `n/(2r) > 2r ≥ L`.
It meets a large part and contains that entire part by coarsening. Every vertex of that part is adjacent
to `⟨none, x⟩`. The proof does not use which block contains the small part.
-/

namespace ErdosRothschild.RedBlock

open SimpleGraph ErdosRothschild

variable {r : ℕ}

/-- The vertex type of the host. -/
abbrev HV (L : ℕ) (m : Fin r → ℕ) := Σ o : Option (Fin r), Fin (sz L m o)

theorem host_adj {L : ℕ} {m : Fin r → ℕ} {u v : HV L m} : (host L m).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

/-- The displayed red-star property: every small vertex is all-red to some whole large part. -/
def RedStars {L : ℕ} {m : Fin r → ℕ} (χ : (host L m).EdgeLabeling (Fin 2)) : Prop :=
  ∀ x : Fin L, ∃ i : Fin r, ∀ (y : Fin (m i)) (h : (host L m).Adj ⟨none, x⟩ ⟨some i, y⟩),
    χ ⟨s(⟨none, x⟩, ⟨some i, y⟩), h⟩ = 0

/-- A set of vertices with more than `L` elements meets a large part. -/
theorem exists_large_of_card {L : ℕ} {m : Fin r → ℕ} (Z : HV L m → Fin (r + 1)) (b : Fin (r + 1))
    (hb : L < Nat.card {v // Z v = b}) : ∃ v : HV L m, Z v = b ∧ v.1 ≠ none := by
  by_contra hne
  push Not at hne
  have h1 : Nat.card {v // Z v = b} ≤ Nat.card {x : HV L m // x.1 = none} :=
    Nat.card_le_card_of_injective (fun v => ⟨v.1, hne v.1 v.2⟩)
      (fun a c h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  have h2 : Nat.card {x : HV L m // x.1 = none} = L := by
    rw [Nat.card_congr (Equiv.sigmaSubtype none), Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  omega

/-- The red block of each vertex has more than `L` vertices once `n ≥ 4r² + 1`, `L ≤ 2r`, `δ ≤ 1/(2r)`. -/
theorem lt_card_block {L : ℕ} {m : Fin r → ℕ} (hr : 1 ≤ r) (hL : L ≤ 2 * r)
    (hn : 4 * r ^ 2 + 1 ≤ L + ∑ i, m i) {δ : ℝ} (hδ : δ ≤ 1 / (2 * r)) (Z : HV L m → Fin (r + 1))
    (hdev : (∑ i : Fin r, |(Nat.card {x // Z x = i.succ} : ℝ) - (Fintype.card (HV L m) : ℝ) / r|) <
      δ * Fintype.card (HV L m)) (j : Fin r) : L < Nat.card {v // Z v = j.succ} := by
  by_contra hle
  push Not at hle
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = (Fintype.card (HV L m) : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (Nat.card {v // Z v = j.succ} : ℝ) := ⟨_, rfl⟩
  rw [← hn_def] at hdev
  have rpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt rpos
  have hnr : (4 * (r : ℝ) ^ 2 + 1) ≤ n := by
    rw [hn_def, card_host]; exact_mod_cast hn
  have hn0 : 0 ≤ n := by rw [hn_def]; positivity
  have hc : c ≤ 2 * r := by
    have h1 : (Nat.card {v // Z v = j.succ} : ℝ) ≤ L := by exact_mod_cast hle
    have h2 : (L : ℝ) ≤ 2 * r := by exact_mod_cast hL
    rw [hc_def]; linarith
  have hone : |c - n / r| ≤ ∑ i : Fin r, |(Nat.card {x // Z x = i.succ} : ℝ) - n / r| := by
    rw [hc_def]
    exact Finset.single_le_sum (f := fun i : Fin r => |(Nat.card {x // Z x = i.succ} : ℝ) - n / r|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have habs := neg_abs_le (c - n / r)
  have hδn : δ * n ≤ 1 / (2 * r) * n := mul_le_mul_of_nonneg_right hδ hn0
  have e1 : n / r = n * (r : ℝ)⁻¹ := div_eq_mul_inv _ _
  have e2 : 1 / (2 * (r : ℝ)) * n = n * (r : ℝ)⁻¹ / 2 := by rw [one_div, mul_inv]; ring
  have h3 : n * (r : ℝ)⁻¹ < 4 * r := by linarith
  have h4 : n * (r : ℝ)⁻¹ * r < 4 * r * r := mul_lt_mul_of_pos_right h3 rpos
  rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one] at h4
  nlinarith

/-- **Pointwise red stars** (reusable form, explicit constants `δ ≤ 1/(2r)`, `N = 4r² + 1`). -/
theorem redStars_of_perfectRed {L : ℕ} {m : Fin r → ℕ} (hr : 1 ≤ r) (hL : L ≤ 2 * r)
    (hn : 4 * r ^ 2 + 1 ≤ L + ∑ i, m i) {δ : ℝ} (hδ : δ ≤ 1 / (2 * r))
    (χ : (host L m).EdgeLabeling (Fin 2)) (hχ : PerfectRed r δ (host L m) χ) : RedStars χ := by
  obtain ⟨Z, hZ, hdev, hred⟩ := hχ
  intro x
  obtain ⟨j, hj⟩ := hred ⟨none, x⟩
  obtain ⟨⟨o, a⟩, hv, ho⟩ :=
    exists_large_of_card Z j.succ (lt_card_block hr hL hn hδ Z hdev j)
  obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.mp ho
  refine ⟨i, fun y h => hj _ h ?_⟩
  rw [← hv]
  exact hZ _ _ (fun hadj => (host_adj.1 hadj) rfl)

/-- **Cardinality corollary** (explicit constants): for any predicate `P` implied on valid colourings by the
red-star property, the valid `PerfectRed` colourings are at most the `P` colourings (subtype injection). -/
theorem card_le_of_redStars {L : ℕ} {m : Fin r → ℕ} (hr : 1 ≤ r) (hL : L ≤ 2 * r)
    (hn : 4 * r ^ 2 + 1 ≤ L + ∑ i, m i) {δ : ℝ} (hδ : δ ≤ 1 / (2 * r)) (k : ℕ)
    (P : (host L m).EdgeLabeling (Fin 2) → Prop) (hP : ∀ χ, Valid k χ → RedStars χ → P χ) :
    Nat.card {χ : (host L m).EdgeLabeling (Fin 2) // Valid k χ ∧ PerfectRed r δ (host L m) χ} ≤
      Nat.card {χ : (host L m).EdgeLabeling (Fin 2) // P χ} :=
  Nat.card_le_card_of_injective
    (fun χ => ⟨χ.1, hP χ.1 χ.2.1 (redStars_of_perfectRed hr hL hn hδ χ.1 χ.2.2)⟩)
    (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))

/-- **Red-star target**: for `r ≥ 2` there are `δ > 0` and `N` such that, on every host `L, m` with
`2 ≤ L ≤ 2r`, `L ≤ m i` and `N ≤ L + Σ m`, every `PerfectRed r δ` colouring has red stars at every small vertex. -/
theorem red_star_target (hr : 2 ≤ r) : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (L : ℕ) (m : Fin r → ℕ),
    2 ≤ L → L ≤ 2 * r → (∀ i, L ≤ m i) → N ≤ L + ∑ i, m i →
    ∀ χ : (host L m).EdgeLabeling (Fin 2), PerfectRed r δ (host L m) χ →
      ∀ x : Fin L, ∃ i : Fin r, ∀ (y : Fin (m i)) (h : (host L m).Adj ⟨none, x⟩ ⟨some i, y⟩),
        χ ⟨s(⟨none, x⟩, ⟨some i, y⟩), h⟩ = 0 := by
  refine ⟨1 / (2 * r), by positivity, 4 * r ^ 2 + 1, fun L m _ hL _ hn χ hχ => ?_⟩
  exact redStars_of_perfectRed (by omega) hL hn le_rfl χ hχ

/-- **Cardinality target**, same `δ, N` quantifiers, any `k` and any `P` implied (on `Valid k`
colourings) by the red-star property. -/
theorem card_target (hr : 2 ≤ r) : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (L : ℕ) (m : Fin r → ℕ),
    2 ≤ L → L ≤ 2 * r → (∀ i, L ≤ m i) → N ≤ L + ∑ i, m i →
    ∀ (k : ℕ) (P : (host L m).EdgeLabeling (Fin 2) → Prop),
      (∀ χ, Valid k χ → RedStars χ → P χ) →
      Nat.card {χ : (host L m).EdgeLabeling (Fin 2) // Valid k χ ∧ PerfectRed r δ (host L m) χ} ≤
        Nat.card {χ : (host L m).EdgeLabeling (Fin 2) // P χ} := by
  refine ⟨1 / (2 * r), by positivity, 4 * r ^ 2 + 1, fun L m _ hL _ hn k P hP => ?_⟩
  exact card_le_of_redStars (by omega) hL hn le_rfl k P hP

end ErdosRothschild.RedBlock
