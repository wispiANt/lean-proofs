module

public import Tuza32.Small
public import Tuza32.Designs

@[expose] public section

/-!
# Tuza 32, odd orders: Theorem A on triangle decompositions

Paper: tuza32-w5-opus-redesign/RESULT.md (coverage table) and tuza32-w6-sol-read/REVIEW.md
("For the other odd classes ..."): with a Steiner triple system on the `n` labels, Theorem A and the
score bound `t(T) ≥ t_min(n)` give `P(n)` for `n ≡ 1, 3 (mod 6)`.

This file holds the generic pieces (blocks of a triangle decomposition, their number, Theorem A
with triangle blocks and with one extra five-point block) and the STS classes.
The target is `NuLB n (((n - 1) ^ 2 / 4 + 1) / 2)`, which is `NuLB n (Tuza32.Margin.gN n)` by `rfl`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Odd

open Tuza32 Tuza32.Designs

variable {n : ℕ}

/-! ## Triangle decompositions as Theorem A blocks -/

/-- Two blocks of a triangle decomposition share at most one point. -/
theorem td_inter {G : SimpleGraph (Fin n)} {B : Finset (Finset (Fin n))}
    (h : IsTriangleDecomposition G B) {b b' : Finset (Fin n)} (hb : b ∈ B) (hb' : b' ∈ B)
    (hne : b ≠ b') : (b ∩ b').card ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
  rw [mem_inter] at hx hy
  have hadj := (h.1 b hb).2 x hx.1 y hy.1 hxy
  obtain ⟨c, -, hc⟩ := h.2 x y hadj
  exact hne ((hc b ⟨hb, hx.1, hy.1⟩).trans (hc b' ⟨hb', hx.2, hy.2⟩).symm)

/-- Six times the number of blocks is the number of ordered adjacent pairs. -/
theorem td_card {G : SimpleGraph (Fin n)} {B : Finset (Finset (Fin n))}
    (h : IsTriangleDecomposition G B) :
    B.card * 6 = (univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
  have hU : (univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2) =
      B.biUnion fun b => b.offDiag := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag]
    constructor
    · intro hxy
      obtain ⟨b, ⟨hb, hx, hy⟩, -⟩ := h.2 x y hxy
      exact ⟨b, hb, hx, hy, hxy.ne⟩
    · rintro ⟨b, hb, hx, hy, hne⟩
      exact (h.1 b hb).2 x hx y hy hne
  have hdisj : (B : Set (Finset (Fin n))).PairwiseDisjoint fun b => b.offDiag := by
    intro b hb b' hb' hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rw [mem_offDiag] at h1 h2
    have h3 := td_inter h hb hb' hne
    have h4 : 1 < (b ∩ b').card :=
      one_lt_card.2 ⟨x, mem_inter.2 ⟨h1.1, h2.1⟩, y, mem_inter.2 ⟨h1.2.1, h2.2.1⟩, h1.2.2⟩
    omega
  rw [hU, card_biUnion hdisj, sum_const_nat (m := 6)]
  intro b hb
  rw [offDiag_card, (h.1 b hb).1]

/-- Ordered pairs of distinct points of `Fin n`. -/
theorem card_top_pairs :
    (univ.filter fun p : Fin n × Fin n => (⊤ : SimpleGraph (Fin n)).Adj p.1 p.2).card =
      n * n - n := by
  have : (univ.filter fun p : Fin n × Fin n => (⊤ : SimpleGraph (Fin n)).Adj p.1 p.2) =
      (univ : Finset (Fin n)).offDiag := by
    ext ⟨x, y⟩; simp [SimpleGraph.top_adj]
  rw [this, offDiag_card, card_univ, Fintype.card_fin]

/-- `C(m+3, 3)` over `ℚ`. -/
theorem choose3 (m : ℕ) :
    (((m + 3).choose 3 : ℕ) : ℚ) = ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) / 6 := by
  induction m with
  | zero => norm_num [Nat.choose]
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by ring, Nat.choose_succ_succ, Nat.cast_add, ih,
      Nat.cast_choose_two]
    push_cast
    ring

/-- **Theorem A, triangle blocks only.** A mean strictly above `g - 1` gives `g`. -/
theorem nuLB_of_tri {g : ℕ} (B : Finset (Finset (Fin n)))
    (hB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (b ∩ b').card ≤ 1) (h3 : ∀ b ∈ B, b.card = 3)
    (hE : (g : ℚ) - 1 < (B.card : ℚ) * tMin n / (n.choose 3 : ℚ)) : NuLB n g := by
  intro adj hT
  obtain ⟨_, P, hP, _, hcard⟩ := theoremA hT (fun b : B => b.val)
    (fun i j hij => hB i i.2 j j.2 (Subtype.coe_injective.ne hij)) univ
    (fun i _ => h3 i i.2) (fun _ => 0) (fun i hi => (hi (mem_univ i)).elim)
  simp only [compl_univ, sum_empty, zero_add, card_univ, Fintype.card_coe] at hcard
  have hmean := Int.ceil_le.mp hcard
  have hmono : (B.card : ℚ) * tMin n / (n.choose 3 : ℚ) ≤
      (B.card : ℚ) * ttCount adj / (n.choose 3 : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ttCount_ge_tMin hT) (by positivity))
      (by positivity)
  refine ⟨P, hP, ?_⟩
  by_contra h
  have hshort : P.card + 1 ≤ g := by omega
  have hshortQ : (P.card : ℚ) + 1 ≤ (g : ℚ) := by exact_mod_cast hshort
  push_cast at hmean
  linarith

/-- **Theorem A with one five-point block** (carrying `ν ≥ 2`, `nuLB_five`) and triangle blocks
meeting it in at most one point. -/
theorem packing_K5 {adj : Fin n → Fin n → Prop} (hT : IsTournament adj)
    (K : Finset (Fin n)) (hK : K.card = 5) (B : Finset (Finset (Fin n)))
    (hB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (b ∩ b').card ≤ 1) (h3 : ∀ b ∈ B, b.card = 3)
    (hBK : ∀ b ∈ B, (b ∩ K).card ≤ 1) :
    ∃ P, IsPacking adj P ∧
      2 + (B.card : ℚ) * ttCount adj / (n.choose 3 : ℚ) ≤ (P.card : ℚ) := by
  let Bl : Option B → Finset (Fin n)
    | none => K
    | some i => i.val
  let Tri : Finset (Option B) := univ.erase none
  have hBl (i j : Option B) (hij : i ≠ j) : (Bl i ∩ Bl j).card ≤ 1 := by
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some j => simpa [Bl, inter_comm K] using hBK j j.2
    | some i =>
      cases j with
      | none => exact hBK i i.2
      | some j =>
        exact hB i i.2 j j.2 fun h => hij (congrArg some (Subtype.ext h))
  have hTri (i : Option B) (hi : i ∈ Tri) : (Bl i).card = 3 := by
    cases i with
    | none => simp [Tri] at hi
    | some i => exact h3 i i.2
  have hcomp : Triᶜ = {none} := by
    ext i
    simp [Tri]
  have hpack (i : Option B) (hi : i ∉ Tri) : NuLB (Bl i).card 2 := by
    cases i with
    | none => simpa [Bl, hK] using nuLB_five
    | some i => simp [Tri] at hi
  obtain ⟨_, P, hp, _, h⟩ := theoremA hT Bl hBl Tri hTri (fun _ => 2) hpack
  have hc : Tri.card = B.card := by simp [Tri]
  refine ⟨P, hp, ?_⟩
  have h' := Int.ceil_le.1 h
  simpa [hcomp, hc] using h'

/-! ## The STS classes `n ≡ 1, 3 (mod 6)` -/

/-- The margin inequality of the STS classes, `n = 2k + 5` (so `μ = k + 2`). -/
theorem sts_margin (k g : ℕ) (hg : 2 * g ≤ (k + 2) ^ 2 + 1) (Bc : ℚ)
    (hBc : Bc * 6 = (2 * (k : ℚ) + 5) * (2 * k + 5) - (2 * k + 5)) :
    (g : ℚ) - 1 < Bc * tMin (2 * k + 5) / (((2 * k + 2 + 3).choose 3 : ℕ) : ℚ) := by
  have hodd : Odd (2 * k + 5) := ⟨k + 2, by ring⟩
  rw [tMin_odd hodd, choose3]
  have hgq : (g : ℚ) * 2 ≤ ((k : ℚ) + 2) ^ 2 + 1 := by exact_mod_cast (by linarith : g * 2 ≤ (k + 2) ^ 2 + 1)
  have hk : (0 : ℚ) ≤ k := by positivity
  have hpos : (0 : ℚ) < ((2 * k + 2 : ℕ) + 3) * ((2 * k + 2 : ℕ) + 2) * ((2 * k + 2 : ℕ) + 1) / 6 := by
    positivity
  rw [lt_div_iff₀ hpos]
  push_cast at hpos ⊢
  have hB : Bc = ((2 * (k : ℚ) + 5) * (2 * k + 5) - (2 * k + 5)) / 6 := by linarith
  rw [hB]
  nlinarith [mul_le_mul_of_nonneg_right hgq (le_of_lt hpos), mul_nonneg hk hk,
    mul_nonneg (mul_nonneg hk hk) hk]

/-- **`P(n)` for every `n ≡ 1, 3 (mod 6)`, `n ≥ 5`** (Steiner triple system + Theorem A). -/
theorem P_sts (n : ℕ) (hn : n % 6 = 1 ∨ n % 6 = 3) (h5 : 5 ≤ n) :
    NuLB n (((n - 1) ^ 2 / 4 + 1) / 2) := by
  obtain ⟨B, hB⟩ := exists_sts n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 5 := ⟨(n - 5) / 2, by omega⟩
  refine nuLB_of_tri B (fun b hb b' hb' h => td_inter hB hb hb' h) (fun b hb => (hB.1 b hb).1) ?_
  have hg : 2 * (((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2) ≤ (k + 2) ^ 2 + 1 := by
    rw [show 2 * k + 5 - 1 = 2 * (k + 2) by omega, show (2 * (k + 2)) ^ 2 = 4 * (k + 2) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  have hc6 : B.card * 6 = (2 * k + 5) * (2 * k + 5) - (2 * k + 5) :=
    (td_card hB).trans (by convert card_top_pairs (n := 2 * k + 5))
  have hBq : (B.card : ℚ) * 6 = (2 * (k : ℚ) + 5) * (2 * k + 5) - (2 * k + 5) := by
    have h1 : B.card * 6 + (2 * k + 5) = (2 * k + 5) * (2 * k + 5) := by
      rw [hc6]; have := Nat.le_mul_self (2 * k + 5); omega
    have h2 := congrArg (Nat.cast : ℕ → ℚ) h1
    push_cast at h2
    linarith
  have := sts_margin k _ hg (B.card : ℚ) hBq
  exact this

end Tuza32.Odd
