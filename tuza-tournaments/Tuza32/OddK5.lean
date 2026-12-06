module

public import Tuza32.OddBase
public import Tuza32.KN5

@[expose] public section

/-!
# Tuza 32, odd orders: the five-clique route

Paper: tuza32-w6-sol-read/REVIEW.md ("Z: nonregular anchor" and the last paragraph): a `K_5`
block (carrying `ν_min(5) = 2`) plus a triangle decomposition of `K_n − K_5` (lean11 `kN_minus_K5`),
averaged by Theorem A. With `t(T) ≥ t_min(n)` alone this gives `P(n)` for `n ≡ 5 (mod 12)`
(margin `(n+7)/(4(n-2))`). For `n ≡ 11 (mod 12)` the same blocks give `P(n)` whenever enough
vertices have a non-mean score (`k5_branch_11`, the off-balance branch of Lemma Z).
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Odd

open Tuza32 Tuza32.Designs

/-- The last five points of `Fin N` (the removed `K_5` of `k5c N`). -/
def lastFive (N : ℕ) : Finset (Fin N) := univ.filter fun x => N - 5 ≤ x.val

theorem lastFive_card (N : ℕ) (h : 5 ≤ N) : (lastFive N).card = 5 := by
  have e : lastFive N = Finset.Ici (⟨N - 5, by omega⟩ : Fin N) := by
    ext x
    simp [lastFive, Fin.le_def]
  rw [e, Fin.card_Ici]
  simp only
  omega

/-- Ordered adjacent pairs of `K_N − K_5`. -/
theorem card_k5c_pairs (N : ℕ) (h : 5 ≤ N) :
    (univ.filter fun p : Fin N × Fin N => (k5c N).Adj p.1 p.2).card + 20 = N * N - N := by
  have e : (univ.filter fun p : Fin N × Fin N => (k5c N).Adj p.1 p.2) =
      (univ : Finset (Fin N)).offDiag \ (lastFive N).offDiag := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, k5c_adj, mem_sdiff, mem_offDiag, lastFive]
    tauto
  have hsub : (lastFive N).offDiag ⊆ (univ : Finset (Fin N)).offDiag := by
    intro p hp
    simp only [mem_offDiag, mem_univ, true_and] at hp ⊢
    exact hp.2.2
  have h1 := card_sdiff_add_card_eq_card hsub
  rw [offDiag_card, offDiag_card, lastFive_card N h, card_univ, Fintype.card_fin] at h1
  rw [e]
  omega

/-- Blocks of a decomposition of `K_N − K_5` meet the removed `K_5` in at most one point. -/
theorem k5c_inter {N : ℕ} {B : Finset (Finset (Fin N))}
    (h : IsTriangleDecomposition (k5c N) B) {b : Finset (Fin N)} (hb : b ∈ B) :
    (b ∩ lastFive N).card ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
  rw [mem_inter] at hx hy
  have hadj := (h.1 b hb).2 x hx.1 y hy.1 hxy
  rw [k5c_adj] at hadj
  simp only [lastFive, mem_filter, mem_univ, true_and] at hx hy
  exact hadj.2 ⟨hx.2, hy.2⟩

/-- The five-clique packing bound for every order `N ≡ 5 (mod 6)`. -/
theorem k5_packing {N : ℕ} (hN : N % 6 = 5) {adj : Fin N → Fin N → Prop} (hT : IsTournament adj) :
    ∃ (Bc : ℚ) (P : Finset (Fin N × Fin N × Fin N)), IsPacking adj P ∧
      Bc * 6 + 20 = (N : ℚ) * N - N ∧
      2 + Bc * ttCount adj / (N.choose 3 : ℚ) ≤ (P.card : ℚ) := by
  obtain ⟨B, hB⟩ := kN_minus_K5 N hN
  obtain ⟨P, hP, hc⟩ := packing_K5 hT (lastFive N) (lastFive_card N (by omega)) B
    (fun b hb b' hb' h => td_inter hB hb hb' h) (fun b hb => (hB.1 b hb).1)
    (fun b hb => k5c_inter hB hb)
  refine ⟨B.card, P, hP, ?_, hc⟩
  have h6 := td_card hB
  have h20 := card_k5c_pairs N (by omega)
  rw [← h6] at h20
  have h1 : B.card * 6 + 20 + N = N * N := by have := Nat.le_mul_self N; omega
  have h2 := congrArg (Nat.cast : ℕ → ℚ) h1
  push_cast at h2
  linarith

/-- The margin of the five-clique route at `n = 2k + 5` (`μ = k + 2`), with score excess `X`
(`t(T) ≥ t_min(n) + X`) and `2g ≤ μ² + e`: the mean exceeds `g - 1` when
`(2μ+1)μ(μ + 4 - e(2μ-1))/6 + B·X > 0`, `B` the number of triangle blocks. -/
theorem k5_margin (k g : ℕ) (e : ℚ) (hg : 2 * (g : ℚ) ≤ ((k : ℚ) + 2) ^ 2 + e)
    (Bc X t P : ℚ) (hBc : Bc * 6 + 20 = (2 * (k : ℚ) + 5) * (2 * k + 5) - (2 * k + 5))
    (hX : 0 ≤ X) (ht : tMin (2 * k + 5) + X ≤ t)
    (hP : 2 + Bc * t / (((2 * k + 5).choose 3 : ℕ) : ℚ) ≤ P)
    (hcond : 0 < (2 * ((k : ℚ) + 2) + 1) * ((k : ℚ) + 2) * (((k : ℚ) + 2) + 4 - e * (2 * ((k : ℚ) + 2) - 1)) / 6
      + Bc * X) :
    (g : ℚ) - 1 < P := by
  have hk : (0 : ℚ) ≤ k := by positivity
  have hBpos : 0 ≤ Bc := by nlinarith
  have hodd : Odd (2 * k + 5) := ⟨k + 2, by ring⟩
  have hC := choose3 (2 * k + 2)
  rw [show 2 * k + 2 + 3 = 2 * k + 5 by ring] at hC
  rw [hC] at hP
  rw [tMin_odd hodd] at ht
  push_cast at hP ht hC
  have hpos : (0 : ℚ) < (2 * k + 2 + 3) * (2 * k + 2 + 2) * (2 * k + 2 + 1) / 6 := by positivity
  have hmono : Bc * ((2 * k + 5) * (2 * k + 5 - 1) * (2 * k + 5 - 3) / 8 + X) /
      ((2 * k + 2 + 3) * (2 * k + 2 + 2) * (2 * k + 2 + 1) / 6) ≤
      Bc * t / ((2 * k + 2 + 3) * (2 * k + 2 + 2) * (2 * k + 2 + 1) / 6) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hBpos) hpos.le
  have hmain : (g : ℚ) - 1 < 2 + Bc * ((2 * k + 5) * (2 * k + 5 - 1) * (2 * k + 5 - 3) / 8 + X) /
      ((2 * k + 2 + 3) * (2 * k + 2 + 2) * (2 * k + 2 + 1) / 6) := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hpos]
    have hB : Bc = ((2 * (k : ℚ) + 5) * (2 * k + 5) - (2 * k + 5) - 20) / 6 := by linarith
    have hg' := mul_le_mul_of_nonneg_right hg hpos.le
    rw [hB] at hcond ⊢
    nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
  linarith

/-- **`P(n)` for every `n ≡ 5 (mod 12)`** (`K_5` + triangles, Theorem A, `t(T) ≥ t_min(n)`). -/
theorem P_k5 (n : ℕ) (hn : n % 12 = 5) : NuLB n (((n - 1) ^ 2 / 4 + 1) / 2) := by
  intro adj hT
  obtain ⟨Bc, P, hP, hBc, hc⟩ := k5_packing (N := n) (by omega) hT
  refine ⟨P, hP, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 5 := ⟨(n - 5) / 2, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, k + 2 = 2 * i := ⟨(k + 2) / 2, by omega⟩
  have hg : 2 * (((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2) ≤ (k + 2) ^ 2 := by
    rw [show 2 * k + 5 - 1 = 2 * (k + 2) by omega, show (2 * (k + 2)) ^ 2 = 4 * (k + 2) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by norm_num), hi, show (2 * i) ^ 2 = 4 * i ^ 2 by ring]
    omega
  have hgq : 2 * ((((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2 : ℕ) : ℚ) ≤ ((k : ℚ) + 2) ^ 2 + 0 := by
    rw [add_zero]; exact_mod_cast hg
  push_cast at hBc
  have hlt := k5_margin k _ 0 hgq Bc 0 _ _ hBc le_rfl
    (by rw [add_zero]; exact ttCount_ge_tMin hT) hc (by
      have hk : (0 : ℚ) ≤ k := by positivity
      simp only [mul_zero, zero_mul, add_zero, sub_zero]
      positivity)
  have : (((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2 : ℕ) < P.card + 1 := by
    have h' : ((((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2 : ℕ) : ℚ) < (P.card : ℚ) + 1 := by linarith
    exact_mod_cast h'
  omega

/-! ## `n ≡ 11 (mod 12)`: the off-balance branch of Lemma Z -/

section OffBalance

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- Vertices with score `q` (the mean score at odd order `n = 2q + 1`). Same as lean12's
`Tuza32.Finite.regular`. -/
def regular (adj : Fin n → Fin n → Prop) (q : ℕ) : Finset (Fin n) :=
  univ.filter fun v => outdeg adj v = q

/-- Score bound at odd order: every vertex off the mean score adds at least `1/2`.
(Restated from lean12 `FiniteOddScore.odd_score`, same proof, to avoid its import chain.) -/
theorem odd_score (hT : IsTournament adj) {q : ℕ} (hn : n = 2 * q + 1) :
    tMin n + ((n : ℚ) - (regular adj q).card) / 2 ≤ ttCount adj := by
  have hq : (n : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hn
  have hm : scoreMean n = q := by unfold scoreMean; linarith
  have ho : Odd n := ⟨q, hn⟩
  have hb : tMin n = (n : ℚ) * scoreMean n * (scoreMean n - 1) / 2 := by
    rw [tMin_odd ho, scoreMean]; ring
  have hi (v : Fin n) (hv : v ∈ (regular adj q)ᶜ) :
      (1 : ℚ) ≤ ((outdeg adj v : ℚ) - scoreMean n) ^ 2 := by
    have hv' : outdeg adj v ≠ q := by simpa [regular] using hv
    rw [hm]
    rcases lt_or_gt_of_ne hv' with hh | hh
    · have e : (outdeg adj v : ℚ) + 1 ≤ q := by
        exact_mod_cast (show outdeg adj v + 1 ≤ q by omega)
      nlinarith
    · have e : (q : ℚ) + 1 ≤ outdeg adj v := by
        exact_mod_cast (show q + 1 ≤ outdeg adj v by omega)
      nlinarith
  have hs := sum_le_sum (s := (regular adj q)ᶜ) hi
  rw [sum_const, nsmul_eq_mul, mul_one] at hs
  have ht := sum_le_sum_of_subset_of_nonneg (subset_univ ((regular adj q)ᶜ))
    (f := fun v => ((outdeg adj v : ℚ) - scoreMean n) ^ 2) fun v _ _ => sq_nonneg _
  have hc : (((regular adj q)ᶜ).card : ℚ) = (n : ℚ) - (regular adj q).card := by
    have e : ((regular adj q)ᶜ).card + (regular adj q).card = n := by simp
    exact eq_sub_of_add_eq (by exact_mod_cast e)
  rw [ttCount_score hT, hb]
  linarith

/-- **Lemma Z, off-balance branch** (`n ≡ 11 (mod 12)`, `μ = (n-1)/2`, `r` vertices of score `μ`):
the `K_5` route gives `P(n)` whenever `n μ (μ - 5) < (2μ² + μ - 10)(n - r)`. With `r = 0` this
holds for every such `n` (margin `(μ + 6 - 10/μ)/(2(2μ-1))`, w6 read); in general it covers
`r ≤ μ + 5`. -/
theorem k5_branch_11 (hn : n % 12 = 11) (hT : IsTournament adj)
    (hr : (n : ℚ) * (((n : ℚ) - 1) / 2) * (((n : ℚ) - 1) / 2 - 5) <
      (2 * (((n : ℚ) - 1) / 2) ^ 2 + ((n : ℚ) - 1) / 2 - 10) *
        ((n : ℚ) - (regular adj ((n - 1) / 2)).card)) :
    ∃ P, IsPacking adj P ∧ ((n - 1) ^ 2 / 4 + 1) / 2 ≤ P.card := by
  obtain ⟨Bc, P, hP, hBc, hc⟩ := k5_packing (N := n) (by omega) hT
  refine ⟨P, hP, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 5 := ⟨(n - 5) / 2, by omega⟩
  have hS := odd_score hT (q := k + 2) (by ring)
  rw [show (2 * k + 5 - 1) / 2 = k + 2 by omega] at hr
  have hg : 2 * (((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2) ≤ (k + 2) ^ 2 + 1 := by
    rw [show 2 * k + 5 - 1 = 2 * (k + 2) by omega, show (2 * (k + 2)) ^ 2 = 4 * (k + 2) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  have hgq : 2 * ((((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2 : ℕ) : ℚ) ≤ ((k : ℚ) + 2) ^ 2 + 1 := by
    exact_mod_cast hg
  push_cast at hBc hr hS
  set r : ℚ := ((regular adj (k + 2)).card : ℚ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hrn : r ≤ 2 * k + 5 := by
    have := card_le_univ (regular adj (k + 2))
    rw [Fintype.card_fin] at this
    rw [hrdef]; exact_mod_cast this
  have hlt := k5_margin k _ 1 hgq Bc ((2 * (k : ℚ) + 5 - r) / 2) _ _ hBc (by linarith)
    (by linarith) hc (by
      have hB : Bc = ((2 * (k : ℚ) + 5) * (2 * k + 5) - (2 * k + 5) - 20) / 6 := by linarith
      rw [hB]
      have hk : (0 : ℚ) ≤ k := by positivity
      nlinarith)
  have : (((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2 : ℕ) < P.card + 1 := by
    have h' : ((((2 * k + 5 - 1) ^ 2 / 4 + 1) / 2 : ℕ) : ℚ) < (P.card : ℚ) + 1 := by linarith
    exact_mod_cast h'
  omega

end OffBalance

end Tuza32.Odd
