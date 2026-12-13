module

public import Alspach.S123HL85
public import Alspach.Sof3L51

@[expose] public section

/-!
# V Lemmas 86 and 9 (arXiv:1204.3709 §6.2, p. 51-52)

* `lemma86`: `J_n → M, k, nH` with the separation condition for every `6 ≤ k ≤ n` and `M` of 3s,
  4s and 5s with `ΣM = 2n - k`. Induction on `n` with `concatR` and the Table 19 pieces
  `R5 → 5², 5H`, `R6 → 3,4,5, 6H`, `R6 → 4³, 6H`, `R6 → 3⁴, 6H`; base `lemma85` when `k ≥ n - 5`.
  V's "routine" split is one `omega` on the counts (`ΣM ≥ n + 6 ≥ 18` forces one of the four).
* `lemma9`: for `n ≥ 7`, `3 ≤ k ≤ n`, `M` of 3s, 4s and 5s with `ΣM + k + n = 3n`, an
  `(M, k, n)`-decomposition of `⟨{1,2,3}⟩_n`. For `k ≥ 6`: fold `lemma86` with `JFW.fold_decomp`
  (the separation is `Sep`). For `k ∈ {3,4,5}` V cites Lemma 7; its `S = {1,2,3}` case is V
  Lemma 51 (`Sof3.lemma51`, already proved), applied with its long cycle `n` and short list
  `k :: M`. No hypothesis is needed.
-/

namespace Alspach.JFW.S123H

open Alspach.JFW Alspach.JFW.Sof3

theorem HasR.perm {y : ℕ} {M M' : List ℕ} (h : HasR y M) (hp : M.Perm M') : HasR y M' :=
  let ⟨cs, A, h1, h2, h3⟩ := h; ⟨cs, A, h1, h2, h3.trans hp⟩

theorem stepR {x y k a b c a' b' c' : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hJ : HasJH x k (rep a b c))
    (hR : HasR y (rep a' b' c')) : HasJH (x + y) k (rep (a + a') (b + b') (c + c')) :=
  HasJH.perm (concatR hx hy hJ hR) (rep_add a b c a' b' c')

/-! ## The Table 19 `R` pieces -/

theorem pR5 : HasR 5 (rep 0 0 2) := hasR_of r5_55_dec r5_55_side r5_55_len rfl
theorem pR6a : HasR 6 (rep 1 1 1) := (hasR_of r6_345_dec r6_345_side r6_345_len rfl).perm (by decide)
theorem pR6b : HasR 6 (rep 0 3 0) := hasR_of r6_444_dec r6_444_side r6_444_len rfl
theorem pR6c : HasR 6 (rep 4 0 0) := hasR_of r6_3333_dec r6_3333_side r6_3333_len rfl

/-! ## Lemma 86 -/

theorem lemma86_rep (n : ℕ) : ∀ k a b c : ℕ, 6 ≤ k → k ≤ n → 3 * a + 4 * b + 5 * c + k = 2 * n →
    HasJH n k (rep a b c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k a b c hk hkn hs
  by_cases hb : n ≤ k + 5
  · exact lemma85 (by omega) hk hb hkn (small_rep a b c) (by rw [sum_rep]; omega)
  have key : 2 ≤ c ∨ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) ∨ 3 ≤ b ∨ 4 ≤ a := by omega
  rcases key with h | ⟨h1, h2, h3⟩ | h | h
  · exact hasJH_rep (stepR (x := n - 5) (by omega) (by norm_num)
      (ih (n - 5) (by omega) k a b (c - 2) hk (by omega) (by omega)) pR5)
      (by omega) rfl (by omega) (by omega) (by omega)
  · exact hasJH_rep (stepR (x := n - 6) (by omega) (by norm_num)
      (ih (n - 6) (by omega) k (a - 1) (b - 1) (c - 1) hk (by omega) (by omega)) pR6a)
      (by omega) rfl (by omega) (by omega) (by omega)
  · exact hasJH_rep (stepR (x := n - 6) (by omega) (by norm_num)
      (ih (n - 6) (by omega) k a (b - 3) c hk (by omega) (by omega)) pR6b)
      (by omega) rfl (by omega) (by omega) (by omega)
  · exact hasJH_rep (stepR (x := n - 6) (by omega) (by norm_num)
      (ih (n - 6) (by omega) k (a - 4) b c hk (by omega) (by omega)) pR6c)
      (by omega) rfl (by omega) (by omega) (by omega)

/-- **V Lemma 86.** For `6 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s with `ΣM = 2n - k`, there is
`J_n → M, k, nH` in which no cycle contains both `i` and `i + n` (`i ∈ {0, 1, 2}`). -/
theorem lemma86 {n k : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = 2 * n) : HasJH n k M := by
  have hc := sum_eq_counts hM
  exact HasJH.perm (lemma86_rep n k _ _ _ hk hkn (by omega)) (rep_counts hM).symm

/-! ## Lemma 9 -/

/-- **V Lemma 9.** For `n ≥ 7`, `3 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s with
`ΣM + k + n = 3n`, there is an `(M, k, n)`-decomposition of `⟨{1,2,3}⟩_n`. -/
theorem lemma9 {n : ℕ} [NeZero n] (hn : 7 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k + n = 3 * n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3}) cs ∧
      (cs.map List.length).Perm (n :: k :: M) := by
  by_cases h5 : k ≤ 5
  · have hM' : Small (k :: M) := by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · exact hM m hm
    exact lemma51 hn (k := n) (by omega) le_rfl hM' (by simp only [List.sum_cons]; omega)
  · obtain ⟨cs, kc, h, hd, ⟨hkl, hhl, -⟩, hsep, hl⟩ := lemma86 (n := n) (k := k) (by omega) hkn hM
      (by omega)
    have hsep' : ∀ c ∈ cs ++ [kc, h], ∀ i < Shape.width .s3, i ∈ c → i + n ∉ c := by
      intro c hc i hi hic hin
      have h3 := hsep c hc
      rw [Nat.add_comm] at hin
      have hi3 : i < 3 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact h3.1 ⟨hic, hin⟩
      · exact h3.2.1 ⟨hic, hin⟩
      · exact h3.2.2 ⟨hic, hin⟩
    obtain ⟨h1, h2⟩ := fold_decomp (P := .s3) hn hd hsep'
    rw [differences_s3] at h1
    refine ⟨_, h1, ?_⟩
    rw [h2, List.map_append]
    simp only [List.map_cons, List.map_nil, hkl, hhl]
    exact ((hl.append_right [k, n]).trans List.perm_append_comm).trans (List.Perm.swap n k M)

end Alspach.JFW.S123H
