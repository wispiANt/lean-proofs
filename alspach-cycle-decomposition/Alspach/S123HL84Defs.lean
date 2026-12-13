module

public import Alspach.S123HSplice
public import Alspach.S123HTab

@[expose] public section

/-!
# V Lemmas 82, 83, 84 (arXiv:1204.3709 §6.2, p. 48-50)

* `lemma82_rep`: `L_n → M, (n+2)⁺, (n-1)H` for `ΣM = n + 1`, `M` of 3s, 4s, 5s, `M ≠ 3^i` (`i` even);
  induction with `concatP` and the pieces `P4 → 4, 4⁺`, `P5 → 5, 5⁺`, `P6 → 3², 6⁺` (bases
  `L2 → 3, 4⁺`, `L3 → 4, 5⁺`, `L4 → 5, 6⁺`).
* `lemma83_rep`: `L_n → M, k⁺, (n-1)H` for `(4n+12)/5 ≤ k ≤ n + 2`, `ΣM = 2n - k + 3`; induction with
  `P3 → 4, 2⁺`, `P4 → 5, 3⁺`, `P5 → 3², 4⁺` down to Lemma 82.
* `lemma84`: `J_n → M, k, nH` with separation for `6 ≤ n ≤ 32`, `6 ≤ k`, `n - 5 ≤ k ≤ n`, every
  `M` of 3s, 4s, 5s with `ΣM = 2n - k`, `M = 3^odd` included. Each case is `Route` (V's
  `L_{n-y} ⊕ Q_y` with Lemma 83 and `n - y ≥ 3`) or a row of `tab` (V Tables 20-24, the gap
  entries of S123HDataGap that V Lemma 85 Case 2 fills, and `j6_33_k6`); one `decide +kernel`
  (`cover_chk`) proves that every case is one of the two.

The routine splits of V ("it is routine to check") are `omega` disjunctions on the counts
`a, b, c` of 3s, 4s and 5s; lists are handled as `rep a b c` up to reordering.
-/

namespace Alspach.JFW.S123H

open Alspach.JFW Alspach.JFW.Sof3

/-- The list `3^a 4^b 5^c` is not `(3^i)` with `i` even. -/
def NE3 (a b c : ℕ) : Prop := ¬ (b = 0 ∧ c = 0 ∧ a % 2 = 0)

instance (a b c : ℕ) : Decidable (NE3 a b c) := by unfold NE3; infer_instance

/-! ## Reordering and counts -/

theorem HasL.perm {n k : ℕ} {M M' : List ℕ} (h : HasL n k M) (hp : M.Perm M') : HasL n k M' :=
  let ⟨cs, A, B, h1, h2, h3⟩ := h; ⟨cs, A, B, h1, h2, h3.trans hp⟩

theorem HasJH.perm {n k : ℕ} {M M' : List ℕ} (h : HasJH n k M) (hp : M.Perm M') : HasJH n k M' :=
  let ⟨cs, kc, hh, h1, h2, h3, h4⟩ := h; ⟨cs, kc, hh, h1, h2, h3, h4.trans hp⟩

theorem rep_add (a b c a' b' c' : ℕ) :
    (rep a b c ++ rep a' b' c').Perm (rep (a + a') (b + b') (c + c')) := by
  rw [List.perm_iff_count]
  intro x
  simp only [rep, List.count_append, List.count_replicate]
  split_ifs <;> omega

theorem rep_counts {M : List ℕ} (hM : Small M) : M.Perm (rep (M.count 3) (M.count 4) (M.count 5)) := by
  refine ((sub345 (M := M) le_rfl le_rfl le_rfl).perm_of_length_le ?_).symm
  rw [length_eq_counts hM]
  simp only [rep, List.length_append, List.length_replicate]
  omega

theorem hasL_rep {n k a b c n' k' a' b' c' : ℕ} (h : HasL n k (rep a b c)) (h1 : n = n')
    (h2 : k = k') (h3 : a = a') (h4 : b = b') (h5 : c = c') : HasL n' k' (rep a' b' c') := by
  subst h1 h2 h3 h4 h5; exact h

theorem hasJH_rep {n k a b c n' k' a' b' c' : ℕ} (h : HasJH n k (rep a b c)) (h1 : n = n')
    (h2 : k = k') (h3 : a = a') (h4 : b = b') (h5 : c = c') : HasJH n' k' (rep a' b' c') := by
  subst h1 h2 h3 h4 h5; exact h

/-! ## The splices on counts -/

theorem stepP {x y k k' a b c a' b' c' : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hL : HasL x k (rep a b c))
    (hP : HasP y k' (rep a' b' c')) : HasL (x + y) (k + k') (rep (a + a') (b + b') (c + c')) :=
  (concatP hx hy hL hP).perm (rep_add a b c a' b' c')

theorem stepQ {x y k k' a b c a' b' c' : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hk : 3 ≤ k + k')
    (hL : HasL x k (rep a b c)) (hQ : HasQ y k' (rep a' b' c')) :
    HasJH (x + y) (k + k') (rep (a + a') (b + b') (c + c')) :=
  HasJH.perm (concatQ hx hy hk hL hQ) (rep_add a b c a' b' c')

/-! ## The Table 19 pieces used here -/

theorem pL2 : HasL 2 4 (rep 1 0 0) := hasL_of l2_3_a4_dec l2_3_a4_side l2_3_a4_len rfl
theorem pL3 : HasL 3 5 (rep 0 1 0) := hasL_of l3_4_a5_dec l3_4_a5_side l3_4_a5_len rfl
theorem pL4 : HasL 4 6 (rep 0 0 1) := hasL_of l4_5_a6_dec l4_5_a6_side l4_5_a6_len rfl
theorem pP4 : HasP 4 4 (rep 0 1 0) := hasP_of p4_4_a4_dec p4_4_a4_side p4_4_a4_len rfl
theorem pP5 : HasP 5 5 (rep 0 0 1) := hasP_of p5_5_a5_dec p5_5_a5_side p5_5_a5_len rfl
theorem pP6 : HasP 6 6 (rep 2 0 0) := hasP_of p6_33_a6_dec p6_33_a6_side p6_33_a6_len rfl
theorem pP3' : HasP 3 2 (rep 0 1 0) := hasP_of p3_4_a2_dec p3_4_a2_side p3_4_a2_len rfl
theorem pP4' : HasP 4 3 (rep 0 0 1) := hasP_of p4_5_a3_dec p4_5_a3_side p4_5_a3_len rfl
theorem pP5' : HasP 5 4 (rep 2 0 0) := hasP_of p5_33_a4_dec p5_33_a4_side p5_33_a4_len rfl
theorem pQ4 : HasQ 4 2 (rep 1 0 0) := hasQ_of q4_3_a2_dec q4_3_a2_side q4_3_a2_len rfl
theorem pQ5 : HasQ 5 3 (rep 0 1 0) := hasQ_of q5_4_a3_dec q5_4_a3_side q5_4_a3_len rfl
theorem pQ6 : HasQ 6 4 (rep 0 0 1) := hasQ_of q6_5_a4_dec q6_5_a4_side q6_5_a4_len rfl

/-! ## Lemma 82 -/

theorem lemma82_rep (n : ℕ) : ∀ a b c : ℕ, 3 * a + 4 * b + 5 * c = n + 1 → NE3 a b c →
    HasL n (n + 2) (rep a b c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hs hne
  have key : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) ∨
      (1 ≤ b ∧ 2 ≤ a + b + c ∧ NE3 a (b - 1) c) ∨ (1 ≤ c ∧ 2 ≤ a + b + c ∧ NE3 a b (c - 1)) ∨
      (2 ≤ a ∧ 3 ≤ a + b + c ∧ NE3 (a - 2) b c) := by
    unfold NE3 at *; omega
  rcases key with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩
  · obtain rfl : n = 2 := by omega
    exact pL2
  · obtain rfl : n = 3 := by omega
    exact pL3
  · obtain rfl : n = 4 := by omega
    exact pL4
  · exact hasL_rep (stepP (x := n - 4) (by omega) (by norm_num)
      (ih (n - 4) (by omega) a (b - 1) c (by omega) h3) pP4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hasL_rep (stepP (x := n - 5) (by omega) (by norm_num)
      (ih (n - 5) (by omega) a b (c - 1) (by omega) h3) pP5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hasL_rep (stepP (x := n - 6) (by omega) (by norm_num)
      (ih (n - 6) (by omega) (a - 2) b c (by omega) h3) pP6)
      (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## Lemma 83 -/

theorem lemma83_rep (n : ℕ) : ∀ k a b c : ℕ, 4 * n + 12 ≤ 5 * k → k ≤ n + 2 →
    3 * a + 4 * b + 5 * c + k = 2 * n + 3 → NE3 a b c → HasL n k (rep a b c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k a b c h1 h2 hs hne
  rcases Nat.lt_or_ge k (n + 2) with hk | hk
  · have key : (1 ≤ b ∧ NE3 a (b - 1) c) ∨ (1 ≤ c ∧ NE3 a b (c - 1)) ∨ (2 ≤ a ∧ NE3 (a - 2) b c) := by
      unfold NE3 at *; omega
    rcases key with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hasL_rep (stepP (x := n - 3) (by omega) (by norm_num)
        (ih (n - 3) (by omega) (k - 2) a (b - 1) c (by omega) (by omega) (by omega) h4) pP3')
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hasL_rep (stepP (x := n - 4) (by omega) (by norm_num)
        (ih (n - 4) (by omega) (k - 3) a b (c - 1) (by omega) (by omega) (by omega) h4) pP4')
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hasL_rep (stepP (x := n - 5) (by omega) (by norm_num)
        (ih (n - 5) (by omega) (k - 4) (a - 2) b c (by omega) (by omega) (by omega) h4) pP5')
        (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain rfl : k = n + 2 := by omega
    exact lemma82_rep n a b c (by omega) hne

/-! ## Lemma 84 -/

/-- V's route in the proof of Lemma 84: `M = (X, y - 1)` with `X ≠ 3^even`, `Q_y → y-1, (y-2)⁺`
for `y ∈ {4, 5, 6}`, Lemma 83 for `L_{n-y} → X, (k-y+2)⁺` and `n - y ≥ 3` for `concatQ`. -/
def Route (n k a b c : ℕ) : Prop :=
  (1 ≤ a ∧ NE3 (a - 1) b c ∧ 7 ≤ n ∧ 4 * (n - 4) + 12 ≤ 5 * (k - 2)) ∨
  (1 ≤ b ∧ NE3 a (b - 1) c ∧ 8 ≤ n ∧ 4 * (n - 5) + 12 ≤ 5 * (k - 3)) ∨
  (1 ≤ c ∧ NE3 a b (c - 1) ∧ 9 ≤ n ∧ 4 * (n - 6) + 12 ≤ 5 * (k - 4))

instance (n k a b c : ℕ) : Decidable (Route n k a b c) := by unfold Route; infer_instance

theorem route_sound {n k a b c : ℕ} (hR : Route n k a b c) (hs : 3 * a + 4 * b + 5 * c + k = 2 * n)
    (hk : 6 ≤ k) (hkn : k ≤ n) : HasJH n k (rep a b c) := by
  rcases hR with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact hasJH_rep (stepQ (x := n - 4) (by omega) (by norm_num) (by omega)
      (lemma83_rep (n - 4) (k - 2) (a - 1) b c h4 (by omega) (by omega) h2) pQ4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hasJH_rep (stepQ (x := n - 5) (by omega) (by norm_num) (by omega)
      (lemma83_rep (n - 5) (k - 3) a (b - 1) c h4 (by omega) (by omega) h2) pQ5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hasJH_rep (stepQ (x := n - 6) (by omega) (by norm_num) (by omega)
      (lemma83_rep (n - 6) (k - 4) a b (c - 1) h4 (by omega) (by omega) h2) pQ6)
      (by omega) (by omega) (by omega) (by omega) (by omega)

def coverRow (n : ℕ) : Bool :=
  (List.range 33).all fun k => (List.range 13).all fun a =>
    (List.range 10).all fun b =>
      !(decide (6 ≤ n) && decide (6 ≤ k) && decide (n ≤ k + 5) && decide (k ≤ n) &&
          decide (3 * a + 4 * b + k ≤ 2 * n) && decide ((2 * n - k - 3 * a - 4 * b) % 5 = 0)) ||
        decide (Route n k a b ((2 * n - k - 3 * a - 4 * b) / 5)) ||
        tab.contains (n, k, a, b, (2 * n - k - 3 * a - 4 * b) / 5)


end Alspach.JFW.S123H
