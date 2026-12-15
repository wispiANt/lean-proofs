module

public import FMS1.Support.Even.Upper.NonBip.Fold
import all FMS1.Support.Even.Upper.NonBip.Fold
public import FMS1.Support.Even.Upper.NonBip.Skip
import all FMS1.Support.Even.Upper.NonBip.Skip
public import FMS1.Cycbp.ChordBase
import all FMS1.Cycbp.ChordBase

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/MidPath.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Proof of `evn.midpath`: Claim 6.9, the odd path of `G_1` (with the repair of l.1005)

The path is described by two index sequences: `A` (indices `j` of `v_j = u (c - j)`, from `v_0` to `v_ℓ`)
and `B` (indices of `w_j = u (c + 1 + j)`, from `w_0` to `w_{ℓ'}`), each written in digits base `b = k - 1`
(`A i = b * DA i + RA i`), so that every case condition is linear arithmetic.
-/

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

/-- One step (of length `1` or `b`) along an arm is an edge of `G_1`. -/
theorem adj_arm {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) {p d : ℕ} (hd : d = 1 ∨ d = b) (hpL : p + d ≤ L)
    (harm : p + d ≤ c ∨ c + 1 ≤ p) : (proc k G 1).Adj (u p) (u (p + d)) := by
  rcases hd with rfl | rfl
  · exact le_proc k G 1 (hf.walk p (by omega))
  · have h := adj_skip (G := G) hk 1 (u := u) (p := p)
      (fun t ht => by rw [pow_one, hb] at ht; exact hf.walk (p + t) (by omega))
      (fun s t hs ht e => by
        rw [pow_one, hb] at hs ht
        by_contra hst
        rcases Nat.lt_or_gt_of_ne hst with h1 | h1
        · rcases harm with h2 | h2
          · exact hf.ne_left (p := p + s) (q := p + t) (by omega) (by omega) (by omega) e
          · exact hf.ne_right (p := p + s) (q := p + t) (by omega) (by omega) (by omega) e
        · rcases harm with h2 | h2
          · exact hf.ne_left (p := p + t) (q := p + s) (by omega) (by omega) (by omega) e.symm
          · exact hf.ne_right (p := p + t) (q := p + s) (by omega) (by omega) (by omega) e.symm)
    rwa [pow_one, hb] at h

theorem adj_pos {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) {p q : ℕ}
    (hpq : q = p + 1 ∨ p = q + 1 ∨ q = p + b ∨ p = q + b)
    (hpL : p ≤ L) (hqL : q ≤ L) (harm : (p ≤ c ∧ q ≤ c) ∨ (c + 1 ≤ p ∧ c + 1 ≤ q)) :
    (proc k G 1).Adj (u p) (u q) := by
  rcases hpq with h | h | h | h
  · subst h; exact adj_arm hk hb hf (Or.inl rfl) (by omega) (by omega)
  · subst h; exact (adj_arm hk hb hf (Or.inl rfl) (by omega) (by omega)).symm
  · subst h; exact adj_arm hk hb hf (Or.inr rfl) (by omega) (by omega)
  · subst h; exact (adj_arm hk hb hf (Or.inr rfl) (by omega) (by omega)).symm

/-- Walk position of the `i`-th vertex: first `v_{A (n-1)}, …, v_{A 0}`, then `w_{B 0}, …`. -/
def armPos (n c : ℕ) (A B : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < n then c - A (n - 1 - i) else c + 1 + B (i - n)

theorem path_of_arms {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    (A B : ℕ → ℕ) (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hA0 : A 0 = 0) (hAn : A (n - 1) = c) (hB0 : B 0 = 0) (hBn : B (n' - 1) = L - 1 - c)
    (hAle : ∀ i, i < n → A i ≤ c) (hBle : ∀ j, j < n' → B j ≤ L - 1 - c)
    (hAst : ∀ i, i + 1 < n → A (i + 1) = A i + 1 ∨ A i = A (i + 1) + 1 ∨
      A (i + 1) = A i + b ∨ A i = A (i + 1) + b)
    (hBst : ∀ j, j + 1 < n' → B (j + 1) = B j + 1 ∨ B j = B (j + 1) + 1 ∨
      B (j + 1) = B j + b ∨ B j = B (j + 1) + b)
    (hAinj : ∀ i j, i < n → j < n → A i = A j → i = j)
    (hBinj : ∀ i j, i < n' → j < n' → B i = B j → i = j)
    (hAB : ∀ i j, i < n → j < n' → A i = B j → A i = 0 ∨ A i = c) :
    IsPathFn (proc k G 1) (n + n') (fun i => u (armPos n c A B i)) (u 0) (u L) := by
  have hposL : ∀ i, i < n + n' → armPos n c A B i ≤ L := by
    intro i hi
    simp only [armPos]
    split_ifs with h
    · omega
    · have := hBle (i - n) (by omega); omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · show u (armPos n c A B 0) = u 0
    simp only [armPos, if_pos hn, Nat.sub_zero, hAn, Nat.sub_self]
  · show u (armPos n c A B (n + n' - 1)) = u L
    simp only [armPos]
    rw [if_neg (by omega), show n + n' - 1 - n = n' - 1 by omega, hBn]
    congr 1; omega
  · intro i hi
    show (proc k G 1).Adj (u (armPos n c A B i)) (u (armPos n c A B (i + 1)))
    simp only [armPos]
    by_cases h1 : i + 1 < n
    · rw [if_pos (by omega : i < n), if_pos h1]
      have e : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
      rw [e]
      have hs := hAst (n - 1 - (i + 1)) (by omega)
      have b1 := hAle (n - 1 - (i + 1)) (by omega)
      have b2 := hAle (n - 1 - (i + 1) + 1) (by omega)
      apply adj_pos hk hb hf <;> omega
    · by_cases h2 : i < n
      · rw [if_pos h2, if_neg h1, show n - 1 - i = 0 by omega, show i + 1 - n = 0 by omega,
          hA0, hB0]
        simpa using le_proc k G 1 (hf.walk c hcL)
      · rw [if_neg h2, if_neg h1]
        have e : i + 1 - n = (i - n) + 1 := by omega
        rw [e]
        have hs := hBst (i - n) (by omega)
        have b1 := hBle (i - n) (by omega)
        have b2 := hBle (i - n + 1) (by omega)
        apply adj_pos hk hb hf <;> omega
  · have posinj : ∀ i j, i < n + n' → j < n + n' →
        armPos n c A B i = armPos n c A B j → i = j := by
      intro i j hi hj e
      simp only [armPos] at e
      split_ifs at e with h1 h2 h2
      · have := hAle (n - 1 - i) (by omega)
        have := hAle (n - 1 - j) (by omega)
        have := hAinj (n - 1 - i) (n - 1 - j) (by omega) (by omega) (by omega)
        omega
      · have := hAle (n - 1 - i) (by omega); omega
      · have := hAle (n - 1 - j) (by omega); omega
      · have := hBinj (i - n) (j - n) (by omega) (by omega) (by omega)
        omega
    have key : ∀ i j, i < n + n' → j < n + n' → armPos n c A B i < armPos n c A B j →
        u (armPos n c A B i) ≠ u (armPos n c A B j) := by
      intro i j hi hj hlt e
      have hsum := hf.sym _ _ hlt (hposL j hj) e
      simp only [armPos] at hlt hsum e
      split_ifs at hlt hsum e with h1 h2 h2
      · have := hAle (n - 1 - i) (by omega)
        have := hAle (n - 1 - j) (by omega)
        omega
      · have hx := hAle (n - 1 - i) (by omega)
        have hy := hBle (j - n) (by omega)
        have hxy : A (n - 1 - i) = B (j - n) := by omega
        rcases hAB _ _ (by omega) (by omega) hxy with h0 | h0
        · rw [← hxy, h0] at e
          exact (hf.walk c hcL).ne (by simpa using e)
        · rw [← hxy, h0, Nat.sub_self, show c + 1 + c = L by omega] at e
          exact hne e
      · have := hAle (n - 1 - j) (by omega); omega
      · omega
    intro i j hi hj e
    by_contra hij
    have hp : armPos n c A B i ≠ armPos n c A B j := fun h => hij (posinj i j hi hj h)
    rcases Nat.lt_or_gt_of_ne hp with h | h
    · exact key i j hi hj h e
    · exact key j i hj hi h e.symm

/-- Admissible digit steps `(D, R) → (D', R')` (values `b D + R`): `+1`, `-1`, `+b`, `+1` with carry,
`-1` with borrow. -/
def Step (b D R D' R' : ℕ) : Prop :=
  (D' = D ∧ R' = R + 1) ∨ (D' = D ∧ R = R' + 1) ∨ (D' = D + 1 ∧ R' = R) ∨
  (D' = D + 1 ∧ R' = 0 ∧ R + 1 = b) ∨ (D = D' + 1 ∧ R = 0 ∧ R' + 1 = b)

theorem step_val {b D R D' R' : ℕ} (h : Step b D R D' R') :
    b * D' + R' = b * D + R + 1 ∨ b * D + R = b * D' + R' + 1 ∨
      b * D' + R' = b * D + R + b ∨ b * D + R = b * D' + R' + b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h1; omega
  · subst h1; omega
  · subst h1; rw [Nat.mul_add, Nat.mul_one]; omega
  · subst h1; rw [Nat.mul_add, Nat.mul_one]; omega
  · subst h1; rw [Nat.mul_add, Nat.mul_one]; omega

theorem le_val {b D R q s : ℕ} (hR : R < b) (h : D < q ∨ (D = q ∧ R ≤ s)) :
    b * D + R ≤ b * q + s := by
  rcases h with h | ⟨rfl, h⟩
  · have := Nat.mul_le_mul_left b (show D + 1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · omega

theorem val_inj {b D R D' R' : ℕ} (hR : R < b) (hR' : R' < b) (h : b * D + R = b * D' + R') :
    D = D' ∧ R = R' := by
  have hb : 0 < b := by omega
  have h1 : (b * D + R) / b = D := by
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hR, Nat.add_zero]
  have h2 : (b * D' + R') / b = D' := by
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hR', Nat.add_zero]
  have hD : D = D' := by rw [← h1, ← h2, h]
  subst hD
  exact ⟨rfl, by omega⟩

theorem path_of_digits {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s')
    (DA RA DB RB : ℕ → ℕ) (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hRA : ∀ i, i < n → RA i < b) (hRB : ∀ j, j < n' → RB j < b)
    (hA0 : DA 0 = 0 ∧ RA 0 = 0) (hAn : DA (n - 1) = q ∧ RA (n - 1) = s)
    (hB0 : DB 0 = 0 ∧ RB 0 = 0) (hBn : DB (n' - 1) = q' ∧ RB (n' - 1) = s')
    (hAle : ∀ i, i < n → DA i < q ∨ (DA i = q ∧ RA i ≤ s))
    (hBle : ∀ j, j < n' → DB j < q' ∨ (DB j = q' ∧ RB j ≤ s'))
    (hAst : ∀ i, i + 1 < n → Step b (DA i) (RA i) (DA (i + 1)) (RA (i + 1)))
    (hBst : ∀ j, j + 1 < n' → Step b (DB j) (RB j) (DB (j + 1)) (RB (j + 1)))
    (hAinj : ∀ i j, i < n → j < n → DA i = DA j → RA i = RA j → i = j)
    (hBinj : ∀ i j, i < n' → j < n' → DB i = DB j → RB i = RB j → i = j)
    (hAB : ∀ i j, i < n → j < n' → DA i = DB j → RA i = RB j →
      (DA i = 0 ∧ RA i = 0) ∨ (DA i = q ∧ RA i = s)) :
    IsPathFn (proc k G 1) (n + n')
      (fun i => u (armPos n c (fun i => b * DA i + RA i) (fun j => b * DB j + RB j) i))
      (u 0) (u L) := by
  refine path_of_arms hk hb hf hcL hL hne _ _ n n' hn hn' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show b * DA 0 + RA 0 = 0
    rw [hA0.1, hA0.2]; simp
  · show b * DA (n - 1) + RA (n - 1) = c
    rw [hAn.1, hAn.2, hc]
  · show b * DB 0 + RB 0 = 0
    rw [hB0.1, hB0.2]; simp
  · show b * DB (n' - 1) + RB (n' - 1) = L - 1 - c
    rw [hBn.1, hBn.2, hc']
  · intro i hi
    show b * DA i + RA i ≤ c
    rw [hc]; exact le_val (hRA i hi) (hAle i hi)
  · intro j hj
    show b * DB j + RB j ≤ L - 1 - c
    rw [hc']; exact le_val (hRB j hj) (hBle j hj)
  · intro i hi; exact step_val (hAst i hi)
  · intro j hj; exact step_val (hBst j hj)
  · intro i j hi hj e
    obtain ⟨h1, h2⟩ := val_inj (hRA i hi) (hRA j hj) e
    exact hAinj i j hi hj h1 h2
  · intro i j hi hj e
    obtain ⟨h1, h2⟩ := val_inj (hRB i hi) (hRB j hj) e
    exact hBinj i j hi hj h1 h2
  · intro i j hi hj e
    obtain ⟨h1, h2⟩ := val_inj (hRA i hi) (hRB j hj) e
    rcases hAB i j hi hj h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; show b * DA i + RA i = 0
      rw [h3, h4]; simp
    · right; show b * DA i + RA i = c
      rw [h3, h4, hc]

theorem mul_odd_mod {b q : ℕ} (hb : b % 2 = 1) : (b * q) % 2 = q % 2 := by
  rw [Nat.mul_mod, hb, Nat.one_mul, Nat.mod_mod]

theorem len_bound {b q q' e s s' M : ℕ} (hM : M = q + q' + e) (he : e ≤ 2 * b) :
    b * M ≤ (b * q + s + (b * q' + s')) + 2 * b ^ 2 := by
  subst hM
  have h1 := Nat.mul_le_mul_left b he
  have h2 : b * (q + q' + e) = b * q + b * q' + b * e := by ring
  have h3 : b * (2 * b) = 2 * b ^ 2 := by ring
  omega


macro "midpath_tac" : tactic => `(tactic| first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))

/-- Case `s' = 0`, `s = 0` (the repaired `Q_0`): `v_0 v_1 v_{1+b} … v_{1+(q-1)b} v_{2+(q-1)b} … v_{qb}`. -/
theorem path_c2 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb' : s' < b) (hs : s = 0) (hs' : s' = 0) :
    ∃ f, IsPathFn (proc k G 1) (q + b + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i < 1 then 0 else if i ≤ q then i - 1 else if i + 1 < q + b then q - 1 else q)
    (fun i => if i < 1 then 0 else if i ≤ q then 1 else if i + 1 < q + b then i - q + 1 else 0)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + b) (s' + q' + 1) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by intro i j hi hj h1 h2; beta_reduce at h1 h2; split_ifs at h1 h2 <;> omega) (by midpath_tac)
    (by midpath_tac)⟩

/-- Case `s' = 0`, `s > 0`: `v_0 v_1 v_{1+b} … v_{1+qb} v_{2+qb} … v_{qb+s}`. -/
theorem path_c1 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb : s < b) (hsb' : s' < b) (hs : 0 < s) (hs' : s' = 0) :
    ∃ f, IsPathFn (proc k G 1) (q + s + 1 + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i < 1 then 0 else if i ≤ q + 1 then i - 1 else q)
    (fun i => if i < 1 then 0 else if i ≤ q + 1 then 1 else i - q)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + s + 1) (s' + q' + 1) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by intro i j hi hj h1 h2; beta_reduce at h1 h2; split_ifs at h1 h2 <;> omega)
    (by midpath_tac) (by midpath_tac)⟩

/-- Case `s' > 0`, `s > s'`: `v_0 v_b … v_{qb} v_{qb-1} … v_{(q-1)b+s} v_{qb+s}`. -/
theorem path_c3 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb : s < b) (hsb' : s' < b) (hs : s' < s) (hs' : 0 < s') :
    ∃ f, IsPathFn (proc k G 1) (q + b - s + 2 + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i ≤ q then i else if i ≤ q + b - s then q - 1 else q)
    (fun i => if i ≤ q then 0 else if i ≤ q + b - s then b - (i - q) else s)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + b - s + 2) (s' + q' + 1) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac)⟩

/-- Case `s' > 0`, `s ≤ s'`: `v_0 v_b … v_{qb} v_{qb+1} … v_{qb+s}`. -/
theorem path_c4 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb : s < b) (hsb' : s' < b) (hs : s ≤ s') (hs' : 0 < s') :
    ∃ f, IsPathFn (proc k G 1) (q + s + 1 + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i ≤ q then i else q)
    (fun i => if i ≤ q then 0 else i - q)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + s + 1) (s' + q' + 1) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac) (by midpath_tac)
    (by midpath_tac) (by midpath_tac)⟩

end MidPathAux

open MidPathAux in
theorem FoldWalk.midpath {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) :
    ∃ (m : ℕ) (f : ℕ → V), IsPathFn (proc k G 1) m f (u 0) (u L) ∧ Even m ∧ 2 * (k - 1) ≤ m ∧
      (k - 1) * (m - 1) ≤ L - 1 + 2 * (k - 1) ^ 2 := by
  have hk3 : 3 ≤ k := by omega
  obtain ⟨r, hr⟩ := heven
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨b, hb⟩ : ∃ b, k - 1 = b := ⟨_, rfl⟩
  rw [hb] at hlarge ⊢
  have hb3 : 3 ≤ b := by omega
  have hbodd : b % 2 = 1 := by omega
  obtain ⟨q, s, hc, hsb⟩ : ∃ q s, c = b * q + s ∧ s < b :=
    ⟨c / b, c % b, (Nat.div_add_mod c b).symm, Nat.mod_lt _ (by omega)⟩
  obtain ⟨q', s', hc', hsb'⟩ : ∃ q s, L - 1 - c = b * q + s ∧ s < b :=
    ⟨(L - 1 - c) / b, (L - 1 - c) % b, (Nat.div_add_mod _ b).symm, Nat.mod_lt _ (by omega)⟩
  have hmq := mul_odd_mod (q := q) hbodd
  have hmq' := mul_odd_mod (q := q') hbodd
  have hq2 : 2 * b ≤ q := by
    by_contra h
    have h1 := Nat.mul_le_mul_left b (show q + 1 ≤ 2 * b by omega)
    have h2 : b * (q + 1) = b * q + b := by ring
    have h3 : b * (2 * b) = 2 * b ^ 2 := by ring
    omega
  have hq : 2 ≤ q := by omega
  rcases Nat.eq_zero_or_pos s' with hs0 | hs0
  · rcases Nat.eq_zero_or_pos s with hs1 | hs1
    · obtain ⟨f, hpf⟩ := path_c2 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb' hs1 hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q') (e := b)
          (M := q + b + (s' + q' + 1) - 1) (by omega) (by omega)
        omega
    · obtain ⟨f, hpf⟩ := path_c1 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb hsb' hs1 hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q') (e := s + 1)
          (M := q + s + 1 + (s' + q' + 1) - 1) (by omega) (by omega)
        omega
  · by_cases h3 : s' < s
    · obtain ⟨f, hpf⟩ := path_c3 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb hsb' h3 hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q')
          (e := b - s + 2 + s') (M := q + b - s + 2 + (s' + q' + 1) - 1) (by omega) (by omega)
        omega
    · obtain ⟨f, hpf⟩ := path_c4 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb hsb' (by omega) hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q')
          (e := s + s' + 1) (M := q + s + 1 + (s' + q' + 1) - 1) (by omega) (by omega)
        omega

end Cycbp
