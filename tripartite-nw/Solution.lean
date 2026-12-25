module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace TripartiteNW

abbrev Graph (r n : ℕ) := SimpleGraph (Fin r × Fin n)

variable {r n : ℕ}

def Partite (H : Graph r n) : Prop :=
  ∀ ⦃u v⦄, H.Adj u v → u.1 ≠ v.1

open scoped Classical in
noncomputable def partDeg (H : Graph r n) (v : Fin r × Fin n) (j : Fin r) : ℕ :=
  ∑ y : Fin n, if H.Adj v (j, y) then 1 else 0

def Divisible (H : Graph r n) : Prop :=
  ∀ v i j, i ≠ v.1 → j ≠ v.1 → partDeg H v i = partDeg H v j

/-- In an r-partite graph an r-clique has exactly one vertex in each part.
The function t lists these vertices as (i, t i). -/
def Decomposable (H : Graph r n) : Prop :=
  ∃ T : Finset (Fin r → Fin n),
    (∀ t ∈ T, ∀ i j, i ≠ j → H.Adj (i, t i) (j, t j)) ∧
    ∀ i j x y, H.Adj (i, x) (j, y) → ∃! t, t ∈ T ∧ t i = x ∧ t j = y

def Conj (r : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ H : Graph r n, Partite H → Divisible H →
    (∀ v j, j ≠ v.1 → r * n ≤ (r + 1) * partDeg H v j) → Decomposable H

open scoped Classical

noncomputable def pairSum (H : Graph 3 n) (i j : Fin 3) (w : Fin n → Fin n → ℤ) : ℤ :=
  ∑ x, ∑ y, if H.Adj (i, x) (j, y) then w x y else 0

/-- Count each edge between two fixed parts by the unique clique containing it. -/
theorem bridge (H : Graph 3 n) (T : Finset (Fin 3 → Fin n))
    (cl : ∀ t ∈ T, ∀ i j, i ≠ j → H.Adj (i, t i) (j, t j))
    (cov : ∀ i j x y, H.Adj (i, x) (j, y) → ∃! t, t ∈ T ∧ t i = x ∧ t j = y)
    (i j : Fin 3) (hij : i ≠ j) (w : Fin n → Fin n → ℤ) :
    pairSum H i j w = ∑ t ∈ T, w (t i) (t j) := by
  have cell (x y : Fin n) :
      (if H.Adj (i, x) (j, y) then w x y else 0) =
        ∑ t ∈ T, if t i = x then (if t j = y then w x y else 0) else 0 := by
    split
    next h =>
      obtain ⟨t, ⟨ht, hx, hy⟩, hu⟩ := cov i j x y h
      rw [Finset.sum_eq_single_of_mem t ht]
      · simp [hx, hy]
      · intro s hs hst
        split
        next hi =>
          exact ite_eq_right (fun hj => hst (hu s ⟨hs, hi, hj⟩))
        rfl
    next h =>
      symm
      apply Finset.sum_eq_zero
      intro t ht
      split
      next hi =>
        exact ite_eq_right (fun hj : t j = y => h (hi ▸ hj ▸ cl t ht i j hij))
      rfl
  unfold pairSum
  simp_rw [cell]
  rw [show (∑ x, ∑ y, ∑ t ∈ T, if t i = x then (if t j = y then w x y else 0) else 0) =
      ∑ x, ∑ t ∈ T, ∑ y, if t i = x then (if t j = y then w x y else 0) else 0 from
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single_of_mem (t i) (Finset.mem_univ _)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

abbrev Label := Fin 4

def ok (a b : Label) : Bool :=
  !((a == 0 && b == 1) || (a == 1 && b == 0) ||
    (a == 2 && b == 2) || (a == 3 && b == 3))

def F (a b : Label) : ℤ := if (a < 2 ↔ b < 2) then 2 else -1

def G (a b : Label) : ℤ :=
  if a = 0 ∧ b = 0 then 2 else
  if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else
  if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then -1 else 0

def tri (w : Label → Label → ℤ) (a b c : Label) := w a b + w a c + w b c

set_option maxRecDepth 4096 in
theorem localRule : ∀ a b c : Label, ok a b → ok a c → ok b c →
    0 ≤ tri F a b c ∧ (tri F a b c = 0 → 4 ∣ tri G a b c) := by decide

variable {q : ℕ}

def lab (x : Fin (4 * q)) : Label := (finProdFinEquiv.symm x : Fin 4 × Fin q).1

def host (q : ℕ) : Graph 3 (4 * q) where
  Adj u v := u.1 ≠ v.1 ∧ ok (lab u.2) (lab v.2)
  symm := by
    have h : ∀ a b, ok a b → ok b a := by decide
    exact ⟨fun _ _ e => ⟨Ne.symm e.1, h _ _ e.2⟩⟩
  loopless := by exact ⟨fun _ h => h.1 rfl⟩

theorem lab_e (a : Label) (z : Fin q) : lab (finProdFinEquiv (a,z)) = a := by
  unfold lab
  rw [Equiv.symm_apply_apply]


theorem degree (v : Fin 3 × Fin (4 * q)) (j : Fin 3) (hj : j ≠ v.1) :
    partDeg (host q) v j = 3 * q := by
  have cnt : ∀ a : Label, (∑ b : Label, if ok a b then (1 : ℕ) else 0) = 3 := by decide
  unfold partDeg
  rw [← (finProdFinEquiv (m := 4) (n := q)).sum_comp, Fintype.sum_prod_type]
  conv => rhs; rw [← cnt (lab v.2), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [host, ne_eq, Ne.symm hj, not_false_eq_true, true_and, lab_e]
  simp [mul_comm]

def block (w : Label → Label → ℤ) : ℤ :=
  ∑ a : Label, ∑ b : Label, if ok a b then w a b else 0

theorem total (i j : Fin 3) (h : i ≠ j) (w : Label → Label → ℤ) :
    pairSum (host q) i j (fun x y => w (lab x) (lab y)) = block w * q * q := by
  let e : Label × Fin q ≃ Fin (4 * q) := finProdFinEquiv
  have reindex (f : Fin (4 * q) → ℤ) :
      ∑ x, f x = ∑ a : Label, ∑ z : Fin q, f (e (a,z)) := by
    rw [← e.sum_comp f, Fintype.sum_prod_type]
  unfold pairSum
  rw [reindex]
  simp_rw [show ∀ x : Fin (4 * q), (∑ y, if (host q).Adj (i,x) (j,y)
      then w (lab x) (lab y) else 0) =
      ∑ b : Label, ∑ z : Fin q, if (host q).Adj (i,x) (j,e (b,z))
      then w (lab x) (lab (e (b,z))) else 0 from fun x => reindex _]
  simp only [e, host, ne_eq, h, not_false_eq_true, true_and, lab_e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, block]
  ring

theorem obstruction (hq : Odd q) : ¬ Decomposable (host q) := by
  rintro ⟨T, cl, cov⟩
  let score (w : Label → Label → ℤ) (t : Fin 3 → Fin (4*q)) :=
    tri w (lab (t 0)) (lab (t 1)) (lab (t 2))
  have count (w : Label → Label → ℤ) :
      ∑ t ∈ T, score w t = 3 * block w * q * q := by
    have pair (i j : Fin 3) (h : i ≠ j) :
        ∑ t ∈ T, w (lab (t i)) (lab (t j)) = block w * q * q :=
      (bridge _ T cl cov i j h (fun x y => w (lab x) (lab y))).symm.trans (total i j h w)
    simp only [score, tri, Finset.sum_add_distrib]
    rw [pair 0 1 (by decide), pair 0 2 (by decide), pair 1 2 (by decide)]
    ring
  have rule (t) (ht : t ∈ T) : 0 ≤ score F t ∧ (score F t = 0 → 4 ∣ score G t) :=
    localRule _ _ _ (cl t ht 0 1 (by decide)).2 (cl t ht 0 2 (by decide)).2
      (cl t ht 1 2 (by decide)).2
  have zero : ∀ t ∈ T, score F t = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun t ht => (rule t ht).1)).mp
    rw [count, show block F = 0 by decide]
    ring
  have d : 4 ∣ ∑ t ∈ T, score G t :=
    Finset.dvd_sum fun t ht => (rule t ht).2 (zero t ht)
  rw [count, show block G = 2 by decide] at d
  obtain ⟨k, rfl⟩ := hq
  push_cast at d
  obtain ⟨z, hz⟩ := d
  have impossible : (2 : ℤ) = 4 * (z - 6 * k * k - 6 * k - 1) := by
    linarith
  omega

theorem family (q : ℕ) (hq : Odd q) :
    ∃ H : Graph 3 (4 * q), Partite H ∧ Divisible H ∧
      (∀ v j, j ≠ v.1 → partDeg H v j = 3 * q) ∧ ¬ Decomposable H := by
  exact ⟨host q, fun _ _ h => h.1, fun v i j hi hj =>
    (degree v i hi).trans (degree v j hj).symm, degree, obstruction hq⟩

theorem disproof : ¬ Conj 3 := by
  rintro ⟨n₀, h⟩
  obtain ⟨H, hp, hd, deg, bad⟩ := family (2 * n₀ + 1) ⟨n₀, rfl⟩
  apply bad (h _ (by omega) H hp hd ?_)
  intro v j hj
  rw [deg v j hj]
  omega

end TripartiteNW
