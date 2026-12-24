module

public import LargeN.Defs

@[expose] public section

/-!
# Statements

Every part of the proof is stated here once, as a `Prop`. A module proves its own statement and
takes the others as hypotheses. Section numbers follow the argument.

Pairs are counted as ordered pairs, so counts of edges are doubled.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

/-! ## The two regimes (Section 2) -/

/-- Theorem 2.1. -/
def Far : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ n₂ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (S : Finset V),
    IsTour adj → n₂ ≤ #S → ¬ DistLT adj S (δ * #S ^ 2) →
    ∃ m : ℕ, Unc adj S m ∧ (m : ℝ) ≤ #S / 2 + ε * #S

/-- Theorem 2.2. -/
def Near : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ n₁ : ℕ,
    ∀ (V : Type) (adj : V → V → Prop) (S : Finset V),
    IsTour adj → n₁ ≤ #S → DistLT adj S (δ * #S ^ 2) →
    ∃ E ⊆ S, (#E : ℝ) ≤ ε * #S ∧ ∀ k, Unc adj E k →
      ∃ m, Unc adj S m ∧ (m + 3 * yus #S ≤ (#S).choose 2 ∨ (m : ℝ) ≤ k + (1 / 2 + ε) * #S)

/-! ## Completion (Section 6) -/

variable {V : Type}

/-- A triangle of the graph `G` that meets exactly two classes. -/
def TwoClass (c : V → Fin 3) (G : V → V → Prop) (T : Finset V) : Prop :=
  ∃ u v z, u ≠ v ∧ c u = c v ∧ c z ≠ c u ∧ G u v ∧ G u z ∧ G v z ∧ T = {u, v, z}

/-- Theorem 6.1, sufficiency, with tolerance `τ`. -/
def CompletionStmt (τ : ℝ) : Prop :=
  ∃ n₃ : ℕ, ∀ (V : Type) (A : Finset V) (c : V → Fin 3) (G : V → V → Prop),
    (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → n₃ ≤ #A →
    (∀ i, |(#{v ∈ A | c v = i} : ℝ) - #A / 3| ≤ τ * #A) →
    (∀ v ∈ A, (#{u ∈ A | u ≠ v ∧ ¬ G v u} : ℝ) ≤ τ * #A) →
    (∀ v ∈ A, Even #{u ∈ A | G v u}) →
    #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 ≠ c p.2} =
      2 * #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 = c p.2} →
    ∃ D : Finset (Finset V), (∀ T ∈ D, T ⊆ A ∧ TwoClass c G T) ∧
      ∀ x ∈ A, ∀ y ∈ A, G x y → ∃! T, T ∈ D ∧ x ∈ T ∧ y ∈ T

/-! ## Near cyclic blow-ups (Section 7) -/

/-- Number of `u ∈ A` other than `v` with `U v u`. -/
def degIn (A : Finset V) (U : V → V → Prop) (v : V) : ℕ := #{u ∈ A | u ≠ v ∧ U v u}

/-- Twice the excess: `U` is the set of used pairs, unused cross pairs count `1`, unused internal
pairs count `-2`. -/
def exc (A : Finset V) (c : V → Fin 3) (U : V → V → Prop) : ℤ :=
  (#{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ c p.1 ≠ c p.2} : ℤ) -
    2 * #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ c p.1 = c p.2}

/-- Number of defects at `v`. -/
def defAt (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3) (v : V) : ℕ :=
  #{u ∈ A | (c v = c u + 1 ∧ adj v u) ∨ (c u = c v + 1 ∧ adj u v)}

/-- The error of `w` in role `i`. -/
def err (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3) (w : V) (i : Fin 3) : ℕ :=
  #{u ∈ A | (c u = i + 1 ∧ adj u w) ∨ (c u = i + 2 ∧ adj w u)}

/-- The state of the core used throughout Section 7: class sizes, all defects, defects at a
vertex. -/
def CoreOK (η : ℝ) (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3) : Prop :=
  (∀ i, |(#{v ∈ A | c v = i} : ℝ) - #A / 3| ≤ η ^ 2 * #A / 400) ∧
  (#(defects adj A c) : ℝ) ≤ η ^ 3 * #A ^ 2 / 400 ∧
  ∀ v ∈ A, (defAt adj A c v : ℝ) ≤ 3 * η * #A

/-- 7.1, with (E1), (E2), (E3). -/
def PartitionStmt (η : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (S : Finset V), IsTour adj → n₀ ≤ #S →
    DistLT adj S (η ^ 3 / 2000 * #S ^ 2) →
    ∃ E ⊆ S, ∃ c : V → Fin 3, (#E : ℝ) ≤ η ^ 2 * #(S \ E) / 900 ∧ CoreOK η adj (S \ E) c ∧
      ∀ w ∈ E, ∀ i, η * #(S \ E) < err adj (S \ E) c w i

/-- Lemma 7.1. `P i`, `M i` are the sizes of the cells `A_i⁺` (out-neighbours of `w`) and
`A_i⁻`. A cell is a pair `(i, s)` with `s = true` for `+`. The pair `(A_i⁺, A_{i+1}⁻)` is
forbidden. -/
def CellsStmt : Prop :=
  ∀ (P M : Fin 3 → ℝ) (N s e : ℝ), (∀ i, 0 ≤ P i) → (∀ i, 0 ≤ M i) → ∑ i, (P i + M i) = N →
    0 ≤ s → s ≤ N / 100 → 0 ≤ e → e ≤ N / 10 →
    (∀ i, |P i + M i - N / 3| ≤ s) → (∀ i, e ≤ M (i + 1) + P (i + 2)) →
    ∃ f : Fin 3 × Bool → Fin 3 × Bool → ℝ,
      (∀ I J, 0 ≤ f I J) ∧ (∀ I J, f I J = f J I) ∧ (∀ I J, I.1 = J.1 → f I J = 0) ∧
      (∀ i, f (i, true) (i + 1, false) = 0) ∧
      (∀ i, ∑ J, f (i, true) J ≤ P i) ∧ (∀ i, ∑ J, f (i, false) J ≤ M i) ∧
      2 * (N / 3 + e - s) ≤ ∑ I, ∑ J, f I J

/-- 7.2 for one vertex `w`: conditions (P1) and (P2). `U` is the set of used pairs. -/
def OneVertexStmt (η : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3)
    (U : V → V → Prop) (w : V) (k : ℕ),
    IsTour adj → (∀ x y, U x y → U y x) → n₀ ≤ #A → w ∉ A → (k : ℝ) ≤ η ^ 2 * #A / 900 →
    CoreOK η adj A c → (∀ v ∈ A, degIn A U v ≤ k) → (∀ i, η * #A < err adj A c w i) →
    ∃ D : Finset (Finset V), IsPack adj (insert w A) D ∧ (∀ T ∈ D, w ∈ T) ∧
      (∀ x ∈ A, ∀ y ∈ A, Cov D x y → ¬ U x y) ∧ (∀ v ∈ A, degIn A (Cov D) v ≤ 1) ∧
      #{v ∈ A | ¬ Cov D w v} ≤ 2 ∧
      2 * ((#A : ℝ) / 3 + 100 * (k + 1)) ≤ #{p ∈ A ×ˢ A | Cov D p.1 p.2 ∧ c p.1 ≠ c p.2}

/-- 7.2 for all vertices of `E`, with the resulting change of the excess (Lemma 7.2). -/
def ExceptStmt (η : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (A E : Finset V) (c : V → Fin 3),
    IsTour adj → n₀ ≤ #A → Disjoint E A → (#E : ℝ) ≤ η ^ 2 * #A / 900 → CoreOK η adj A c →
    (∀ w ∈ E, ∀ i, η * #A < err adj A c w i) →
    ∃ D : Finset (Finset V), IsPack adj (E ∪ A) D ∧ (∀ x ∈ E, ∀ y ∈ E, ¬ Cov D x y) ∧
      (∀ v ∈ A, degIn A (Cov D) v ≤ #E) ∧
      #{p ∈ E ×ˢ A | ¬ Cov D p.1 p.2} ≤ 2 * #E ∧
      exc A c (Cov D) + 600 * #E * (#E + 1) ≤ exc A c (fun _ _ => False) ∧
      exc A c (fun _ _ => False) ≤ exc A c (Cov D) + #E * #A

/-- 7.4, removing the defects. -/
def DefectStmt (η : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3)
    (U : V → V → Prop), IsTour adj → (∀ x y, U x y → U y x) → n₀ ≤ #A → CoreOK η adj A c →
    (∀ v ∈ A, (degIn A U v : ℝ) ≤ η * #A) →
    ∃ D : Finset (Finset V), IsPack adj A D ∧ (∀ x y, Cov D x y → ¬ U x y) ∧
      (∀ v ∈ A, (degIn A (Cov D) v : ℝ) ≤ 9 * η * #A) ∧
      (∀ p ∈ defects adj A c, U p.1 p.2 ∨ Cov D p.1 p.2) ∧
      exc A c (fun x y => U x y ∨ Cov D x y) ≤ exc A c U ∧
      exc A c U ≤ exc A c (fun x y => U x y ∨ Cov D x y) + 6 * #(defects adj A c)

/-- 7.4, raising the excess with triples inside class `0`. -/
def RaiseStmt (η : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3)
    (U : V → V → Prop) (R : ℕ), IsTour adj → (∀ x y, U x y → U y x) → n₀ ≤ #A →
    (#A : ℝ) / 4 ≤ #{v ∈ A | c v = 0} → (∀ v ∈ A, (degIn A U v : ℝ) ≤ 10 * η * #A) →
    exc A c U ≤ 2 * R → (R : ℝ) ≤ 1.05 * #A → -(η ^ 2 * #A ^ 2 / 400) ≤ (exc A c U : ℝ) →
    ∃ D : Finset (Finset V), IsPack adj A D ∧ (∀ x y, Cov D x y → ¬ U x y) ∧
      (∀ T ∈ D, ∀ v ∈ T, c v = 0) ∧ (∀ v ∈ A, (degIn A (Cov D) v : ℝ) ≤ 3 * η * #A) ∧
      2 * (R : ℤ) - 10 ≤ exc A c (fun x y => U x y ∨ Cov D x y) ∧
      exc A c (fun x y => U x y ∨ Cov D x y) ≤ 2 * R

/-- 7.5, the leave. -/
def LeaveStmt : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) (A : Finset V) (c : V → Fin 3) (G : V → V → Prop) (L : ℕ),
    (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → n₀ ≤ #A →
    (∀ i, |(#{v ∈ A | c v = i} : ℝ) - #A / 3| ≤ #A / 100) →
    (∀ v ∈ A, (#{u ∈ A | u ≠ v ∧ ¬ G v u} : ℝ) ≤ #A / 1000) →
    (∀ i, 3 * #{v ∈ A | c v = i} + 190 ≤ 2 * L) → (L : ℝ) ≤ 1.1 * #A →
    #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 ≠ c p.2} % 4 = (2 * L) % 4 →
    ∃ F : V → V → Prop, (∀ x y, F x y → F y x) ∧
      (∀ x y, F x y → x ∈ A ∧ y ∈ A ∧ G x y ∧ c x ≠ c y) ∧
      (∀ v ∈ A, #{u ∈ A | F v u} ≤ 4 ∧ #{u ∈ A | F v u} % 2 = #{u ∈ A | G v u} % 2) ∧
      #{p ∈ A ×ˢ A | F p.1 p.2} = 2 * L

/-- 7.4 to 7.6: everything after the vertices of `E` are treated. -/
def CoreStmt (η : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3)
    (U : V → V → Prop) (R : ℕ), IsTour adj → (∀ x y, U x y → U y x) → n₀ ≤ #A →
    CoreOK η adj A c → (∀ v ∈ A, (degIn A U v : ℝ) ≤ η * #A) →
    (∀ i, 3 * #{v ∈ A | c v = i} + 200 ≤ 2 * R) → (R : ℝ) ≤ 1.05 * #A →
    exc A c U ≤ 2 * R → -(η ^ 2 * #A ^ 2 / 500) ≤ (exc A c U : ℝ) →
    ∃ D : Finset (Finset V), IsPack adj A D ∧ (∀ x y, Cov D x y → ¬ U x y) ∧
      #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ ¬ Cov D p.1 p.2} ≤ 2 * R

/-! ## Samples stay far (Lemma 4.3) -/

/-- Probability of `E U`, where `U` contains each element of `S` independently with
probability `p`. -/
def bern (p : ℝ) (S : Finset V) (E : Finset V → Prop) : ℝ :=
  ∑ U ∈ S.powerset with E U, p ^ #U * (1 - p) ^ (#S - #U)

/-- Chebyshev bounds for the number of chosen elements of `C` and of chosen ordered pairs
of `B`. -/
def BernStmt : Prop :=
  ∀ (V : Type) (S : Finset V) (p t : ℝ), 0 ≤ p → p ≤ 1 → 0 < t →
    (∀ C ⊆ S, bern p S (fun U => t ≤ |(#(C ∩ U) : ℝ) - p * #C|) ≤ p * #S / t ^ 2) ∧
    ∀ B ⊆ S.offDiag, bern p S (fun U => t ≤ |(#{q ∈ B | q.1 ∈ U ∧ q.2 ∈ U} : ℝ) - p ^ 2 * #B|) ≤
      (2 * p ^ 2 * #S ^ 2 + 4 * p ^ 3 * #S ^ 3) / t ^ 2

/-- Lemma 4.3. -/
def SampleStmt : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → ∃ M : ℝ,
    ∀ (V : Type) (adj : V → V → Prop) (S : Finset V) (p : ℝ), IsTour adj → 0 < p → p ≤ 1 →
    M ≤ p * #S → ¬ DistLT adj S (δ * #S ^ 2) →
    bern p S (fun U => DistLT adj U (δ' * #U ^ 2)) ≤ κ

end LargeN
