module

public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Common notation for the mixed-rank product theorem. -/
noncomputable section
open Module Finset
open scoped Classical

namespace FT

def qnum (q : ℝ) (k : ℕ) : ℝ := (q^k - 1)/(q-1)

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

def ip {α : Type} [Fintype α] (f g : α → ℝ) : ℝ :=
  avg (fun x => f x * g x)

def dens {α : Type} [Fintype α] (F : Finset α) : ℝ :=
  (F.card : ℝ) / Fintype.card α

def ind {α : Type} (F : Finset α) (x : α) : ℝ := if x ∈ F then 1 else 0

abbrev Gr (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {A : Submodule K V // finrank K A = k}

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ}

instance instGrFintype : Fintype (Gr K V k) := by
  letI : Finite V := Module.finite_of_finite K
  letI : Finite (Submodule K V) := Finite.of_injective (fun A : Submodule K V => (A : Set V)) SetLike.coe_injective
  exact Fintype.ofFinite _

def star (k : ℕ) (P : Submodule K V) : Finset (Gr K V k) :=
  univ.filter fun A => P ≤ A.val

def inside (k : ℕ) (D : Submodule K V) : Finset (Gr K V k) :=
  univ.filter fun A => A.val ≤ D

def neighbors (b : ℕ) (A : Submodule K V) : Finset (Gr K V b) :=
  univ.filter fun B => Disjoint A B.val

def disjAvg (a : ℕ) {b : ℕ} (f : Gr K V b → ℝ) (A : Gr K V a) : ℝ :=
  (∑ B ∈ neighbors b A.val, f B) / (neighbors b A.val).card

def ratio (F : Finset (Gr K V k)) : ℝ :=
  dens F / (qnum (Fintype.card K) k / qnum (Fintype.card K) (finrank K V))


variable {q : ℝ} {a b : ℕ}

lemma card_ge_two (K : Type) [Field K] [Fintype K] : (2 : ℝ) ≤ Fintype.card K := by
  exact_mod_cast Fintype.one_lt_card (α := K)

@[simp] lemma qnum_zero (q : ℝ) : qnum q 0 = 0 := by simp [qnum]

lemma qnum_one (hq : 1 < q) : qnum q 1 = 1 := by
  simp [qnum, sub_ne_zero.mpr (ne_of_gt hq)]

lemma qnum_pos (hq : 1 < q) (ha : 0 < a) : 0 < qnum q a :=
  div_pos (sub_pos.mpr (one_lt_pow₀ hq ha.ne')) (by linarith)

lemma qnum_add (_hq : 1 < q) (a b : ℕ) :
    qnum q (a+b) = qnum q a + q^a * qnum q b := by
  unfold qnum
  rw [pow_add]
  field_simp
  ring

lemma qnum_strictMono (hq : 1 < q) : StrictMono (qnum q) := by
  intro a b hab
  exact div_lt_div_of_pos_right (sub_lt_sub_right (pow_lt_pow_right₀ hq hab) _) (by linarith)

lemma qnum_mono (hq : 1 < q) (hab : a ≤ b) : qnum q a ≤ qnum q b :=
  (qnum_strictMono hq).monotone hab

lemma two_mul_qnum_lt (hq : 1 < q) (ha : 0 < a) (hb : 2*a ≤ b) :
    2 * qnum q a < qnum q b := by
  apply lt_of_lt_of_le _ (qnum_mono hq hb)
  rw [two_mul a, qnum_add hq]
  nlinarith [qnum_pos hq ha, one_lt_pow₀ hq ha.ne']

end FT
