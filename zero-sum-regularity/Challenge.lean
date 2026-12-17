module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic

public section
/- Modified from Google DeepMind's PaperLib, Apache-2.0 (PaperLib/LICENSE).
   Extracted the statement definitions from RadoNumber and HomogeneousRegularity
   at 6fbdced1be1cb1154052f19f5ca64052e32dc819, omitting lemmas and exposing toPNatVec. -/
namespace Combinatorics

@[expose] def toPNatVec {ι : Type*} {n : ℕ} (x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}) : ι → ℕ+ :=
  fun i ↦ ⟨(x i).1, (x i).2.1⟩

def linearEqSolSet {ι : Type*} [Fintype ι] (c : ι → ℤ) (d : ℤ) : Set (ι → ℕ+) :=
  {x | ∑ i : ι, c i * ((x i : ℕ) : ℤ) = d}

def IsMonoTuple {ι α κ : Type*} (χ : α → κ) (x : ι → α) : Prop :=
  ∃ c : κ, ∀ i : ι, χ (x i) = c

def IsZeroSumTuple {ι α : Type*} [Fintype ι] (r : ℕ) (χ : α → Fin r) (x : ι → α) : Prop :=
  (∑ i : ι, (χ (x i)).1) % r = 0

def HasMonoSolAt {ι : Type*} (S : Set (ι → ℕ+)) (r n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
    ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsMonoTuple χ x

def HasZeroSumSolAt {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) (r n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
    ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsZeroSumTuple r χ x

noncomputable def radoNumber {ι : Type*} (S : Set (ι → ℕ+)) (r : ℕ) : ℕ∞ :=
  sInf {z : ℕ∞ | ∃ n : ℕ, HasMonoSolAt S r n ∧ z = (n : ℕ∞)}

noncomputable def zeroSumRadoNumber {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) (r : ℕ) : ℕ∞ :=
  sInf {z : ℕ∞ | ∃ n : ℕ, HasZeroSumSolAt S r n ∧ z = (n : ℕ∞)}

def homogRegularFamily (k r : ℕ) : Set (Fin k → ℤ) :=
  {c | (∀ i : Fin k, c i ≠ 0) ∧ radoNumber (linearEqSolSet c 0) r ≠ ⊤}

def homogZeroSumRegularFamily (k : ℕ) : Set (Fin k → ℤ) :=
  {c | (∀ i : Fin k, c i ≠ 0) ∧ zeroSumRadoNumber (linearEqSolSet c 0) k ≠ ⊤}

def ZeroSumThreeStrictSubfamilyConjecture : Prop :=
  homogZeroSumRegularFamily 3 ⊂ homogRegularFamily 3 2

def ZeroSumStrictSuperfamilyConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → homogRegularFamily k k ⊂ homogZeroSumRegularFamily k

def ZeroSumSubfamilyPredColorConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → homogZeroSumRegularFamily k ⊆ homogRegularFamily k (k - 1)

end Combinatorics

open Combinatorics
namespace ZeroSum

theorem classification (k : ℕ) (hk : 3 ≤ k) :
    homogZeroSumRegularFamily k = homogRegularFamily k 2 := by sorry

theorem finite_iff (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ) (hc : ∀ i, c i ≠ 0) :
    zeroSumRadoNumber (linearEqSolSet c 0) k ≠ ⊤ ↔
      radoNumber (linearEqSolSet c 0) 2 ≠ ⊤ := by sorry

theorem problemOne : ¬ ZeroSumThreeStrictSubfamilyConjecture := by sorry

theorem problemTwo : ZeroSumStrictSuperfamilyConjecture := by sorry

theorem reverseStrict (k : ℕ) (hk : 4 ≤ k) :
    homogRegularFamily k (k - 1) ⊂ homogZeroSumRegularFamily k := by sorry

theorem weak_iff (k : ℕ) (hk : 3 ≤ k) :
    homogZeroSumRegularFamily k ⊆ homogRegularFamily k (k - 1) ↔ k = 3 := by sorry

theorem preprintThree : ¬ ZeroSumSubfamilyPredColorConjecture := by sorry

theorem journalThree (k : ℕ) (hk : 3 ≤ k) :
    ¬ (homogZeroSumRegularFamily k ⊂ homogRegularFamily k (k - 1)) := by sorry

end ZeroSum
