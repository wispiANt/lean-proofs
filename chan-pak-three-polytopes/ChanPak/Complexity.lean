module

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

public import ChanPak.Rows
public import PaperLib.Computability.CountingComplexity.OracleClasses
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.KarpReduction.Basic

@[expose] public section


/-! Promise-preserving, length-preserving Karp map on dense incidence strings. -/
open Computability Set
open scoped Classical
namespace ChanPak.Wire
noncomputable section

def promise {n : ℕ} (T : Out n) : Prop :=
  let K := poly T 0
  let L := poly T 1
  let C := poly T 2
  4 ≤ n ∧ Even n ∧ (∀ k, (matrix T k).IsTotallyUnimodular ∧
    0 ∈ poly T k ∧ IsCompact (poly T k) ∧ Convex ℝ (poly T k)) ∧
  K ≠ L ∧ K ≠ C ∧ L ≠ C ∧
  Module.finrank ℝ (vectorSpan ℝ K) = n ∧ Module.finrank ℝ (vectorSpan ℝ L) = n ∧
  Module.finrank ℝ (vectorSpan ℝ C) = n - 1 ∧
  0 < mixed K K C ∧ 0 < mixed K L C ∧ 0 < mixed L L C

def equalAF {n : ℕ} (T : Out n) : Prop :=
  let K := poly T 0
  let L := poly T 1
  let C := poly T 2
  mixed K L C ^ 2 = mixed K K C * mixed L L C

def DecidesAF (A : Set (List Dst)) : Prop :=
  ∀ {n : ℕ} (T : Out n), promise T → (encode T ∈ A ↔ equalAF T)

def DecidesCRLE (A : Set (List Src)) : Prop :=
  ∀ (P Q : Marked) (m : ℕ), 2 ≤ m → size P = m → size Q = m →
    ∀ (e : Fin (2*m) ≃ Idx P Q) (L : List (Inc (Idx P Q))),
    (∀ r, r ∈ L ↔ r ∈ facts P Q) → (L.flatMap (inputRow e) ∈ A ↔ CRLE P Q)

theorem image_ok {P Q : Marked} {m : ℕ} (hm : 2 ≤ m) (hp : size P = m) (hq : size Q = m)
    (e : Fin (2*m) ≃ Idx P Q) {L : List (Inc (Idx P Q))}
    (hL : ∀ r, r ∈ L ↔ r ∈ facts P Q) :
    promise (L.map (bundle e)) ∧ (equalAF (L.map (bundle e)) ↔ CRLE P Q) := by
  obtain ⟨k,l,c⟩ := output_correct e hL
  obtain ⟨_,_,_,kl,kc,lc,_,rk,rl,rc⟩ := geometric _ _ _ hm hp hq
  obtain ⟨pk,ph,pl,h⟩ := test hm hp hq e
  have good {p q d : ℝ} (a : 0 ≤ p) (b : 0 ≤ q) (z : 0 ≤ d) :
      0 ∈ body e p q d ∧ IsCompact (body e p q d) ∧ Convex ℝ (body e p q d) :=
    ⟨(region_properties P Q a b z).1, (cb e p q d a b z).isCompact',
      (cb e p q d a b z).convex'⟩
  dsimp only [promise, equalAF]
  rw [k, l, c]
  refine ⟨⟨by omega, even_two_mul m, ?_, body_ne e kl, body_ne e kc, body_ne e lc,
    (body_dim e (by norm_num : (0:ℝ) ≤ 2) zero_le_one zero_le_one).trans rk,
    (body_dim e zero_le_one (by norm_num : (0:ℝ) ≤ 2) zero_le_one).trans rl,
    (body_dim e zero_le_one zero_le_one le_rfl).trans rc, pk, ph, pl⟩, h⟩
  intro i
  refine ⟨tu _ _, ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, k, l, c] <;>
    apply good <;> norm_num

theorem pullback {A : Set (List Dst)} (ha : DecidesAF A) :
    DecidesCRLE (List.map emit ⁻¹' A) := by
  intro P Q m hm hp hq e L hL
  obtain ⟨valid,correct⟩ := image_ok hm hp hq e hL
  rw [mem_preimage, transduce]
  exact (ha _ valid).trans correct

theorem karp (A : Set (List Dst)) :
    PolyTimeManyOneReducible id id (List.map emit ⁻¹' A) A :=
  ⟨List.map emit, computableInPolyTime_map emit, fun _ => Iff.rfl⟩

theorem transfer {A : Set (List Dst)} {k : ℕ} (ha : DecidesAF A) (hk : InSigmaP id k A) :
    ∃ B : Set (List Src), DecidesCRLE B ∧ InSigmaP id k B :=
  ⟨_, pullback ha, inSigmaP_of_manyOneReducible (karp A) hk⟩
end
end ChanPak.Wire
