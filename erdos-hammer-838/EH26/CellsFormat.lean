module

public import EH26.CellsLift

/-! Write height coefficients directly into the output code. Decoding
uses polynomial tests alone. Empty codes denote the whole domain so
the relation is total, as required by Marker.System. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field.Uni Geo.Words.Game.Marker
open scoped Classical

def canonical (z : Data) : Data :=
  fun i j k => match k with
    | 0 => z i j 0
    | r+1 => height i (fun s => z i j (s+1)) r

def boundary (z : Data) (x : Row) (i j : Nat) :=
  dot i (fun r => z i j (r+1)) x

def raw (n : Nat) (φ : Data → Row) (z d : Data) :=
  ∀ i < n,
    (z i 0 0 ≠ 0 → boundary z (φ d) i 0 < φ d i) ∧
    (z i 1 0 ≠ 0 → boundary z (φ d) i 1 = φ d i) ∧
    (z i 2 0 ≠ 0 → φ d i < boundary z (φ d) i 2)

def successors (n : Nat) (φ : Data → Row) (z d : Data) :=
  raw n φ z d ∨ ¬∃ e, raw n φ z e

theorem inhabited (n : Nat) (φ : Data → Row) (z : Data) : ∃ d, successors n φ z d := by
  by_cases h : ∃ e, raw n φ z e
  · exact ⟨_,.inl h.choose_spec⟩
  · exact ⟨zero,.inr h⟩

theorem encoded {A} {test : A → Data → Prop} (P : Lift test) :
    P.format (successors P.dim P.features) canonical := by
  intro z x h y
  have e : raw P.dim P.features (canonical z) x := h
  exact ⟨fun k => k.resolve_right (fun no => no ⟨_,e⟩),fun p => .inl p⟩

variable {X : Type} {B : Basis X}
theorem Alg.dot {u v : X → Row} (h : ∀ i, Alg B (fun x => u x i))
    (k : ∀ i, Alg B (fun x => v x i)) (n : Nat) :
    Alg B (fun x => Cells.dot n (u x) (v x)) := by
  induction n with
  | zero => exact Alg.const 0
  | succ n ih => exact ih.add ((h n).mul (k n))

theorem raw_sa (n : Nat) {φ : Data → Row} (h : ∀ i, Alg Pixels (fun d => φ d i)) :
    SA (Pixels ⊗ᵣ Pixels) (fun x => raw n φ x.1 x.2) := by
  have bit (i j k : Nat) : Alg (Pixels ⊗ᵣ Pixels) (fun x => x.1 i j k) :=
    .coord (.fst (Pixels.atIndex i j k))
  have useBit (i j : Nat) := (SA.eq (bit i j 0) (.const 0)).neg
  have p (i : Nat) : Alg (Pixels ⊗ᵣ Pixels) (fun x => φ x.2 i) := (h i).pull PolyMap.snd
  have b (i j : Nat) : Alg (Pixels ⊗ᵣ Pixels) (fun x => boundary x.1 (φ x.2) i j) :=
    Alg.dot (u:=fun (x : Data × Data) r => x.1 i j (r+1)) (v:=fun (x : Data × Data) => φ x.2) (fun r => bit i j (r+1)) p i
  unfold raw
  exact SA.range n fun i _ => ((useBit i 0).imp (.lt (b i 0) (p i))).both
    (((useBit i 1).imp (.eq (b i 1) (p i))).both ((useBit i 2).imp (.lt (p i) (b i 2))))

def Regular (U : Data → Data → Prop) := SA (Pixels ⊗ᵣ Pixels) (fun x => U x.1 x.2)

theorem successors_sa (n : Nat) {φ : Data → Row} (h : ∀ i, Alg Pixels (fun d => φ d i)) :
    Regular (successors n φ) :=
  (raw_sa n h).either (((raw_sa n h).existsOver pixels_full).neg.pull PolyMap.fst)

structure Partition (A : Type) (test : A → Data → Prop) where
  lift : Lift test
  polynomial : ∀ i, Alg Pixels (fun d => lift.features d i)

variable {A : Type} {test : A → Data → Prop}
namespace Partition
variable (P : Partition A test)

def member := successors P.lift.dim P.lift.features

theorem total (z) : ∃ y, P.member z y := inhabited _ _ _
theorem regular : Regular P.member := successors_sa _ P.polynomial

theorem exists_of {B : Basis A} (h : SA (B ⊗ᵣ Pixels) (fun x => test x.1 x.2)) :
    Nonempty (Partition A test) := by
  obtain ⟨p,t⟩ := lift_exists h
  exact ⟨p,t⟩

theorem supplies {S : System Data} {s : Nat} (e : S.member s = P.member) :
    ∃ c d, ∀ a, 4+c+3*d ≤ a → ∀ L : Dist A, ∃ J : Design A S s,
      J.law = L ∧ J.test = test ∧ J.error = precision a ∧ J.size ≤ 2^(digits a c d) :=
  P.lift.designs (encode:=canonical) (by rw [e]; exact encoded _)

end Partition
end EH26.Cells
