module

public import Std

@[expose] public section

/-! Four simple graphs on the same vertex set may share edges.
The path uses four distinct colours and five distinct vertices. -/
namespace RainbowP5
abbrev Color := Fin 4
abbrev Raw := Fin 128
abbrev Label := Fin 64

-- Give finite numerals the same proof arguments in every module.
-- Otherwise Lean caches auxiliary proofs under module-dependent names.
theorem fourNonzero : NeZero 4 := inferInstance
theorem labelsNonzero : NeZero 64 := inferInstance
attribute [local instance] fourNonzero labelsNonzero

variable {V : Type}

structure Graph (V : Type) where
  edge : Color → V → V → Prop
  symm : ∀ {c x y}, edge c x y → edge c y x
  loopless : ∀ {c x y}, edge c x y → x ≠ y

namespace Graph
variable (G : Graph V)

def Free : Prop :=
  ∀ ⦃a b c d : Color⦄ ⦃z y x u v : V⦄, [a,b,c,d].Nodup →
    G.edge a z y → G.edge b y x → G.edge c x u → G.edge d u v →
    [z,y,x,u,v].Nodup → False

end Graph

def tally (l : List V) (f : V → Nat) := (l.map f).sum
open Classical in
noncomputable def flag (p : Prop) : Nat := if p then 1 else 0
def square (l : List V) (f : V → V → Nat) := tally l fun x => tally l (f x)

-- Group 0 is B. Groups 1,2,3 are the three A groups.
def linked (c i j : Color) : Prop :=
  if c = 0 then i ≠ 0 ∧ j ≠ 0 else (i = c ∧ j = c) ∨ (i = 0 ∧ j = 0)

def figure (t : V → Color) : Graph V where
  edge c x y := x ≠ y ∧ linked c (t x) (t y)
  symm := by unfold linked; grind -abstractProof
  loopless := fun h => h.1
noncomputable def groupSize (l : List V) (t : V → Color) (i : Color) :=
  tally l fun x => flag (t x = i)

def sizes (n m : Nat) (i : Color) := if i = 0 then n - 3*m else m

variable {n : Nat}
/-- Count each unordered edge once, using the lower-numbered endpoint. -/
noncomputable def unordered (p : Fin n → Fin n → Prop) :=
  square (List.finRange n) fun x y => flag (x.val < y.val ∧ p x y)

noncomputable def Graph.edges (G : Graph (Fin n)) (c : Color) := unordered (G.edge c)

noncomputable def editCount (G H : Graph (Fin n)) (c i : Color) :=
  unordered fun x y => ¬(G.edge c x y ↔ H.edge i x y)

-- Packed colour permutations (6 bits per label) and the 64 by 64 permission matrix.
def pal : Nat := 0xff01fc3f87bf87bd
def core : Nat := 0x10000000800084
def adj : Nat := 0x80850000000080800005000004000080008100000000000000010000000000800001000000000000008100000000000000050100040080808085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000882850000000882800005000044000280028100000000000000010000000002800001000000000000028121004408828882850000000000000000000000000000000000000000000000000000000000000000000000000010809500000010848000150000840004800081000000000000000100000000048000010000000000000015410084108490809500000000000000000000000000000000000000000000000000000000000000000000001a878000150000d4000780028100000000078000016900d41a87988295000000000000000000000000002084a5000000208080002500010400008004810000000000000001000000000000048100000000000000258101042080a084a5000000000000000000000000000000000000000000000000000000000000000000000000002a87a500014c00028007810000000000000781a5014c2882aa87a5000000000000000000000000003184bd000000318480003d000000000000003dc301843184b184bd0000000000000000ff01fc3f87bf87bd
def swap0 : Nat := 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040
def swap1 : Nat := 0xffef3defae39c2fb6eb2bab7db4d73cb1a299e69648a385f81a6585de75c6d655449344f40a2481ce34c2c6144083001
def swap2 : Nat := 0xffcfbdef8eb9c2dbeeb2aae58a48e17e0699617df4db5cf2c68a6799d79c6d65525133d140a2472051020c038d30b181
def swap3 : Nat := 0xf3ffbde3beb9b70beeaacae29648df8606995d84955133d140a2472051020c0d37db5cf2c68a6799d79c6d634e30b181

def bit (x i : Nat) := (x >>> i) &&& 1
def image (p i : Nat) := (p >>> (6*i)) &&& 63

def relabel (c : Color) : Nat :=
  if c = 0 then swap0 else if c = 1 then swap1 else if c = 2 then swap2 else swap3

namespace Incidence
def turn (c : Color) (x : Label) : Label :=
  ⟨image (relabel c) x, Nat.lt_succ_of_le Nat.and_le_right⟩

def other (c i : Color) : Color :=
  if i = 0 then c else if i ≤ c then ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else i

def M (c : Color) (x y : Label) := bit adj (64*(turn c x).val + (turn c y).val)
def A (x : Label) := bit pal x
def B (x : Label) := if x = 52 then 1 else 0
def S (x : Label) := 1 - bit core x
def idx (i : Color) : Label := if i = 1 then 2 else if i = 2 then 7 else 23
def a (i : Color) (x : Label) := if x = idx i then 1 else 0

end Incidence

open Lean.Grind Std OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A finite nonnegative measure on the 64 labels, given by its integral. -/
structure Measure (R : Type) [CommRing R] [LE R] where
  I : (Label → R) → R
  add : ∀ f g, I (fun x => f x + g x) = I f + I g
  mul : ∀ (k : R) f, I (fun x => k * f x) = k * I f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → I f ≤ I g
  swap : ∀ f : Label → Label → R,
    I (fun x => I (f x)) = I (fun y => I (fun x => f x y))

namespace Measure
variable (μ : Measure R)

def total := μ.I fun _ => 1
def push (t : Label → Label) : Measure R where
  I f := μ.I fun x => f (t x)
  add f g := μ.add (fun x => f (t x)) (fun x => g (t x))
  mul k f := μ.mul k (fun x => f (t x))
  mono h := μ.mono fun x => h (t x)
  swap f := μ.swap (fun x y => f (t x) (t y))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def integrate (w : Label → R) : List Label → (Label → R) → R
  | [], _ => 0
  | x::l, f => w x * f x + integrate w l f

variable (w : Label → R)
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem integral_add (l : List Label) (f g : Label → R) :
    integrate w l (fun x => f x + g x) = integrate w l f + integrate w l g := by
  induction l <;> simp only [integrate] <;> grind -abstractProof

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem integral_mul (l : List Label) (k : R) (f : Label → R) :
    integrate w l (fun x => k * f x) = k * integrate w l f := by
  induction l <;> simp only [integrate] <;> grind -abstractProof

/-- Concrete realization for any mass vector. -/
def ofWeights (hw : ∀ i, 0 ≤ w i) : Measure R where
  I := integrate w (List.finRange 64)
  add := integral_add w _
  mul := integral_mul w _
  mono := by
    intro f g h
    generalize List.finRange 64 = l
    induction l with
    | nil => simp only [integrate]; grind -abstractProof
    | cons x l ih =>
      have := mul_le_mul_of_nonneg_left (h x) (hw x)
      simp only [integrate]; grind -abstractProof
  swap := by
    intro f
    suffices ∀ l r : List Label, integrate w l (fun x => integrate w r (f x)) =
        integrate w r (fun y => integrate w l (fun x => f x y)) from this _ _
    intro l r
    induction l with
    | nil =>
      simp only [integrate]
      induction r with
      | nil => rfl
      | cons x r ih => rw [integrate,← ih]; grind -abstractProof
    | cons x l ih => simp only [integrate,integral_add,integral_mul,ih]

end Measure

open Incidence
namespace Measure
variable (μ : Measure R)
def mass (f : Label → Nat) := μ.I fun x => (f x : R)
def double (f : Label → Label → Nat) :=
  μ.I fun x => μ.I fun y => (f x y : R)
def form (c : Color) := μ.double (M c)

def optimal (r : R) : Prop := μ.mass S = 0 ∧ μ.mass A = 3 ∧
  μ.mass (a 1) = 1 ∧ μ.mass (a 2) = 1 ∧ μ.mass (a 3) = 1 ∧ μ.mass B = r

end Measure
/-- Figure 9 as a vector in the pilot's survivor order. -/
def shape (r : R) (x : Label) : R :=
  if x = 2 then 1 else if x = 7 then 1 else if x = 23 then 1 else if x = 52 then r else 0

section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
def tau (s : R) := 153-108*s

end
section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- For s = √2 the extremal minimum differs from (153-108s)n²/2 by at most 12n. -/
theorem conjecture36 (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) (n : Nat) :
    (∀ G : Graph (Fin n), G.Free →
      ∃ c, 2*(G.edges c : R) ≤ tau s*(n:R)^2 + 24*n) ∧
    (∃ G : Graph (Fin n), G.Free ∧
      ∀ c, tau s*(n:R)^2 ≤ 2*(G.edges c : R) + 24*n) :=
  by sorry

/-- Equivalently the limiting density relative to n choose 2 is τ. -/
theorem density (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) (ε : R) (hε : 0 < ε)
    (n : Nat) (hn : 25 ≤ ε*((n:R)-1)) :
    (∀ G : Graph (Fin n), G.Free →
      ∃ c, 2*(G.edges c : R) ≤ (tau s+ε)*(n:R)*(n-1 : R)) ∧
    (∃ G : Graph (Fin n), G.Free ∧
      ∀ c, (tau s-ε)*(n:R)*(n-1 : R) ≤ 2*(G.edges c : R)) :=
  by sorry

/-- Normalize to total mass 3 + 2√2. The maximum minimum form is 9. -/
theorem maximum (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) :
    (∀ μ : Measure R, μ.total = 3+2*s → ∃ c, μ.form c ≤ 9) ∧
    (∃ μ : Measure R, μ.total = 3+2*s ∧ ∀ c, 9 ≤ μ.form c) :=
  by sorry

/-- All optimizers are the four Figure 9 vectors up to renaming colours.
For a concrete vector w use μ = Measure.ofWeights w hw. -/
theorem equality (s : R) (hs : s^2 = 2) (hp : 0 ≤ s)
    (μ : Measure R) (hn : μ.total = 3+2*s) :
    (∀ c, 9 ≤ μ.form c) ↔ ∃ c, (μ.push (turn c)).optimal (2*s) :=
  by sorry

/-- Pointwise equality for an arbitrary vector on all 64 types. -/
theorem vectorEquality (s : R) (hs : s^2 = 2) (hp : 0 ≤ s)
    (w : Label → R) (hw : ∀ i, 0 ≤ w i) (hn : (Measure.ofWeights w hw).total = 3+2*s) :
    (∀ c, 9 ≤ (Measure.ofWeights w hw).form c) ↔ ∃ c, ∀ x, w x = shape (2*s) (turn c x) :=
  by sorry

/-- D is a common upper bound on the deficits in doubled edge counts.
In particular D = o(n²) gives o(n²) edits in each colour. -/
theorem stability (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) {n : Nat} (hn : 0 < n)
    (G : Graph (Fin n)) (free : G.Free) (D : R) (hd : 0 ≤ D)
    (h : ∀ c, tau s*(n:R)^2 ≤ 2*(G.edges c:R) + D) :
    ∃ (c : Color) (m : Nat) (u : Fin n → Color),
      ((3+2*s)*(m:R) ≤ (n:R) ∧ (n:R) < (3+2*s)*((m:R)+1)) ∧
      (∀ i, groupSize (List.finRange n) u i = sizes n m i) ∧
      ∀ i, 2*(editCount G (figure u) (other c i) i : R) ≤
        36000000*(D+144*(n:R)) :=
  by sorry

end
end RainbowP5
