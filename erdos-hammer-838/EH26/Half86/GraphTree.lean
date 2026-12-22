module

public import EH26.Half86.Graph

/-! Binary trees of decisions and their type codes.

A node has a stage and a test time, a leaf carries a payload. The letters are
the leaves from left to right. The cut between two letters is a label of
their lowest common ancestor. -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core EH26.Flat82

inductive Tr (α : Type) where
  | leaf (a : α)
  | node (s t : Nat) (l r : Tr α)

namespace Tr
variable {α : Type}

def size : Tr α → Nat
  | leaf _ => 1
  | node _ _ l r => l.size + r.size

def ht : Tr α → Nat
  | leaf _ => 0
  | node _ _ l r => max l.ht r.ht + 1

theorem size_pos : ∀ T : Tr α, 1 ≤ T.size
  | leaf _ => Nat.le_refl _
  | node _ _ l r => by have := l.size_pos; simp only [size]; omega

/-- The payload of letter x. -/
def get : Tr α → Nat → α
  | leaf a, _ => a
  | node _ _ l r, x => if x < l.size then l.get x else r.get (x - l.size)

/-- Stage, test time and height of the node which separates x < y. -/
def sep : Tr α → Nat → Nat → Nat × Nat × Nat
  | leaf _, _, _ => (0,0,0)
  | node s t l r, x, y =>
    if y < l.size then l.sep x y
    else if l.size ≤ x then r.sep (x - l.size) (y - l.size)
    else (s, t, max l.ht r.ht + 1)

section Labels
variable (g : Nat → Nat → Nat)

/-- Cuts between neighbouring letters, for a label g of stage and height. -/
def cuts : Tr α → Nat → Nat
  | leaf _, _ => 0
  | node s _ l r, i =>
    if i + 1 < l.size then l.cuts i
    else if i + 1 = l.size then g s (max l.ht r.ht + 1)
    else r.cuts (i - l.size)

def root : Tr α → Nat
  | leaf _ => 0
  | node s _ l r => g s (max l.ht r.ht + 1)

/-- Labels do not increase downwards. -/
def Mono : Tr α → Prop
  | leaf _ => True
  | node s _ l r => l.root g ≤ g s (max l.ht r.ht + 1) ∧ r.root g ≤ g s (max l.ht r.ht + 1) ∧
      l.Mono ∧ r.Mono

/-- Labels decrease strictly downwards. -/
def Strict : Tr α → Prop
  | leaf _ => True
  | node s _ l r => l.root g < g s (max l.ht r.ht + 1) ∧ r.root g < g s (max l.ht r.ht + 1) ∧
      l.Strict ∧ r.Strict

def of (sg : Nat → Nat → Nat → Bool) (T : Tr α) : Code := ⟨T.size - 1, T.cuts g, sg⟩

variable {g}

theorem Strict.mono : ∀ {T : Tr α}, T.Strict g → T.Mono g
  | leaf _, _ => trivial
  | node _ _ _ _, ⟨a,b,c,d⟩ => ⟨Nat.le_of_lt a, Nat.le_of_lt b, c.mono, d.mono⟩

theorem cuts_le : ∀ {T : Tr α}, T.Mono g → ∀ i, T.cuts g i ≤ T.root g
  | leaf _, _, _ => Nat.le_refl _
  | node s t l r, ⟨a,b,c,d⟩, i => by
    simp only [cuts, root]
    have := cuts_le c i
    have := cuts_le d (i - l.size)
    split
    · omega
    · split <;> omega

theorem cuts_out : ∀ (T : Tr α) (i : Nat), T.size - 1 ≤ i → T.cuts g i = 0
  | leaf _, _, _ => rfl
  | node s t l r, i, h => by
    have := l.size_pos
    have := r.size_pos
    simp only [size] at h
    simp only [cuts]
    rw [if_neg (by omega), if_neg (by omega)]
    exact cuts_out r _ (by omega)
end Labels

/-- Edges read only the cuts in between. -/
theorem edge_shift {a b : Code} (d : Nat) {x y : Nat} (h : x ≤ y)
    (e : ∀ i, x ≤ i → i < y → a.cut (i+d) = b.cut i) : a.edge (x+d) (y+d) = b.edge x y := by
  have q : ∀ j, a.edge (x+d) (y+d) ≤ j ↔ b.edge x y ≤ j := by
    intro j
    rw [a.edge_le (by omega), b.edge_le h]
    constructor
    · intro f i u v
      rw [← e i u v]; exact f (i+d) (by omega) (by omega)
    · intro f i u v
      have := e (i-d) (by omega) (by omega)
      rw [show i - d + d = i by omega] at this
      rw [this]; exact f _ (by omega) (by omega)
  have := (q (b.edge x y)).mpr (Nat.le_refl _)
  have := (q (a.edge (x+d) (y+d))).mp (Nat.le_refl _)
  omega

theorem block_congr {a b : Code} (j x : Nat) (e : ∀ i < x, a.cut i = b.cut i) :
    a.block j x = b.block j x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [Code.block, Code.block, e x (by omega), ih (fun i h => e i (by omega))]

/-- After a boundary that is still open, blocks start afresh. -/
theorem block_shift {a b : Code} (d j x : Nat) (hd : 0 < d) (o : j < a.cut (d-1))
    (e : ∀ i < x, a.cut (i+d) = b.cut i) : a.block j (x+d) = b.block j x + d := by
  induction x with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, d = c+1 := ⟨d-1, by omega⟩
    show a.block j (0+(c+1)) = 0+(c+1)
    rw [Nat.zero_add, Code.block, if_pos (by simpa using o)]
  | succ x ih =>
    rw [show x+1+d = (x+d)+1 by omega, Code.block, Code.block, e x (by omega),
      ih (fun i h => e i (by omega))]
    split <;> omega

theorem block_zero {a : Code} (j x : Nat) (e : ∀ i < x, a.cut i ≤ j) : a.block j x = 0 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Code.block, if_neg (by have := e x (by omega); omega), ih (fun i h => e i (by omega))]

section Facts
variable {g : Nat → Nat → Nat} {sg sg' : Nat → Nat → Nat → Bool}

theorem cut_left {s t : Nat} {l r : Tr α} {i : Nat} (h : i + 1 < l.size) :
    ((node s t l r).of g sg).cut i = (l.of g sg').cut i := by
  simp only [of, cuts]; rw [if_pos h]

theorem cut_mid {s t : Nat} {l r : Tr α} :
    ((node s t l r).of g sg).cut (l.size - 1) = g s (max l.ht r.ht + 1) := by
  have := l.size_pos
  simp only [of, cuts]; rw [if_neg (by omega), if_pos (by omega)]

theorem cut_right {s t : Nat} {l r : Tr α} (i : Nat) :
    ((node s t l r).of g sg).cut (i + l.size) = (r.of g sg').cut i := by
  simp only [of, cuts]; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

/-- The edge of two letters is the label of their separation. -/
theorem edge_sep : ∀ {T : Tr α}, T.Mono g → ∀ {x y : Nat}, x < y → y < T.size →
    (T.of g sg).edge x y = g (T.sep x y).1 (T.sep x y).2.2
  | leaf _, _, x, y, xy, hy => by simp only [size] at hy; omega
  | node s t l r, m, x, y, xy, hy => by
    simp only [sep]
    split
    · next h =>
      rw [← edge_sep m.2.2.1 xy h]
      exact edge_shift 0 (Nat.le_of_lt xy) fun i _ iy => cut_left (by omega)
    · next h =>
      split
      · next h' =>
        simp only [size] at hy
        rw [← edge_sep m.2.2.2 (x:=x-l.size) (y:=y-l.size) (by omega) (by omega)]
        have := edge_shift (a:=(node s t l r).of g sg) (b:=r.of g sg) l.size
          (x:=x-l.size) (y:=y-l.size) (by omega) fun i _ _ => cut_right i
        rwa [show x - l.size + l.size = x by omega, show y - l.size + l.size = y by omega] at this
      · next h' =>
        have p := l.size_pos
        have up := (((node s t l r).of g sg).edge_le (Nat.le_of_lt xy) (g s (max l.ht r.ht + 1))).mpr
          fun i _ _ => cuts_le m i
        have lo := (((node s t l r).of g sg).edge_le (Nat.le_of_lt xy) _).mp (Nat.le_refl _)
          (l.size-1) (by omega) (by omega)
        rw [cut_mid] at lo
        exact Nat.le_antisymm up lo

theorem label_le : ∀ {T : Tr α}, T.Mono g → ∀ {x y : Nat}, x < y → y < T.size →
    g (T.sep x y).1 (T.sep x y).2.2 ≤ T.root g
  | leaf _, _, x, y, xy, hy => by simp only [size] at hy; omega
  | node s t l r, m, x, y, xy, hy => by
    simp only [size] at hy
    simp only [sep, root]
    split
    · next h => exact Nat.le_trans (label_le m.2.2.1 xy h) m.1
    · split
      · next h' => exact Nat.le_trans (label_le m.2.2.2 (by omega) (by omega)) m.2.1
      · exact Nat.le_refl _

/-- The first letter of the block is in the first child. -/
theorem first_sep : ∀ {T : Tr α}, T.Strict g → ∀ {x y : Nat}, x < y → y < T.size →
    (T.of g sg).block (g (T.sep x y).1 (T.sep x y).2.2 - 1) x =
      (T.of g sg).block (g (T.sep x y).1 (T.sep x y).2.2) x
  | leaf _, _, x, y, xy, hy => by simp only [size] at hy; omega
  | node s t l r, m, x, y, xy, hy => by
    simp only [size] at hy
    simp only [sep]
    split
    · next h =>
      have q := first_sep m.2.2.1 xy h
      rw [block_congr (b:=l.of g sg) _ x fun i _ => cut_left (by omega),
        block_congr (b:=l.of g sg) _ x fun i _ => cut_left (by omega)]
      exact q
    · split
      · next h' =>
        have q := first_sep m.2.2.2 (x:=x-l.size) (y:=y-l.size) (by omega) (by omega)
        have b := label_le m.2.2.2.mono (x:=x-l.size) (y:=y-l.size) (by omega) (by omega)
        have c := m.2.1
        have p := l.size_pos
        generalize g (r.sep (x-l.size) (y-l.size)).1 (r.sep (x-l.size) (y-l.size)).2.2 = e at q b
        have u : ∀ j, j ≤ e → ((node s t l r).of g sg).block j x =
            (r.of g sg).block j (x-l.size) + l.size := by
          intro j hj
          have := block_shift (a:=(node s t l r).of g sg) (b:=r.of g sg) l.size j (x-l.size) p
            (by rw [cut_mid]; omega) fun i _ => cut_right i
          rwa [show x - l.size + l.size = x by omega] at this
        rw [u _ (by omega), u _ (Nat.le_refl _), q]
      · next h' =>
        have c := m.1
        rw [block_zero, block_zero]
        · intro i _; exact cuts_le m.mono i
        · intro i hi
          rw [cut_left (sg':=sg) (by omega)]
          have := cuts_le m.2.2.1.mono i
          show l.cuts g i ≤ g s (max l.ht r.ht + 1) - 1
          omega

/-- A function of the separating node, read from its label and first letter. -/
def look (g : Nat → Nat → Nat) (v : Nat → Nat → Rat) : Tr α → Nat → Nat → Rat
  | leaf _, _, _ => 0
  | node s t l r, e, b =>
    if e = g s (max l.ht r.ht + 1) then v t (max l.ht r.ht + 1)
    else if b < l.size then l.look g v e b else r.look g v e (b - l.size)

theorem look_sep (v : Nat → Nat → Rat) : ∀ {T : Tr α}, T.Strict g → ∀ {x y : Nat}, x < y → y < T.size →
    T.look g v (g (T.sep x y).1 (T.sep x y).2.2)
      ((T.of g sg).block (g (T.sep x y).1 (T.sep x y).2.2) x) = v (T.sep x y).2.1 (T.sep x y).2.2
  | leaf _, _, x, y, xy, hy => by simp only [size] at hy; omega
  | node s t l r, m, x, y, xy, hy => by
    simp only [size] at hy
    simp only [sep, look]
    split
    · next h =>
      have q := look_sep v m.2.2.1 xy h
      have b := label_le m.2.2.1.mono xy h
      have c := m.1
      rw [if_neg (by omega), block_congr (b:=l.of g sg) _ x fun i _ => cut_left (by omega),
        if_pos (Nat.lt_of_le_of_lt (Code.block_le _ _ _) (by omega))]
      exact q
    · split
      · next h' =>
        have q := look_sep v m.2.2.2 (x:=x-l.size) (y:=y-l.size) (by omega) (by omega)
        have b := label_le m.2.2.2.mono (x:=x-l.size) (y:=y-l.size) (by omega) (by omega)
        have c := m.2.1
        have p := l.size_pos
        have u := block_shift (a:=(node s t l r).of g sg) (b:=r.of g sg) l.size
          (g (r.sep (x-l.size) (y-l.size)).1 (r.sep (x-l.size) (y-l.size)).2.2) (x-l.size) p
          (by rw [cut_mid]; omega) fun i _ => cut_right i
        rw [show x - l.size + l.size = x by omega] at u
        rw [if_neg (by omega), u, if_neg (by omega), Nat.add_sub_cancel]
        exact q
      · rw [if_pos rfl]
end Facts

theorem ht_le : ∀ {T : Tr α} {x y : Nat}, (T.sep x y).2.2 ≤ T.ht
  | leaf _, _, _ => Nat.le_refl _
  | node s t l r, x, y => by
    have a := ht_le (T:=l) (x:=x) (y:=y)
    have b := ht_le (T:=r) (x:=x-l.size) (y:=y-l.size)
    simp only [sep, ht]
    split
    · omega
    · split
      · omega
      · exact Nat.le_refl _

/-- Two separations at a common middle letter have different heights. -/
theorem ht_ne : ∀ {T : Tr α} {x y z : Nat}, x < y → y < z → z < T.size →
    (T.sep x y).2.2 ≠ (T.sep y z).2.2
  | leaf _, x, y, z, _, _, h => by simp only [size] at h; omega
  | node s t l r, x, y, z, xy, yz, hz => by
    simp only [size] at hz
    have a := ht_le (T:=l) (x:=x) (y:=y)
    have b := ht_le (T:=r) (x:=y-l.size) (y:=z-l.size)
    simp only [sep]
    by_cases h1 : z < l.size
    · rw [if_pos (by omega), if_pos h1]
      exact ht_ne xy yz h1
    · by_cases h2 : l.size ≤ x
      · rw [if_neg (by omega), if_pos h2, if_neg (by omega), if_pos (by omega)]
        exact ht_ne (T:=r) (by omega) (by omega) (by omega)
      · by_cases h3 : y < l.size
        · rw [if_pos h3, if_neg h1, if_neg (by omega)]
          show _ ≠ max l.ht r.ht + 1
          omega
        · rw [if_neg h3, if_neg h2, if_neg h1, if_pos (by omega)]
          show max l.ht r.ht + 1 ≠ _
          omega
end Tr

end Half
