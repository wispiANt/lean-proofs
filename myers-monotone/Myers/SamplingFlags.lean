module

public import Myers.SamplingPattern

@[expose] public section

/-! Three root layouts for the six-point checker. Each table can be arbitrary.
Correctness uses only the locality of its inputs, including that a mark is
computed without looking at the other pair. The four-root selector has one
extra value, for the event where no matrix is used. -/
open Finset
namespace Myers.Sampling

structure Packed (n : ℕ) where
  width : ℕ
  offset : ℕ
  scale : ℕ
  data : ℕ

def lookup (T b i : ℕ) := Nat.mod (Nat.shiftRight T (b * i)) (Nat.pow 2 b)

def Packed.entry {n : ℕ} (m : Packed n) (i j : Fin n) : ℤ :=
  (lookup m.data m.width (n * i.val + j.val) : ℤ) - m.offset

def Packed.val {n : ℕ} (m : Packed n) (i j : Fin n) : ℤ := m.scale * m.entry i j

theorem Packed.square {X : Type*} {n : ℕ} {m : Packed n} (h : Checked m.entry)
    (σ : X → Fin n) : Square fun x y => m.val (σ x) (σ y) :=
  Or.inr ⟨n, m.entry, σ, m.scale, h, fun _ _ => rfl⟩

structure Flags where
  triples : ℕ
  marks : ℕ
  roots : ℕ
  base : Packed 6
  marked : Bool → Packed 72
  rooted : Fin 13 → Packed 25

structure Flags.Valid (c : Flags) : Prop where
  base : Checked c.base.entry
  marked : ∀ b, Checked (c.marked b).entry
  rooted : ∀ i, Checked (c.rooted i).entry

abbrev Rel (V : Type*) := V → V → Bool

section
variable {V : Type*} (c : Flags) (x y : Rel V)

def bit {V : Type*} (r : Rel V) (a b : V) : ℕ := (r a b).toNat

def key3 (a b d : V) : ℕ := bit x a b + 2 * bit x a d + 4 * bit x b d

def key4 (a b d e : V) : ℕ := bit x a b + 2 * bit x a d + 4 * bit x a e +
  8 * bit x b d + 16 * bit x b e + 32 * bit x d e

def idx4 (a b d e : V) : ℕ := 64 * key4 x a b d e + key4 y a b d e

def triple (a b d : V) : Fin 6 :=
  Fin.ofNat 6 (lookup c.triples 3 (8 * key3 x a b d + key3 y a b d))

def mark (a b d e : V) : Fin 72 := Fin.ofNat 72 (lookup c.marks 7 (idx4 x y a b d e))

def root (a b d e : V) : Fin 14 := Fin.ofNat 14 (lookup c.roots 4 (idx4 x y a b d e))

def rank4 (a b d e t : V) : ℕ := bit x a t + bit x b t + bit x d t + bit x e t

def slot (a b d e t : V) : Fin 25 :=
  Fin.ofNat 25 (5 * rank4 x a b d e t + rank4 y a b d e t)

def red (a b : V) : Bool := x a b == y a b

def mat0 (v : Draw V) : ℤ :=
  c.base.val (triple c x y (v 0) (v 1) (v 2)) (triple c x y (v 3) (v 4) (v 5))

def mat2 (v : Draw V) : ℤ :=
  (c.marked (red x y (v 0) (v 1))).val
    (mark c x y (v 0) (v 1) (v 2) (v 3)) (mark c x y (v 0) (v 1) (v 4) (v 5))

def mat4 (v : Draw V) : ℤ :=
  let r := root c x y (v 0) (v 1) (v 2) (v 3)
  if h : r.val < 13 then
    (c.rooted ⟨r.val,h⟩).val (slot x y (v 0) (v 1) (v 2) (v 3) (v 4))
      (slot x y (v 0) (v 1) (v 2) (v 3) (v 5))
  else 0

def matrices (v : Draw V) : ℤ := mat0 c x y v + mat2 c x y v + mat4 c x y v

theorem mat0_term (h : c.Valid) : RootTerm (mat0 c x y) :=
  Or.inl fun _ => Packed.square h.base (fun t : Triple V => triple c x y t.1 t.2.1 t.2.2)

theorem mat2_term (h : c.Valid) : RootTerm (mat2 c x y) :=
  Or.inr (Or.inl fun t => Packed.square (h.marked (red x y t.1 t.2))
    (fun z : Pair V => mark c x y t.1 t.2 z.1 z.2))

theorem mat4_term (h : c.Valid) : RootTerm (mat4 c x y) := by
  refine Or.inr (Or.inr ?_)
  rintro ⟨a,b,d,e⟩
  change Square fun p q : V => if H : (root c x y a b d e).val < 13 then
    (c.rooted ⟨_,H⟩).val (slot x y a b d e p) (slot x y a b d e q) else 0
  split_ifs with H
  · exact Packed.square (h.rooted _) (slot x y a b d e)
  · exact Or.inl fun _ _ => rfl

theorem matrices_nonneg [Fintype V] (h : c.Valid) : 0 ≤ ∑ v, matrices c x y v := by
  simp only [matrices, sum_add_distrib]
  exact add_nonneg (add_nonneg (mat0_term c x y h).nonneg (mat2_term c x y h).nonneg)
    (mat4_term c x y h).nonneg

theorem pullback (v : Draw V) :
    matrices c (fun i j => x (v i) (v j)) (fun i j => y (v i) (v j)) id =
      matrices c x y v := rfl

end
end Myers.Sampling
