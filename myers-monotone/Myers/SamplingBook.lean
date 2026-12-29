module

public import Myers.SamplingScore

@[expose] public section

/-! The enumeration used by the labelled checker is itself verified.
A word stores the six entries of a permutation and of its inverse. -/
open Finset
namespace Myers.Sampling

abbrev Word := ℕ × ℕ

def read (p : ℕ) (i : Fin 6) : Fin 6 := Fin.ofNat 6 (lookup p 3 i.val)

def encode (p : Fin 6 → Fin 6) : ℕ :=
  (p 0).val + 8 * (p 1).val + 64 * (p 2).val + 512 * (p 3).val +
    4096 * (p 4).val + 32768 * (p 5).val

def Word.ok (w : Word) : Bool := decide (encode (read w.1) = w.1 ∧
  ∀ i : Fin 6, read w.2 (read w.1 i) = i ∧ read w.1 (read w.2 i) = i)

def Word.perm (w : Word) (h : w.ok) : Perm where
  toFun := read w.1
  invFun := read w.2
  left_inv := fun i => ((of_decide_eq_true h).2 i).1
  right_inv := fun i => ((of_decide_eq_true h).2 i).2

def complete (L : List Word) : Bool :=
  decide (L.length = 720 ∧ (L.map Prod.fst).IsChain (· < ·) ∧ L.all Word.ok)

structure Book where
  words : List Word
  good : complete words

namespace Book

variable (b : Book)

theorem facts : b.words.length = 720 ∧ (b.words.map Prod.fst).IsChain (· < ·) ∧
    b.words.all Word.ok := of_decide_eq_true b.good

def asPerm (w : {w // w ∈ b.words}) : Perm :=
  Word.perm w.1 (List.all_eq_true.mp b.facts.2.2 w.1 w.2)

def perms := b.words.attach.map b.asPerm

theorem encoded (w : {w // w ∈ b.words}) : encode (b.asPerm w) = w.1.1 :=
  (of_decide_eq_true (List.all_eq_true.mp b.facts.2.2 w.1 w.2)).1

theorem nodup : b.perms.Nodup := by
  refine List.Nodup.of_map (fun p : Perm => encode p) ?_
  have eq : b.perms.map (fun p : Perm => encode p) = b.words.map Prod.fst := by
    unfold perms
    rw [List.map_map]
    simp only [Function.comp_def, encoded]
    erw [← List.map_map (f := Subtype.val) (g := Prod.fst), List.attach_map_subtype_val]
  rw [eq]
  exact (List.isChain_iff_pairwise.mp b.facts.2.1).imp fun h => ne_of_lt h

theorem exhaustive : b.perms.toFinset = univ := by
  apply eq_univ_of_card
  rw [List.toFinset_card_of_nodup b.nodup, perms, List.length_map, List.length_attach,
    b.facts.1, Fintype.card_perm, Fintype.card_fin]
  decide

theorem sum_eq (f : Perm → ℤ) (g : Word → ℤ)
    (h : ∀ w : {w // w ∈ b.words}, f (b.asPerm w) = g w.1) :
    ∑ p, f p = (b.words.map g).sum := by
  rw [← b.exhaustive, List.sum_toFinset f b.nodup, perms, List.map_map]
  simp only [Function.comp_def, h]
  erw [← List.map_map (f := Subtype.val) (g := g), List.attach_map_subtype_val]

end Book
end Myers.Sampling
