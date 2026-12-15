module

public import Mathlib
public import OddReg.Split

@[expose] public section

/-!
# From balanced arcs to 2-regular parts

`A x y ∈ {0,1}` orients each edge of a loopless edge set `E` exactly once, in-degree equals
out-degree `h x ≤ k`. Pad every vertex with `k - h x` diagonal copies (a multiplicity, never a
Boolean), split the padded table into `k` permutations with `OddReg.splitRegular`, and project
each permutation's moved points `x ↦ s(x, p i x)` to unordered edges. The parts are pairwise
disjoint, cover `E`, and every vertex meets `0` or `2` edges of every part.
-/

namespace OddReg

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The table with `k - h x` diagonal copies added at every `x`, where `h x = ∑ y, A x y`. -/
def pad (k : ℕ) (A : V → V → ℕ) : V → V → ℕ :=
  fun x y => A x y + if x = y then k - ∑ z, A x z else 0

theorem pad_row (k : ℕ) (A : V → V → ℕ) (hle : ∀ x, ∑ y, A x y ≤ k) (x : V) :
    ∑ y, pad k A x y = k := by
  unfold pad
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have := hle x
  omega

theorem pad_col (k : ℕ) (A : V → V → ℕ) (hbal : ∀ x, ∑ y, A y x = ∑ y, A x y)
    (hle : ∀ x, ∑ y, A x y ≤ k) (y : V) :
    ∑ x, pad k A x y = k := by
  unfold pad
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have h1 := hle y
  have h2 := hbal y
  omega

/-- Step 1: the padded table splits into `k` permutations; off the diagonal the count of
permutations sending `x` to `y` is exactly `A x y`. -/
theorem arcs_split (k : ℕ) (A : V → V → ℕ) (hbal : ∀ x, ∑ y, A y x = ∑ y, A x y)
    (hle : ∀ x, ∑ y, A x y ≤ k) :
    ∃ p : Fin k → Equiv.Perm V,
      (∀ x y, pad k A x y = ∑ i : Fin k, if p i x = y then 1 else 0) ∧
      (∀ x y, x ≠ y → A x y = ∑ i : Fin k, if p i x = y then 1 else 0) := by
  obtain ⟨p, hp⟩ := splitRegular k (pad k A) (pad_row k A hle) (pad_col k A hbal hle)
  refine ⟨p, hp, fun x y hxy => ?_⟩
  rw [← hp x y]
  simp [pad, hxy]

/-- The unordered edges `s(x, q x)` over the points `x` moved by `q`. -/
def proj (q : Equiv.Perm V) : Finset (Sym2 V) :=
  (univ.filter fun x => q x ≠ x).image fun x => s(x, q x)

theorem mem_proj (q : Equiv.Perm V) (e : Sym2 V) :
    e ∈ proj q ↔ ∃ x, q x ≠ x ∧ s(x, q x) = e := by
  simp [proj]

/-- Step 2, one permutation without 2-cycles: a fixed point meets no projected edge; a moved
point meets exactly the two distinct edges to its successor and predecessor. -/
theorem proj_inc (q : Equiv.Perm V) (h2 : ∀ x, q x ≠ x → q (q x) ≠ x) (x : V) :
    ((proj q).filter fun e => x ∈ e).card = if q x = x then 0 else 2 := by
  by_cases hx : q x = x
  · rw [ite_eq_left hx, card_eq_zero, filter_eq_empty_iff]
    intro e he hxe
    obtain ⟨u, hu, rfl⟩ := (mem_proj q e).1 he
    rcases Sym2.mem_iff.1 hxe with h | h
    · subst h; exact hu hx
    · have : u = x := q.injective (h.symm.trans hx.symm)
      rw [this] at hu; exact hu hx
  · rw [ite_eq_right hx, card_eq_two]
    have hs : q.symm x ≠ x := fun h => hx (q.symm_apply_eq.mp h).symm
    refine ⟨s(x, q x), s(q.symm x, x), ?_, ?_⟩
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2'⟩
      · exact hs h1.symm
      · apply h2 x hx
        rw [h2', Equiv.apply_symm_apply]
    · ext e
      simp only [mem_filter, mem_insert, mem_singleton, mem_proj]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hxe⟩
        rcases Sym2.mem_iff.1 hxe with h | h
        · rw [← h]; exact Or.inl rfl
        · right
          have : u = q.symm x := by rw [h, Equiv.symm_apply_apply]
          subst this
          rw [Equiv.apply_symm_apply]
      · rintro (rfl | rfl)
        · exact ⟨⟨x, hx, rfl⟩, Sym2.mem_mk_left _ _⟩
        · refine ⟨⟨q.symm x, ?_, ?_⟩, Sym2.mem_mk_right _ _⟩
          · rw [Equiv.apply_symm_apply]; exact fun h => hs h.symm
          · rw [Equiv.apply_symm_apply]

/-- Step 2: projecting the split permutations gives `k` disjoint parts covering `E`, every
vertex meeting `0` or `2` edges of each part. -/
theorem parts_of_arcs (E : Finset (Sym2 V)) (k : ℕ) (A : V → V → ℕ)
    (_hdiag : ∀ x, A x x = 0)
    (hedge : ∀ x y, x ≠ y → A x y + A y x = if s(x, y) ∈ E then 1 else 0)
    (hloop : ∀ x, s(x, x) ∉ E)
    (hbal : ∀ x, ∑ y, A y x = ∑ y, A x y)
    (hle : ∀ x, ∑ y, A x y ≤ k) :
    ∃ P : Fin k → Finset (Sym2 V),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      univ.biUnion P = E ∧
      ∀ i x, ((P i).filter fun e => x ∈ e).card = 0 ∨
        ((P i).filter fun e => x ∈ e).card = 2 := by
  obtain ⟨p, -, hoff⟩ := arcs_split k A hbal hle
  have hle1 : ∀ x y, x ≠ y → A x y + A y x ≤ 1 := by
    intro x y hxy
    rw [hedge x y hxy]
    split_ifs <;> omega
  -- one permutation `i` sending `x` to `y ≠ x` contributes to `A x y`
  have hone : ∀ i x y, x ≠ y → p i x = y → 1 ≤ A x y := by
    intro i x y hxy h
    rw [hoff x y hxy]
    calc 1 = (if p i x = y then 1 else 0 : ℕ) := by rw [ite_eq_left h]
      _ ≤ ∑ j : Fin k, if p j x = y then 1 else 0 :=
        single_le_sum (f := fun j : Fin k => (if p j x = y then 1 else 0 : ℕ))
          (fun j _ => Nat.zero_le _) (mem_univ i)
  have h2 : ∀ i x, p i x ≠ x → p i (p i x) ≠ x := by
    intro i x hx h
    have a := hone i x (p i x) (Ne.symm hx) rfl
    have b := hone i (p i x) x hx h
    have c := hle1 x (p i x) (Ne.symm hx)
    omega
  refine ⟨fun i => proj (p i), ?_, ?_, ?_⟩
  · refine fun i j hij => Finset.disjoint_left.2 fun e hi hj => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_proj _ _).1 hi
    obtain ⟨u, hu, he⟩ := (mem_proj _ _).1 hj
    rcases Sym2.eq_iff.1 he with ⟨h0, h⟩ | ⟨h1, h2'⟩
    · -- both colours send `x` to the same head: `A x (p i x) ≥ 2`
      rw [h0] at h
      have hxy : x ≠ p i x := Ne.symm hx
      have c := hle1 x (p i x) hxy
      have two : 2 ≤ A x (p i x) := by
        rw [hoff x _ hxy]
        calc 2 = ∑ l ∈ ({i, j} : Finset (Fin k)), (if p l x = p i x then 1 else 0 : ℕ) := by
              rw [sum_pair hij, ite_eq_left rfl, ite_eq_left h]
          _ ≤ ∑ l : Fin k, if p l x = p i x then 1 else 0 :=
              sum_le_sum_of_subset (subset_univ _)
      omega
    · -- opposite arrows: `p i x → x` in colour `j` and `x → p i x` in colour `i`
      have a := hone j u (p j u) hu.symm rfl
      rw [h2', h1] at a
      have b := hone i x (p i x) (Ne.symm hx) rfl
      have c := hle1 x (p i x) (Ne.symm hx)
      omega
  · ext e
    rw [mem_biUnion]
    constructor
    · rintro ⟨i, -, hi⟩
      obtain ⟨x, hx, rfl⟩ := (mem_proj _ _).1 hi
      have a := hone i x (p i x) (Ne.symm hx) rfl
      have b := hedge x (p i x) (Ne.symm hx)
      by_contra hn
      rw [ite_eq_right hn] at b
      omega
    · revert e
      refine Sym2.ind (fun x y he => ?_)
      have hxy : x ≠ y := by
        rintro rfl; exact hloop x he
      have b := hedge x y hxy
      rw [ite_eq_left he] at b
      -- some permutation realises the arrow, in one direction or the other
      have pick : ∀ a c, a ≠ c → 1 ≤ A a c → ∃ i, p i a = c := by
        intro a c hac h
        rw [hoff a c hac] at h
        have hs : (∑ j : Fin k, if p j a = c then 1 else 0 : ℕ) ≠ 0 := by omega
        obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hs
        refine ⟨i, ?_⟩
        by_contra hn
        exact hi (ite_eq_right hn)
      by_cases hA : 1 ≤ A x y
      · obtain ⟨i, hi⟩ := pick x y hxy hA
        refine ⟨i, mem_univ _, (mem_proj _ _).2 ⟨x, ?_, ?_⟩⟩
        · rw [hi]; exact Ne.symm hxy
        · rw [hi]
      · obtain ⟨i, hi⟩ := pick y x (Ne.symm hxy) (by omega)
        refine ⟨i, mem_univ _, (mem_proj _ _).2 ⟨y, ?_, ?_⟩⟩
        · rw [hi]; exact hxy
        · rw [hi, Sym2.eq_swap]
  · intro i x
    beta_reduce
    rw [proj_inc (p i) (h2 i) x]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

end OddReg
