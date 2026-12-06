module

public import Mathlib

@[expose] public section

/-!
# Steiner triple systems for every order `v ≡ 1, 3 (mod 6)`

* `IsTriangleDecomposition G B`: every block is a 3-set of pairwise `G`-adjacent points and every
  edge of `G` lies in exactly one block. Later slices can use it for GDDs (complete multipartite
  `G`) and for `K_N − K_5`.
* `IsSTS B`: a triangle decomposition of the complete graph.
* Bose: `IsSTS (boseBlocks m)` on `ZMod (2m+1) × ZMod 3`, so STS(6m+3).
* Skolem: `IsSTS (skolemBlocks k)` on `Option (ZMod (2k) × ZMod 3)` for `k ≥ 1`, so STS(6k+1).
* `exists_sts`: an STS on `Fin v` for every `v ≡ 1, 3 (mod 6)`.
-/

namespace Tuza32.Designs

set_option linter.unusedSectionVars false

open Finset

section General

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A triangle decomposition of the simple graph `G`: every block is a 3-set of pairwise
adjacent points, and every edge of `G` lies in exactly one block. -/
def IsTriangleDecomposition (G : SimpleGraph α) (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3 ∧ ∀ x ∈ b, ∀ y ∈ b, x ≠ y → G.Adj x y) ∧
  ∀ x y, G.Adj x y → ∃! b, b ∈ B ∧ x ∈ b ∧ y ∈ b

/-- A Steiner triple system on `α`: a triangle decomposition of the complete graph. -/
def IsSTS (B : Finset (Finset α)) : Prop :=
  IsTriangleDecomposition (⊤ : SimpleGraph α) B

/-- To prove a decomposition, give a selector `f` choosing a block for each edge, and show that
it picks every block from each of the block's own pairs. -/
theorem IsTriangleDecomposition.of_selector {G : SimpleGraph α} {B : Finset (Finset α)}
    (f : α → α → Finset α)
    (hB : ∀ b ∈ B, b.card = 3 ∧ ∀ x ∈ b, ∀ y ∈ b, x ≠ y → G.Adj x y)
    (hf : ∀ x y, G.Adj x y → f x y ∈ B ∧ x ∈ f x y ∧ y ∈ f x y)
    (hdet : ∀ b ∈ B, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → f x y = b) :
    IsTriangleDecomposition G B := by
  refine ⟨hB, fun x y hxy => ⟨f x y, hf x y hxy, ?_⟩⟩
  rintro b ⟨hb, hx, hy⟩
  exact (hdet b hb x hx y hy hxy.ne).symm

theorem IsSTS.of_selector {B : Finset (Finset α)} (f : α → α → Finset α)
    (hB : ∀ b ∈ B, b.card = 3)
    (hf : ∀ x y, x ≠ y → f x y ∈ B ∧ x ∈ f x y ∧ y ∈ f x y)
    (hdet : ∀ b ∈ B, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → f x y = b) : IsSTS B :=
  IsTriangleDecomposition.of_selector f
    (fun b hb => ⟨hB b hb, fun _ _ _ _ h => (SimpleGraph.top_adj _ _).2 h⟩)
    (fun x y h => hf x y ((SimpleGraph.top_adj _ _).1 h)) hdet

/-- Relabel the points of a decomposition along an equivalence. -/
def relabel (e : α ≃ β) (B : Finset (Finset α)) : Finset (Finset β) :=
  B.map ⟨fun b => b.map e.toEmbedding, Finset.map_injective _⟩

theorem IsTriangleDecomposition.equiv {G : SimpleGraph α} {B : Finset (Finset α)}
    (h : IsTriangleDecomposition G B) (e : α ≃ β) :
    IsTriangleDecomposition (G.comap e.symm) (relabel e B) := by
  obtain ⟨hB, hU⟩ := h
  refine ⟨?_, ?_⟩
  · intro b' hb'
    simp only [relabel, Finset.mem_map, Function.Embedding.coeFn_mk] at hb'
    obtain ⟨b, hb, rfl⟩ := hb'
    refine ⟨by rw [Finset.card_map]; exact (hB b hb).1, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_map_equiv] at hx hy
    rw [SimpleGraph.comap_adj]
    exact (hB b hb).2 _ hx _ hy (e.symm.injective.ne hxy)
  · intro x y hxy
    rw [SimpleGraph.comap_adj] at hxy
    obtain ⟨b, ⟨hb, hx, hy⟩, hu⟩ := hU _ _ hxy
    refine ⟨b.map e.toEmbedding, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [relabel, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨b, hb, rfl⟩
    · rw [Finset.mem_map_equiv]; exact hx
    · rw [Finset.mem_map_equiv]; exact hy
    · rintro b' ⟨hb', hx', hy'⟩
      simp only [relabel, Finset.mem_map, Function.Embedding.coeFn_mk] at hb'
      obtain ⟨c, hc, rfl⟩ := hb'
      rw [Finset.mem_map_equiv] at hx' hy'
      rw [hu c ⟨hc, hx', hy'⟩]

theorem IsSTS.equiv {B : Finset (Finset α)} (h : IsSTS B) (e : α ≃ β) :
    IsSTS (relabel e B) := by
  have h' := IsTriangleDecomposition.equiv h e
  have hG : (⊤ : SimpleGraph α).comap e.symm = ⊤ := by
    ext x y; simp
  unfold IsSTS; rwa [hG] at h'

/-- The empty system is an STS on a type with at most one point (the trivial `v = 1`). -/
theorem isSTS_empty [Subsingleton α] : IsSTS (∅ : Finset (Finset α)) :=
  ⟨by simp, fun x y h => absurd (Subsingleton.elim x y) ((SimpleGraph.top_adj _ _).1 h)⟩

end General

/-- Facts about `ZMod 3` levels. -/
theorem z3_cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
theorem z3_ne_succ : ∀ a : ZMod 3, a ≠ a + 1 := by decide
theorem z3_succ_ne : ∀ a : ZMod 3, a + 1 ≠ a := by decide
theorem z3_ne_succ_succ : ∀ a : ZMod 3, a ≠ a + 1 + 1 := by decide
theorem z3_third : ∀ a b : ZMod 3, a ≠ b → b ≠ a + 1 → a = b + 1 := by decide

/-! ## Bose: STS(6m+3) on `ZMod w × ZMod 3`, `w = 2m+1` -/

section Bose

variable {w : ℕ} [NeZero w]

/-- The triangle `{(x−d,a), (x+d,a), (x,a+1)}`. -/
def boseT (x d : ZMod w) (a : ZMod 3) : Finset (ZMod w × ZMod 3) :=
  {(x - d, a), (x + d, a), (x, a + 1)}

/-- The vertical `{x} × ZMod 3`. -/
def boseV (x : ZMod w) : Finset (ZMod w × ZMod 3) := {(x, 0), (x, 1), (x, 2)}

variable (w) in
/-- Bose's blocks: the verticals and every `boseT x d a` with `d ≠ 0`. -/
def boseBlocksW : Finset (Finset (ZMod w × ZMod 3)) :=
  (univ.image boseV) ∪
    ((univ.filter fun p : ZMod w × ZMod w × ZMod 3 => p.2.1 ≠ 0).image
      fun p => boseT p.1 p.2.1 p.2.2)

/-- The selector; `c` is the inverse of `2`. -/
def boseSel (c : ZMod w) (p q : ZMod w × ZMod 3) : Finset (ZMod w × ZMod 3) :=
  if p.2 = q.2 then boseT (c * (p.1 + q.1)) (c * (q.1 - p.1)) p.2
  else if q.2 = p.2 + 1 then (if p.1 = q.1 then boseV p.1 else boseT q.1 (p.1 - q.1) p.2)
  else (if p.1 = q.1 then boseV p.1 else boseT p.1 (q.1 - p.1) q.2)

theorem boseT_neg (x d : ZMod w) (a : ZMod 3) : boseT x (-d) a = boseT x d a := by
  simp only [boseT, sub_neg_eq_add, ← sub_eq_add_neg]
  exact Finset.insert_comm _ _ _

theorem mem_boseV {x : ZMod w} {p : ZMod w × ZMod 3} : p ∈ boseV x ↔ p.1 = x := by
  simp only [boseV, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h) <;> rw [h]
  · intro h
    obtain ⟨y, a⟩ := p
    simp only at h; subst h
    rcases z3_cases a with rfl | rfl | rfl <;> simp

variable {c : ZMod w}

theorem two_ne_zero_of {d : ZMod w} (hc : 2 * c = 1) (hd : d ≠ 0) : d + d ≠ 0 := by
  intro h; apply hd; linear_combination c * h - d * hc

theorem boseT_card (hc : 2 * c = 1) {x d : ZMod w} (a : ZMod 3) (hd : d ≠ 0) :
    (boseT x d a).card = 3 := by
  rw [Finset.card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h; simp only [Prod.mk.injEq] at h
    exact two_ne_zero_of hc hd (by linear_combination -h.1)
  · intro h; simp only [Prod.mk.injEq] at h; exact z3_ne_succ a h.2
  · intro h; simp only [Prod.mk.injEq] at h; exact z3_ne_succ a h.2

theorem boseV_card (x : ZMod w) : (boseV x).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨_, _, _, by simp, by simp [Prod.ext_iff]; decide, by simp [Prod.ext_iff]; decide, rfl⟩

theorem boseSel_V {x : ZMod w} {a b : ZMod 3} (hab : a ≠ b) : boseSel c (x, a) (x, b) = boseV x := by
  simp [boseSel, hab]

section T
variable (hc : 2 * c = 1) {x d : ZMod w} {a : ZMod 3} (hd : d ≠ 0)
include hc

theorem boseSel_12 : boseSel c (x - d, a) (x + d, a) = boseT x d a := by
  simp only [boseSel, ↓reduceIte]
  rw [show c * (x - d + (x + d)) = x by linear_combination x * hc,
    show c * (x + d - (x - d)) = d by linear_combination d * hc]

theorem boseSel_21 : boseSel c (x + d, a) (x - d, a) = boseT x d a := by
  simp only [boseSel, ↓reduceIte]
  rw [show c * (x + d + (x - d)) = x by linear_combination x * hc,
    show c * (x - d - (x + d)) = -d by linear_combination (-d) * hc, boseT_neg]

include hd

theorem boseSel_13 : boseSel c (x - d, a) (x, a + 1) = boseT x d a := by
  have h1 : x - d ≠ x := fun h => hd (by linear_combination (-1 : ZMod w) * h)
  simp only [boseSel, z3_ne_succ a, ↓reduceIte, ↓reduceIte, h1]
  rw [show x - d - x = -d by ring, boseT_neg]

theorem boseSel_31 : boseSel c (x, a + 1) (x - d, a) = boseT x d a := by
  have h1 : x ≠ x - d := fun h => hd (by linear_combination h)
  simp only [boseSel, z3_succ_ne a, z3_ne_succ_succ a, ↓reduceIte, h1]
  rw [show x - d - x = -d by ring, boseT_neg]

theorem boseSel_23 : boseSel c (x + d, a) (x, a + 1) = boseT x d a := by
  have h1 : x + d ≠ x := fun h => hd (by linear_combination h)
  simp only [boseSel, z3_ne_succ a, ↓reduceIte, ↓reduceIte, h1]
  rw [show x + d - x = d by ring]

theorem boseSel_32 : boseSel c (x, a + 1) (x + d, a) = boseT x d a := by
  have h1 : x ≠ x + d := fun h => hd (by linear_combination (-1 : ZMod w) * h)
  simp only [boseSel, z3_succ_ne a, z3_ne_succ_succ a, ↓reduceIte, h1]
  rw [show x + d - x = d by ring]

end T

theorem bose_isSTS (hc : 2 * c = 1) : IsSTS (boseBlocksW w) := by
  have mem : ∀ b, b ∈ boseBlocksW w ↔
      (∃ x, boseV x = b) ∨ ∃ x d a, d ≠ 0 ∧ boseT x d a = b := by
    intro b; simp [boseBlocksW]
  apply IsSTS.of_selector (boseSel c)
  · intro b hb
    rcases (mem b).1 hb with ⟨x, rfl⟩ | ⟨x, d, a, hd, rfl⟩
    · exact boseV_card x
    · exact boseT_card hc a hd
  · rintro ⟨i, a⟩ ⟨j, b⟩ hne
    by_cases hab : a = b
    · subst hab
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hd : c * (j - i) ≠ 0 := by
        intro h; apply hij; linear_combination (-2) * h + (j - i) * hc
      refine ⟨(mem _).2 (Or.inr ⟨c * (i + j), _, a, hd, ?_⟩), ?_, ?_⟩
      · simp [boseSel]
      · simp only [boseSel, ↓reduceIte, boseT, mem_insert, mem_singleton, Prod.mk.injEq, and_true]
        left; linear_combination (-i) * hc
      · simp only [boseSel, ↓reduceIte, boseT, mem_insert, mem_singleton, Prod.mk.injEq, and_true]
        right; left; linear_combination (-j) * hc
    · by_cases hb : b = a + 1
      · subst hb
        by_cases hij : i = j
        · subst hij
          rw [boseSel_V hab]
          exact ⟨(mem _).2 (Or.inl ⟨_, rfl⟩), mem_boseV.2 rfl, mem_boseV.2 rfl⟩
        · simp only [boseSel, hab, ↓reduceIte, ↓reduceIte, hij]
          refine ⟨(mem _).2 (Or.inr ⟨_, _, _, sub_ne_zero.2 hij, rfl⟩), ?_, ?_⟩ <;>
            simp [boseT]
      · have ha := z3_third a b hab hb
        subst ha
        by_cases hij : i = j
        · subst hij
          rw [boseSel_V hab]
          exact ⟨(mem _).2 (Or.inl ⟨_, rfl⟩), mem_boseV.2 rfl, mem_boseV.2 rfl⟩
        · simp only [boseSel, hab, hb, ↓reduceIte, hij]
          refine ⟨(mem _).2 (Or.inr ⟨_, _, _, sub_ne_zero.2 (Ne.symm hij), rfl⟩), ?_, ?_⟩ <;>
            simp [boseT]
  · intro b hb p hp q hq hpq
    rcases (mem b).1 hb with ⟨x, rfl⟩ | ⟨x, d, a, hd, rfl⟩
    · obtain ⟨p1, pa⟩ := p
      obtain ⟨q1, qa⟩ := q
      rw [mem_boseV] at hp hq
      simp only at hp hq
      subst hp hq
      exact boseSel_V (fun h => hpq (by rw [h]))
    · simp only [boseT, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact boseSel_12 hc
      · exact boseSel_13 hc hd
      · exact boseSel_21 hc
      · exact absurd rfl hpq
      · exact boseSel_23 hc hd
      · exact boseSel_31 hc hd
      · exact boseSel_32 hc hd
      · exact absurd rfl hpq

end Bose

/-- Bose's STS on `ZMod (2m+1) × ZMod 3`. -/
abbrev boseBlocks (m : ℕ) := boseBlocksW (2 * m + 1)

theorem bose (m : ℕ) : IsSTS (boseBlocks m) := by
  apply bose_isSTS (c := ((m + 1 : ℕ) : ZMod (2 * m + 1)))
  have h : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  linear_combination h

/-! ## Skolem: STS(6k+1) on `Option (ZMod (2k) × ZMod 3)`, `k ≥ 1` -/

section Skolem

variable {k : ℕ} [NeZero k]

instance instNeZeroTwoMul : NeZero (2 * k) := ⟨by have := NeZero.ne k; omega⟩

/-- The lower half `{0, …, k−1}` of `ZMod (2k)`. -/
def low (x : ZMod (2 * k)) : Prop := x.val < k

instance (x : ZMod (2 * k)) : Decidable (low x) := inferInstanceAs (Decidable (_ < _))

/-- The half-idempotent product is `x ∘ y = φ (x + y)`, with `φ m = ⌊m/2⌋ + k (m mod 2)`. -/
def phi (m : ZMod (2 * k)) : ZMod (2 * k) := ((m.val / 2 + k * (m.val % 2) : ℕ) : ZMod (2 * k))

/-- The inverse of `phi`. -/
def psi (q : ZMod (2 * k)) : ZMod (2 * k) :=
  if q.val < k then ((2 * q.val : ℕ) : ZMod (2 * k)) else ((2 * (q.val - k) + 1 : ℕ) : ZMod (2 * k))

theorem k_add_k : (k : ZMod (2 * k)) + k = 0 := by
  have h : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self _
  push_cast at h; linear_combination h

theorem val_k : (k : ZMod (2 * k)).val = k :=
  ZMod.val_cast_of_lt (by have := NeZero.ne k; omega)

theorem psi_phi (m : ZMod (2 * k)) : psi (phi m) = m := by
  have hm := ZMod.val_lt m
  conv_rhs => rw [← ZMod.natCast_zmod_val m]
  unfold psi phi
  rcases Nat.mod_two_eq_zero_or_one m.val with h | h <;> rw [h]
  · rw [mul_zero, add_zero, ZMod.val_cast_of_lt (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · rw [mul_one, ZMod.val_cast_of_lt (by omega), ite_eq_right (by omega)]
    congr 1; omega

theorem phi_psi (q : ZMod (2 * k)) : phi (psi q) = q := by
  have hq := ZMod.val_lt q
  conv_rhs => rw [← ZMod.natCast_zmod_val q]
  unfold psi phi
  split_ifs with h
  · rw [ZMod.val_cast_of_lt (by omega)]
    congr 1
    rw [show 2 * q.val % 2 = 0 by omega]; omega
  · rw [ZMod.val_cast_of_lt (by omega)]
    congr 1
    rw [show (2 * (q.val - k) + 1) % 2 = 1 by omega]; omega

theorem val_add_k_of_low {x : ZMod (2 * k)} (h : low x) : (x + k).val = x.val + k := by
  rw [ZMod.val_add, val_k, Nat.mod_eq_of_lt (by unfold low at h; omega)]

theorem val_add_k_of_not_low {x : ZMod (2 * k)} (h : ¬ low x) : (x + k).val = x.val - k := by
  have hx := ZMod.val_lt x
  unfold low at h
  rw [ZMod.val_add, val_k, show x.val + k = (x.val - k) + 2 * k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem not_low_add {x : ZMod (2 * k)} (h : low x) : ¬ low (x + (k : ZMod (2 * k))) := by
  unfold low; rw [val_add_k_of_low h]; omega

theorem low_add {x : ZMod (2 * k)} (h : ¬ low x) : low (x + (k : ZMod (2 * k))) := by
  have hx := ZMod.val_lt x
  unfold low at h ⊢; rw [val_add_k_of_not_low h]; omega

theorem add_k_k (x : ZMod (2 * k)) : x + k + k = x := by
  linear_combination (k_add_k (k := k))

theorem psi_low {x : ZMod (2 * k)} (h : low x) : psi x = x + x := by
  unfold psi; rw [ite_eq_left (show x.val < k from h)]
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  push_cast; ring

theorem psi_not_low {x : ZMod (2 * k)} (h : ¬ low x) : psi (x + (k : ZMod (2 * k))) = x + x := by
  have hl := low_add h
  unfold psi; rw [ite_eq_left (show (x + (k : ZMod (2 * k))).val < k from hl), val_add_k_of_not_low h]
  have hk : k ≤ x.val := by unfold low at h; omega
  rw [show 2 * (x.val - k) = x.val + x.val - 2 * k by omega, Nat.cast_sub (by omega)]
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  have h0 : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self _
  rw [h0]; push_cast; ring

theorem phi_diag_low {x : ZMod (2 * k)} (h : low x) : phi (x + x) = x := by
  rw [← psi_low h, phi_psi]

theorem phi_diag_not_low {x : ZMod (2 * k)} (h : ¬ low x) : phi (x + x) = x + (k : ZMod (2 * k)) := by
  rw [← psi_not_low h, phi_psi]

abbrev SPt (k : ℕ) := Option (ZMod (2 * k) × ZMod 3)

/-- Vertical `{x} × ZMod 3`, used for `x` in the lower half. -/
def sV (x : ZMod (2 * k)) : Finset (SPt k) := {some (x, 0), some (x, 1), some (x, 2)}

/-- Infinity block `{∞, (x+k, a), (x, a+1)}`, used for `x` in the lower half. -/
def sI (x : ZMod (2 * k)) (a : ZMod 3) : Finset (SPt k) := {none, some (x + k, a), some (x, a + 1)}

/-- Ordinary block `{(x,a), (y,a), (x∘y, a+1)}`, used for `x ≠ y`. -/
def sO (x y : ZMod (2 * k)) (a : ZMod 3) : Finset (SPt k) :=
  {some (x, a), some (y, a), some (phi (x + y), a + 1)}

variable (k) in
/-- Skolem's blocks. -/
def skolemBlocksK : Finset (Finset (SPt k)) :=
  ((univ.filter low).image sV) ∪
    ((univ.filter fun p : ZMod (2 * k) × ZMod 3 => low p.1).image fun p => sI p.1 p.2) ∪
    ((univ.filter fun p : ZMod (2 * k) × ZMod (2 * k) × ZMod 3 => p.1 ≠ p.2.1).image
      fun p => sO p.1 p.2.1 p.2.2)

/-- Block through `(i, a)` and `(q, a+1)`. -/
def sG (i q : ZMod (2 * k)) (a : ZMod 3) : Finset (SPt k) :=
  if psi q - i = i then (if low i then sV i else sI (i + k) a) else sO i (psi q - i) a

/-- Block through `∞` and `(p, a)`. -/
def sInf (p : ZMod (2 * k)) (a : ZMod 3) : Finset (SPt k) :=
  if low p then sI p (a - 1) else sI (p + k) a

/-- The selector. -/
def skolemSel : SPt k → SPt k → Finset (SPt k)
  | none, none => ∅
  | none, some (p, a) => sInf p a
  | some (p, a), none => sInf p a
  | some (i, a), some (j, b) =>
      if a = b then sO i j a else if b = a + 1 then sG i j a else sG j i b

theorem sO_comm (x y : ZMod (2 * k)) (a : ZMod 3) : sO x y a = sO y x a := by
  simp only [sO, add_comm x y]; exact Finset.insert_comm _ _ _

theorem mem_sV {x : ZMod (2 * k)} {p : SPt k} : p ∈ sV x ↔ ∃ a, p = some (x, a) := by
  simp only [sV, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h) <;> exact ⟨_, h⟩
  · rintro ⟨a, rfl⟩
    rcases z3_cases a with rfl | rfl | rfl <;> simp

theorem sV_card (x : ZMod (2 * k)) : (sV x).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨_, _, _, by simp, by simp [Prod.ext_iff]; decide, by simp [Prod.ext_iff]; decide, rfl⟩

theorem sI_card (x : ZMod (2 * k)) (a : ZMod 3) : (sI x a).card = 3 := by
  rw [Finset.card_eq_three]
  refine ⟨_, _, _, by simp, by simp, ?_, rfl⟩
  simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
  intro _; exact z3_ne_succ a

theorem sO_card {x y : ZMod (2 * k)} (a : ZMod 3) (h : x ≠ y) : (sO x y a).card = 3 := by
  rw [Finset.card_eq_three]
  refine ⟨_, _, _, by simpa using h, ?_, ?_, rfl⟩ <;>
  · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
    intro _; exact z3_ne_succ a

theorem mem_skolemBlocks (b : Finset (SPt k)) : b ∈ skolemBlocksK k ↔
    (∃ x, low x ∧ sV x = b) ∨ (∃ x a, low x ∧ sI x a = b) ∨ ∃ x y a, x ≠ y ∧ sO x y a = b := by
  simp [skolemBlocksK]

theorem sG_spec (i q : ZMod (2 * k)) (a : ZMod 3) :
    sG i q a ∈ skolemBlocksK k ∧ some (i, a) ∈ sG i q a ∧ some (q, a + 1) ∈ sG i q a := by
  unfold sG
  split_ifs with h hl
  · have hq : q = i := by rw [← phi_psi q, show psi q = i + i by linear_combination h,
      phi_diag_low hl]
    subst hq
    exact ⟨(mem_skolemBlocks _).2 (Or.inl ⟨_, hl, rfl⟩), mem_sV.2 ⟨_, rfl⟩, mem_sV.2 ⟨_, rfl⟩⟩
  · have hq : q = i + k := by rw [← phi_psi q, show psi q = i + i by linear_combination h,
      phi_diag_not_low hl]
    subst hq
    refine ⟨(mem_skolemBlocks _).2 (Or.inr (Or.inl ⟨_, _, low_add hl, rfl⟩)), ?_, ?_⟩ <;>
      simp [sI, add_k_k]
  · refine ⟨(mem_skolemBlocks _).2 (Or.inr (Or.inr ⟨_, _, _, Ne.symm h, rfl⟩)), ?_, ?_⟩
    · simp [sO]
    · simp [sO, phi_psi]

theorem sInf_spec (p : ZMod (2 * k)) (a : ZMod 3) :
    sInf p a ∈ skolemBlocksK k ∧ none ∈ sInf p a ∧ some (p, a) ∈ sInf p a := by
  unfold sInf
  split_ifs with hl
  · exact ⟨(mem_skolemBlocks _).2 (Or.inr (Or.inl ⟨_, _, hl, rfl⟩)), by simp [sI], by simp [sI]⟩
  · exact ⟨(mem_skolemBlocks _).2 (Or.inr (Or.inl ⟨_, _, low_add hl, rfl⟩)), by simp [sI],
      by simp [sI, add_k_k]⟩

theorem sG_diag_low {x : ZMod (2 * k)} (hl : low x) (a : ZMod 3) : sG x x a = sV x := by
  unfold sG
  rw [psi_low hl, ite_eq_left (by ring), ite_eq_left hl]

theorem sG_inf {x : ZMod (2 * k)} (hl : low x) (a : ZMod 3) : sG (x + (k : ZMod (2 * k))) x a = sI x a := by
  unfold sG
  have h1 : psi x - (x + k) = x + k := by
    rw [psi_low hl]; linear_combination (-1 : ZMod (2 * k)) * k_add_k (k := k)
  rw [h1, ite_eq_left rfl, ite_eq_right (not_low_add hl), add_k_k]

theorem sG_ord {x y : ZMod (2 * k)} (h : x ≠ y) (a : ZMod 3) :
    sG x (phi (x + y)) a = sO x y a := by
  unfold sG
  rw [psi_phi, show x + y - x = y by ring, ite_eq_right (Ne.symm h)]

theorem skolem_isSTS : IsSTS (skolemBlocksK k) := by
  apply IsSTS.of_selector skolemSel
  · intro b hb
    rcases (mem_skolemBlocks b).1 hb with ⟨x, _, rfl⟩ | ⟨x, a, _, rfl⟩ | ⟨x, y, a, h, rfl⟩
    · exact sV_card x
    · exact sI_card x a
    · exact sO_card a h
  · rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) hne
    · exact absurd rfl hne
    · exact sInf_spec j b
    · obtain ⟨h1, h2, h3⟩ := sInf_spec i a; exact ⟨h1, h3, h2⟩
    · simp only [skolemSel]
      by_cases hab : a = b
      · subst hab
        have hij : i ≠ j := fun h => hne (by rw [h])
        rw [ite_eq_left rfl]
        exact ⟨(mem_skolemBlocks _).2 (Or.inr (Or.inr ⟨_, _, _, hij, rfl⟩)), by simp [sO],
          by simp [sO]⟩
      · rw [ite_eq_right hab]
        by_cases hb : b = a + 1
        · subst hb; rw [ite_eq_left rfl]; exact sG_spec i j a
        · rw [ite_eq_right hb]
          have ha := z3_third a b hab hb
          subst ha
          obtain ⟨h1, h2, h3⟩ := sG_spec j i b; exact ⟨h1, h3, h2⟩
  · intro b hb p hp q hq hpq
    rcases (mem_skolemBlocks b).1 hb with ⟨x, hl, rfl⟩ | ⟨x, a, hl, rfl⟩ | ⟨x, y, a, hxy, rfl⟩
    · obtain ⟨a, rfl⟩ := mem_sV.1 hp
      obtain ⟨b, rfl⟩ := mem_sV.1 hq
      have hab : a ≠ b := fun h => hpq (by rw [h])
      simp only [skolemSel, ite_eq_right hab]
      split_ifs <;> exact sG_diag_low hl _
    · simp only [sI, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · simp only [skolemSel, sInf, ite_eq_right (not_low_add hl), add_k_k]
      · simp only [skolemSel, sInf, ite_eq_left hl, add_sub_cancel_right]
      · simp only [skolemSel, sInf, ite_eq_right (not_low_add hl), add_k_k]
      · exact absurd rfl hpq
      · simp only [skolemSel, ite_eq_right (z3_ne_succ a), ↓reduceIte]; exact sG_inf hl a
      · simp only [skolemSel, sInf, ite_eq_left hl, add_sub_cancel_right]
      · simp only [skolemSel, ite_eq_right (z3_succ_ne a), ite_eq_right (z3_ne_succ_succ a)]
        exact sG_inf hl a
      · exact absurd rfl hpq
    · simp only [sO, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · simp only [skolemSel, ↓reduceIte]
      · simp only [skolemSel, ite_eq_right (z3_ne_succ a), ↓reduceIte]; exact sG_ord hxy a
      · simp only [skolemSel, ↓reduceIte]; exact sO_comm _ _ _
      · exact absurd rfl hpq
      · simp only [skolemSel, ite_eq_right (z3_ne_succ a), ↓reduceIte]
        rw [add_comm x y, sG_ord (Ne.symm hxy), sO_comm]
      · simp only [skolemSel, ite_eq_right (z3_succ_ne a), ite_eq_right (z3_ne_succ_succ a)]
        exact sG_ord hxy a
      · simp only [skolemSel, ite_eq_right (z3_succ_ne a), ite_eq_right (z3_ne_succ_succ a)]
        rw [add_comm x y, sG_ord (Ne.symm hxy), sO_comm]
      · exact absurd rfl hpq

end Skolem

/-- Skolem's STS on `Option (ZMod (2k) × ZMod 3)`, for `k ≥ 1`. -/
abbrev skolemBlocks (k : ℕ) [NeZero k] := skolemBlocksK k

theorem skolem (k : ℕ) [NeZero k] : IsSTS (skolemBlocks k) := skolem_isSTS

/-! ## STS on `Fin v` -/

theorem exists_of_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (h : ∃ B : Finset (Finset α), IsSTS B) : ∃ B : Finset (Finset β), IsSTS B := by
  obtain ⟨B, hB⟩ := h; exact ⟨_, hB.equiv e⟩

/-- Bose: STS(6m+3) on `Fin (6m+3)`. -/
theorem sts_bose (m : ℕ) : ∃ B : Finset (Finset (Fin (6 * m + 3))), IsSTS B := by
  refine exists_of_equiv (Fintype.equivOfCardEq ?_) ⟨_, bose m⟩
  simp [ZMod.card]; ring

/-- Skolem: STS(6k+1) on `Fin (6k+1)`, for `k ≥ 1`. -/
theorem sts_skolem (k : ℕ) (hk : 1 ≤ k) : ∃ B : Finset (Finset (Fin (6 * k + 1))), IsSTS B := by
  have : NeZero k := ⟨by omega⟩
  refine exists_of_equiv (Fintype.equivOfCardEq ?_) ⟨_, skolem k⟩
  simp [ZMod.card]; ring

/-- The trivial STS(1). -/
theorem sts_one : ∃ B : Finset (Finset (Fin 1)), IsSTS B := ⟨∅, isSTS_empty⟩

/-- An STS exists on `Fin v` for every `v ≡ 1, 3 (mod 6)`. -/
theorem exists_sts (v : ℕ) (hv : v % 6 = 1 ∨ v % 6 = 3) :
    ∃ B : Finset (Finset (Fin v)), IsSTS B := by
  rcases hv with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, v = 6 * k + 1 := ⟨v / 6, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact sts_one
    · exact sts_skolem k hk
  · obtain ⟨m, rfl⟩ : ∃ m, v = 6 * m + 3 := ⟨v / 6, by omega⟩
    exact sts_bose m

end Tuza32.Designs
