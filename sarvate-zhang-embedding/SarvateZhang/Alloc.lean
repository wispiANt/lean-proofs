module

public import SarvateZhang.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# Allocation shapes and new-pair partitions

An allocation is a multigraph on `Fin s`. A shape specifies the edges on canonical positions; a
row places those positions injectively on the new points. A new-pair partition of
`k K_s` is a multiset of allocations plus a triple system on `Fin s` such that every pair of new
points has total multiplicity `k`.
-/

namespace SarvateZhang

open scoped BigOperators

/-! ## Edge multisets -/

/-- Multiplicity of the unordered pair `{x, y}` in a multiset of ordered edges. -/
def edgeMult {V : Type*} [DecidableEq V] (E : Multiset (V × V)) (x y : V) : ℕ :=
  (E.filter (fun e => (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))).card

section edgeMult

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

@[simp] theorem edgeMult_zero (x y : V) : edgeMult (0 : Multiset (V × V)) x y = 0 := by
  simp [edgeMult]

@[simp] theorem edgeMult_add (E F : Multiset (V × V)) (x y : V) :
    edgeMult (E + F) x y = edgeMult E x y + edgeMult F x y := by
  simp [edgeMult]

@[simp] theorem edgeMult_nsmul (k : ℕ) (E : Multiset (V × V)) (x y : V) :
    edgeMult (k • E) x y = k * edgeMult E x y := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, edgeMult_add, ih, Nat.succ_mul]

theorem edgeMult_comm (E : Multiset (V × V)) (x y : V) :
    edgeMult E x y = edgeMult E y x := by
  unfold edgeMult
  congr 1
  apply Multiset.filter_congr
  intro e _
  tauto

theorem edgeMult_map {f : V → W} (hf : Function.Injective f) (E : Multiset (V × V)) (x y : V) :
    edgeMult (E.map (Prod.map f f)) (f x) (f y) = edgeMult E x y := by
  unfold edgeMult
  rw [Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro e _
  simp [hf.eq_iff]

theorem edgeMult_map_equiv (f : V ≃ W) (E : Multiset (V × V)) (x y : W) :
    edgeMult (E.map (Prod.map f f)) x y = edgeMult E (f.symm x) (f.symm y) := by
  have h := edgeMult_map f.injective E (f.symm x) (f.symm y)
  simpa using h

theorem edgeMult_coe (L : List (V × V)) (x y : V) :
    edgeMult (L : Multiset (V × V)) x y =
      L.countP (fun e => decide ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))) := by
  rw [edgeMult, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]

end edgeMult

/-! ## Shapes -/

/-- Canonical patterns for matching, star, double-star and mixed allocations. -/
inductive Shape where
  /-- a perfect matching: pairs (0,1), (2,3), ... -/
  | matching
  /-- K₁,₃ with centre 0 and leaves 1,2,3, then a matching from 4 -/
  | star
  /-- adjacent centres 0,1; 0 has leaves 2,3; 1 has leaves 4,5; then a matching from 6 -/
  | doubleStar
  /-- edges 01, 01, 02, 14, 35, then a matching from 6 -/
  | mixedA
  /-- edges 01, 01, 01, 24, 35, then a matching from 6 -/
  | mixedB
  deriving DecidableEq

namespace Shape

/-- The fixed edges on the first positions. -/
def head : Shape → List (ℕ × ℕ)
  | matching => []
  | star => [(0, 1), (0, 2), (0, 3)]
  | doubleStar => [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
  | mixedA => [(0, 1), (0, 1), (0, 2), (1, 4), (3, 5)]
  | mixedB => [(0, 1), (0, 1), (0, 1), (2, 4), (3, 5)]

/-- First position of the trailing matching. -/
def start : Shape → ℕ
  | matching => 0
  | star => 4
  | _ => 6

/-- Number of edges beyond s/2. -/
def extra : Shape → ℕ
  | matching => 0
  | star => 1
  | _ => 2

theorem start_even (sh : Shape) : sh.start % 2 = 0 := by
  cases sh <;> rfl

theorem head_lt (sh : Shape) : ∀ e ∈ sh.head, e.1 < sh.start ∧ e.2 < sh.start := by
  cases sh <;> decide

theorem head_length (sh : Shape) : sh.head.length + sh.start / 2 = sh.extra + sh.start := by
  cases sh <;> rfl

/-- The shape fits order s: s is even and covers the head. -/
def Fits (sh : Shape) (s : ℕ) : Prop := s % 2 = 0 ∧ sh.start ≤ s

instance (sh : Shape) (s : ℕ) : Decidable (sh.Fits s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Edges on natural positions for order s. -/
def natEdges (sh : Shape) (s : ℕ) : List (ℕ × ℕ) :=
  sh.head ++ (List.range ((s - sh.start) / 2)).map
    (fun j => (sh.start + 2 * j, sh.start + 2 * j + 1))

/-- Pass an edge of positions to `Fin s` when it fits. -/
def toFinPair (s : ℕ) (e : ℕ × ℕ) : Option (Fin s × Fin s) :=
  if h : e.1 < s ∧ e.2 < s then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none

/-- The canonical copy of the shape on `Fin s`. -/
def edges (sh : Shape) (s : ℕ) : Multiset (Fin s × Fin s) :=
  ((sh.natEdges s).filterMap (toFinPair s) : List (Fin s × Fin s))

/-- Multiplicity of the canonical shape at the positions x, y. -/
def mult (sh : Shape) (x y : ℕ) : ℕ :=
  sh.head.countP (fun e => decide ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))) +
    if sh.start ≤ x ∧ sh.start ≤ y ∧ x ≠ y ∧ x / 2 = y / 2 then 1 else 0

theorem natEdges_lt {sh : Shape} {s : ℕ} (hs : sh.Fits s) :
    ∀ e ∈ sh.natEdges s, e.1 < s ∧ e.2 < s := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · have := sh.head_lt e h
    have := hs.2
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    have := hs.1
    have := sh.start_even
    dsimp only
    omega

private theorem length_filterMap_of_isSome {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    have ih := length_filterMap_of_isSome f l (fun x hx => h x (by simp [hx]))
    rw [List.filterMap_cons, hb]
    simp [ih]

private theorem edgeMult_filterMap (s : ℕ) (x y : Fin s) :
    ∀ E : List (ℕ × ℕ), (∀ e ∈ E, e.1 < s ∧ e.2 < s) →
      edgeMult ((E.filterMap (toFinPair s) : List (Fin s × Fin s)) : Multiset (Fin s × Fin s)) x y =
        E.countP (fun e => decide ((e.1 = x.val ∧ e.2 = y.val) ∨ (e.1 = y.val ∧ e.2 = x.val)))
  | [], _ => by simp [edgeMult]
  | e :: E, h => by
    have he := h e (by simp)
    have ih := edgeMult_filterMap s x y E (fun f hf => h f (by simp [hf]))
    rw [edgeMult_coe] at ih ⊢
    rw [List.filterMap_cons, toFinPair, dif_pos he, List.countP_cons, List.countP_cons, ih]
    congr 1

private theorem countP_range_eq (k a : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ j, Q j → j = a) :
    (List.range k).countP (fun j => decide (Q j)) = if a < k ∧ Q a then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases hk : Q k
    · have hka := hQ k hk
      subst hka
      simp [hk]
    · by_cases hak : a = k
      · subst hak
        simp [hk]
      · have : a < k + 1 ↔ a < k := by omega
        simp [hk, this]

/-- The canonical shape has the multiplicities of `Shape.mult`. -/
theorem edgeMult_edges {sh : Shape} {s : ℕ} (hs : sh.Fits s) (x y : Fin s) :
    edgeMult (sh.edges s) x y = sh.mult x.val y.val := by
  rw [edges, edgeMult_filterMap s x y _ (natEdges_lt hs), natEdges, List.countP_append,
    List.countP_map, mult]
  simp only [Function.comp_def]
  congr 1
  have hev := sh.start_even
  rw [countP_range_eq ((s - sh.start) / 2) ((x.val - sh.start) / 2)
    (fun j => (sh.start + 2 * j = x.val ∧ sh.start + 2 * j + 1 = y.val) ∨
      (sh.start + 2 * j = y.val ∧ sh.start + 2 * j + 1 = x.val))]
  · have hx := x.isLt
    have hy := y.isLt
    have hs1 := hs.1
    by_cases hc : sh.start ≤ x.val ∧ sh.start ≤ y.val ∧ x.val ≠ y.val ∧ x.val / 2 = y.val / 2
    · rw [if_pos hc, if_pos]
      omega
    · rw [if_neg hc, if_neg]
      omega
  · intro j hj
    omega

theorem card_edges {sh : Shape} {s : ℕ} (hs : sh.Fits s) :
    (sh.edges s).card = s / 2 + sh.extra := by
  rw [edges, Multiset.coe_card, length_filterMap_of_isSome]
  · have hl := sh.head_length
    have := sh.start_even
    have := hs.1
    have := hs.2
    simp only [natEdges, List.length_append, List.length_map, List.length_range]
    omega
  · intro e he
    simp [toFinPair, natEdges_lt hs e he]

end Shape

/-! ## Allocations -/

/-- One allocation: a shape and the row placing its positions on the new points. -/
structure Alloc (s : ℕ) where
  shape : Shape
  row : Fin s → Fin s

namespace Alloc

variable {s : ℕ}

def edges (a : Alloc s) : Multiset (Fin s × Fin s) :=
  (a.shape.edges s).map (Prod.map a.row a.row)

/-- The multigraph of the allocation, as a quota for a local fill. -/
def mult (a : Alloc s) (x y : Fin s) : ℕ := edgeMult a.edges x y

/-- The row is injective (so a bijection) and the shape fits the order. -/
def Valid (a : Alloc s) : Prop := Function.Injective a.row ∧ a.shape.Fits s

instance (a : Alloc s) : Decidable a.Valid :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem mult_comm (a : Alloc s) (x y : Fin s) : a.mult x y = a.mult y x :=
  edgeMult_comm _ _ _

theorem card_edges {a : Alloc s} (ha : a.Valid) : a.edges.card = s / 2 + a.shape.extra := by
  rw [edges, Multiset.card_map, Shape.card_edges ha.2]

/-- The row as a permutation of the new points. -/
noncomputable def Valid.equiv {a : Alloc s} (ha : a.Valid) : Fin s ≃ Fin s :=
  Equiv.ofBijective a.row (Finite.injective_iff_bijective.mp ha.1)

@[simp] theorem Valid.equiv_apply {a : Alloc s} (ha : a.Valid) (i : Fin s) :
    ha.equiv i = a.row i := rfl

/-- Multiplicities at the row images of positions. -/
theorem mult_row {a : Alloc s} (ha : a.Valid) (i j : Fin s) :
    a.mult (a.row i) (a.row j) = a.shape.mult i.val j.val := by
  rw [mult, edges, edgeMult_map ha.1, Shape.edgeMult_edges ha.2]

/-- Multiplicities through the inverse row. -/
theorem mult_eq {a : Alloc s} (ha : a.Valid) (x y : Fin s) :
    a.mult x y = a.shape.mult (ha.equiv.symm x).val (ha.equiv.symm y).val := by
  have h := mult_row ha (ha.equiv.symm x) (ha.equiv.symm y)
  rwa [← Valid.equiv_apply ha, ← Valid.equiv_apply ha, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h

/-- Relabel the new points along a permutation. -/
def relabel (e : Fin s ≃ Fin s) (a : Alloc s) : Alloc s := ⟨a.shape, e ∘ a.row⟩

@[simp] theorem relabel_shape (e : Fin s ≃ Fin s) (a : Alloc s) :
    (a.relabel e).shape = a.shape := rfl

theorem Valid.relabel {a : Alloc s} (ha : a.Valid) (e : Fin s ≃ Fin s) : (a.relabel e).Valid :=
  ⟨e.injective.comp ha.1, ha.2⟩

theorem relabel_edges (e : Fin s ≃ Fin s) (a : Alloc s) :
    (a.relabel e).edges = a.edges.map (Prod.map e e) := by
  simp only [edges, relabel, Multiset.map_map]
  rfl

theorem relabel_mult (e : Fin s ≃ Fin s) (a : Alloc s) (x y : Fin s) :
    (a.relabel e).mult x y = a.mult (e.symm x) (e.symm y) := by
  rw [mult, relabel_edges, edgeMult_map_equiv]
  rfl

/-- Swap each position with its partner in the trailing matching. -/
def flipFin {s : ℕ} (hs : s % 2 = 0) (u : Fin s) : Fin s :=
  ⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1, by have := u.isLt; split_ifs <;> omega⟩

theorem flipFin_flipFin {s : ℕ} (hs : s % 2 = 0) (u : Fin s) :
    flipFin hs (flipFin hs u) = u := by
  apply Fin.ext
  simp only [flipFin]
  split_ifs <;> omega

theorem flipFin_ne {s : ℕ} (hs : s % 2 = 0) (u : Fin s) : flipFin hs u ≠ u := by
  intro h
  have h' := congrArg Fin.val h
  simp only [flipFin] at h'
  split_ifs at h' <;> omega

/-- A matching allocation is the partner relation of a fixed-point-free involution
(the quota form of `ConsLocal.oneMatching`). -/
theorem matching_involution {a : Alloc s} (ha : a.Valid) (hm : a.shape = Shape.matching) :
    ∃ p : Fin s → Fin s, Function.Involutive p ∧ (∀ x, p x ≠ x) ∧
      ∀ x y, a.mult x y = if p x = y then 1 else 0 := by
  have hs := ha.2.1
  refine ⟨fun x => ha.equiv (flipFin hs (ha.equiv.symm x)), ?_, ?_, ?_⟩
  · intro x
    show ha.equiv (flipFin hs (ha.equiv.symm (ha.equiv (flipFin hs (ha.equiv.symm x))))) = x
    rw [Equiv.symm_apply_apply, flipFin_flipFin, Equiv.apply_symm_apply]
  · intro x h
    exact flipFin_ne hs _ ((Equiv.apply_eq_iff_eq_symm_apply _).mp h)
  · intro x y
    have key : ∀ u v w : ℕ, (u % 2 = 0 ∧ w = u + 1 ∨ u % 2 = 1 ∧ w = u - 1) →
        Shape.matching.mult u v = if w = v then 1 else 0 := by
      intro u v w hw
      have h0 : Shape.matching.start = 0 := rfl
      unfold Shape.mult
      rw [show Shape.matching.head = [] from rfl, List.countP_nil, zero_add]
      by_cases h1 : w = v
      · rw [if_pos h1, if_pos (show Shape.matching.start ≤ u ∧ Shape.matching.start ≤ v ∧
          u ≠ v ∧ u / 2 = v / 2 by omega)]
      · rw [if_neg h1, if_neg (show ¬ (Shape.matching.start ≤ u ∧ Shape.matching.start ≤ v ∧
          u ≠ v ∧ u / 2 = v / 2) by omega)]
    have hiff : ha.equiv (flipFin hs (ha.equiv.symm x)) = y ↔
        (flipFin hs (ha.equiv.symm x)).val = (ha.equiv.symm y).val := by
      rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq_symm_apply]
    have hf : ((ha.equiv.symm x).val % 2 = 0 ∧
          (flipFin hs (ha.equiv.symm x)).val = (ha.equiv.symm x).val + 1) ∨
        ((ha.equiv.symm x).val % 2 = 1 ∧
          (flipFin hs (ha.equiv.symm x)).val = (ha.equiv.symm x).val - 1) := by
      simp only [flipFin]
      split_ifs <;> omega
    rw [mult_eq ha, hm, key _ _ _ hf]
    exact if_congr hiff.symm rfl rfl

/-- Build an allocation from its structure: an injective placement of the head positions,
and a fixed-point-free involution `p` on the remaining points. -/
theorem exists_of_partner (sh : Shape) (hs : sh.Fits s) (h : Fin sh.start ↪ Fin s)
    (p : Fin s → Fin s)
    (hp : ∀ x, x ∉ Set.range h → p x ∉ Set.range h ∧ p x ≠ x ∧ p (p x) = x) :
    ∃ a : Alloc s, a.shape = sh ∧ a.Valid ∧
      (∀ i j : Fin sh.start, a.mult (h i) (h j) = sh.mult i.val j.val) ∧
      (∀ x, x ∉ Set.range h → ∀ y, a.mult x y = if p x = y then 1 else 0) := by
  classical
  let k := Fintype.card {x : Fin s // x ∉ Set.range h ∧ x < p x}
  let r : Fin k ≃ {x : Fin s // x ∉ Set.range h ∧ x < p x} := (Fintype.equivFin _).symm
  let F : Fin sh.start ⊕ (Fin k × Bool) → Fin s :=
    Sum.elim (fun i => h i) (fun q => if q.2 then p (r q.1).1 else (r q.1).1)
  have hY (j : Fin k) : (r j).1 ∉ Set.range h := (r j).2.1
  have hYp (j : Fin k) : p (r j).1 ∉ Set.range h := (hp _ (hY j)).1
  have hlt (j : Fin k) : (r j).1 < p (r j).1 := (r j).2.2
  have hpp (j : Fin k) : p (p (r j).1) = (r j).1 := (hp _ (hY j)).2.2
  have hFr (j : Fin k) (b : Bool) : F (.inr (j, b)) ∉ Set.range h := by
    cases b
    · exact hY j
    · exact hYp j
  have hflip (j : Fin k) (b : Bool) : F (.inr (j, !b)) = p (F (.inr (j, b))) := by
    cases b
    · rfl
    · exact (hpp j).symm
  have key (j j' : Fin k) (hq : (r j).1 = p (r j').1) : False := by
    have h1 := hlt j
    have h2 := hlt j'
    rw [hq, hpp j'] at h1
    exact absurd (h1.trans h2) (lt_irrefl _)
  have Finj : Function.Injective F := by
    rintro (i | ⟨j, b⟩) (i' | ⟨j', b'⟩) hEq
    · exact congrArg Sum.inl (h.injective hEq)
    · exact (hFr j' b' ⟨i, hEq⟩).elim
    · exact (hFr j b ⟨i', hEq.symm⟩).elim
    · cases b <;> cases b'
      · have : r j = r j' := Subtype.ext hEq
        rw [r.injective this]
      · exact (key j j' hEq).elim
      · exact (key j' j hEq.symm).elim
      · have hq : (r j).1 = (r j').1 :=
          calc (r j).1 = p (p (r j).1) := (hpp j).symm
            _ = p (p (r j').1) := congrArg p hEq
            _ = (r j').1 := hpp j'
        rw [r.injective (Subtype.ext hq)]
  have Fsurj : Function.Surjective F := by
    intro x
    by_cases hx : x ∈ Set.range h
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨.inl i, rfl⟩
    · obtain ⟨hpx, hne, hppx⟩ := hp x hx
      rcases lt_or_gt_of_ne hne.symm with hl | hl
      · refine ⟨.inr (r.symm ⟨x, hx, hl⟩, false), ?_⟩
        show (r (r.symm ⟨x, hx, hl⟩)).1 = x
        rw [Equiv.apply_symm_apply]
      · have hpY : p x < p (p x) := by rw [hppx]; exact hl
        refine ⟨.inr (r.symm ⟨p x, hpx, hpY⟩, true), ?_⟩
        show p (r (r.symm ⟨p x, hpx, hpY⟩)).1 = x
        rw [Equiv.apply_symm_apply]
        exact hppx
  let eF := Equiv.ofBijective F ⟨Finj, Fsurj⟩
  have hcard : sh.start + k * 2 = s := by
    have := Fintype.card_congr eF
    simpa [Fintype.card_sum, Fintype.card_prod] using this
  have hev := sh.start_even
  let G : Fin s → Fin sh.start ⊕ (Fin k × Bool) := fun i =>
    if hi : i.val < sh.start then .inl ⟨i.val, hi⟩
    else .inr (⟨(i.val - sh.start) / 2, by have := i.isLt; omega⟩,
      decide ((i.val - sh.start) % 2 = 1))
  have hGr (i : Fin s) (hi : sh.start ≤ i.val) (j : Fin k) (b : Bool) :
      G i = .inr (j, b) ↔
        ((i.val - sh.start) / 2 = j.val ∧ ((i.val - sh.start) % 2 = 1 ↔ b = true)) := by
    simp only [G, dif_neg (show ¬ i.val < sh.start by omega)]
    cases b <;> simp [Fin.ext_iff]
  have hGl (i : Fin s) (hi : i.val < sh.start) : G i = .inl ⟨i.val, hi⟩ := by
    simp only [G, dif_pos hi]
  have Ginj : Function.Injective G := by
    intro i i' hEq
    apply Fin.ext
    by_cases hi : i.val < sh.start <;> by_cases hi' : i'.val < sh.start
    · rw [hGl i hi, hGl i' hi'] at hEq
      simpa using hEq
    · rw [hGl i hi] at hEq
      simp [G, hi'] at hEq
    · rw [hGl i' hi'] at hEq
      simp [G, hi] at hEq
    · simp only [G, dif_neg hi, dif_neg hi'] at hEq
      simp [Fin.ext_iff] at hEq
      omega
  let row : Fin s → Fin s := fun i => F (G i)
  have rowinj : Function.Injective row := fun i i' hEq => Ginj (Finj hEq)
  let a : Alloc s := ⟨sh, row⟩
  have ha : a.Valid := ⟨rowinj, hs⟩
  have hhead (i : Fin sh.start) : a.row ⟨i.val, by have := hs.2; omega⟩ = h i := by
    show F (G _) = h i
    rw [hGl _ i.isLt]
    rfl
  refine ⟨a, rfl, ha, ?_, ?_⟩
  · intro i j
    have := mult_row ha ⟨i.val, by have := hs.2; omega⟩ ⟨j.val, by have := hs.2; omega⟩
    rw [hhead, hhead] at this
    exact this
  · intro x hx y
    obtain ⟨u, rfl⟩ := ha.equiv.surjective x
    obtain ⟨v, rfl⟩ := ha.equiv.surjective y
    simp only [Valid.equiv_apply] at hx ⊢
    rw [mult_row ha]
    show sh.mult u.val v.val = if p (a.row u) = a.row v then 1 else 0
    have hu : sh.start ≤ u.val := by
      by_contra hlt'
      exact hx ⟨⟨u.val, by omega⟩, (hhead ⟨u.val, by omega⟩).symm⟩
    obtain ⟨⟨j, b⟩, hGu⟩ : ∃ q : Fin k × Bool, G u = .inr q := by
      simp only [G, dif_neg (show ¬ u.val < sh.start by omega)]
      exact ⟨_, rfl⟩
    have hpx : p (a.row u) = F (.inr (j, !b)) := by
      show p (F (G u)) = _
      rw [hGu, hflip]
    have hheadzero : sh.head.countP (fun e => decide ((e.1 = u.val ∧ e.2 = v.val) ∨
        (e.1 = v.val ∧ e.2 = u.val))) = 0 := by
      rw [List.countP_eq_zero]
      intro e he
      have := sh.head_lt e he
      simp only [decide_eq_true_eq, not_or, not_and]
      constructor <;> intro h1 <;> omega
    have hiff : p (a.row u) = a.row v ↔ G v = .inr (j, !b) := by
      rw [hpx]
      show F _ = F (G v) ↔ _
      exact ⟨fun h => (Finj h).symm, fun h => by rw [h]⟩
    have hu12 := (hGr u hu j b).mp hGu
    have hv_iff : G v = .inr (j, !b) ↔ (sh.start ≤ v.val ∧ (v.val - sh.start) / 2 = j.val ∧
        ((v.val - sh.start) % 2 = 1 ↔ (!b) = true)) := by
      by_cases hv : sh.start ≤ v.val
      · rw [hGr v hv]
        simp only [hv, true_and]
      · rw [hGl v (by omega)]
        simp only [reduceCtorEq, false_iff, not_and]
        intro h1
        omega
    simp only [Shape.mult, hheadzero, zero_add, hiff, hv_iff]
    have hs1 := hs.1
    have hvl := v.isLt
    have hul := u.isLt
    cases b <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, iff_false, iff_true]
        at hu12 ⊢ <;>
      split_ifs <;> omega

end Alloc

/-! ## New-pair partitions -/

/-- The allocations `A` and the triangles `N` cover every new pair exactly k times. -/
def IsNewPairPartition {s : ℕ} (k : ℕ) (A : Multiset (Alloc s)) (N : Blocks (Fin s)) : Prop :=
  (∀ a ∈ A, a.Valid) ∧ IsTripleSystem N ∧
    ∀ x y, x ≠ y → (A.map (fun a => a.mult x y)).sum + pairMultiplicity N x y = k

/-- `k K_s` is m allocations (shapes satisfying P) plus triangles. -/
def NewPairPartition (k s m : ℕ) (P : Shape → Prop) : Prop :=
  ∃ (A : Multiset (Alloc s)) (N : Blocks (Fin s)),
    Multiset.card A = m ∧ (∀ a ∈ A, P a.shape) ∧ IsNewPairPartition k A N

namespace IsNewPairPartition

variable {s k k₁ k₂ : ℕ} {A A₁ A₂ : Multiset (Alloc s)} {N N₁ N₂ : Blocks (Fin s)}

theorem zero : IsNewPairPartition (s := s) 0 0 0 :=
  ⟨by simp, by simp [IsTripleSystem], fun x y _ => by simp [pairMultiplicity]⟩

theorem add (h₁ : IsNewPairPartition k₁ A₁ N₁) (h₂ : IsNewPairPartition k₂ A₂ N₂) :
    IsNewPairPartition (k₁ + k₂) (A₁ + A₂) (N₁ + N₂) := by
  refine ⟨fun a ha => ?_, h₁.2.1.add h₂.2.1, fun x y hxy => ?_⟩
  · rcases Multiset.mem_add.mp ha with h | h
    · exact h₁.1 a h
    · exact h₂.1 a h
  · rw [Multiset.map_add, Multiset.sum_add, pairMultiplicity_add]
    have := h₁.2.2 x y hxy
    have := h₂.2.2 x y hxy
    omega

theorem nsmul (j : ℕ) (h : IsNewPairPartition k A N) :
    IsNewPairPartition (j * k) (j • A) (j • N) := by
  refine ⟨fun a ha => h.1 a (Multiset.mem_of_mem_nsmul ha), h.2.1.nsmul j, fun x y hxy => ?_⟩
  rw [Multiset.map_nsmul, Multiset.sum_nsmul, pairMultiplicity_nsmul, smul_eq_mul, ← Nat.mul_add,
    h.2.2 x y hxy]

/-- Relabel the new points along a permutation. -/
theorem relabel (e : Fin s ≃ Fin s) (h : IsNewPairPartition k A N) :
    IsNewPairPartition k (A.map (Alloc.relabel e)) (N.map (Finset.map e.toEmbedding)) := by
  refine ⟨?_, (isTripleSystem_map _ _).2 h.2.1, fun x y hxy => ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact (h.1 b hb).relabel e
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h' => hxy (congrArg e h')
    have hp := pairMultiplicity_map e.toEmbedding N x y
    simp only [Equiv.toEmbedding_apply] at hp
    rw [hp, Multiset.map_map]
    simp only [Function.comp_def, Alloc.relabel_mult, Equiv.symm_apply_apply]
    exact h.2.2 x y hne

end IsNewPairPartition

namespace NewPairPartition

variable {k k₁ k₂ s m m₁ m₂ : ℕ} {P Q : Shape → Prop}

theorem zero : NewPairPartition 0 s 0 P :=
  ⟨0, 0, rfl, by simp, IsNewPairPartition.zero⟩

theorem add (h₁ : NewPairPartition k₁ s m₁ P) (h₂ : NewPairPartition k₂ s m₂ P) :
    NewPairPartition (k₁ + k₂) s (m₁ + m₂) P := by
  obtain ⟨A₁, N₁, hc₁, hP₁, h₁⟩ := h₁
  obtain ⟨A₂, N₂, hc₂, hP₂, h₂⟩ := h₂
  refine ⟨A₁ + A₂, N₁ + N₂, by rw [Multiset.card_add, hc₁, hc₂], fun a ha => ?_, h₁.add h₂⟩
  rcases Multiset.mem_add.mp ha with h | h
  · exact hP₁ a h
  · exact hP₂ a h

theorem nsmul (j : ℕ) (h : NewPairPartition k s m P) : NewPairPartition (j * k) s (j * m) P := by
  obtain ⟨A, N, hc, hP, h⟩ := h
  exact ⟨j • A, j • N, by rw [Multiset.card_nsmul, hc],
    fun a ha => hP a (Multiset.mem_of_mem_nsmul ha), h.nsmul j⟩

theorem mono (hPQ : ∀ sh, P sh → Q sh) (h : NewPairPartition k s m P) :
    NewPairPartition k s m Q := by
  obtain ⟨A, N, hc, hP, h⟩ := h
  exact ⟨A, N, hc, fun a ha => hPQ _ (hP a ha), h⟩

theorem cast (hk : k₁ = k₂) (hm : m₁ = m₂) (h : NewPairPartition k₁ s m₁ P) :
    NewPairPartition k₂ s m₂ P := hk ▸ hm ▸ h

/-- Index the allocations by `Fin m`: the form `SarvateZhang.works_of_localFills` consumes
(quota i = (alloc i).mult, new-only blocks N). -/
theorem indexed (h : NewPairPartition k s m P) :
    ∃ (alloc : Fin m → Alloc s) (N : Blocks (Fin s)),
      (∀ i, (alloc i).Valid ∧ P (alloc i).shape) ∧ IsTripleSystem N ∧
        ∀ x y, x ≠ y → (∑ i, (alloc i).mult x y) + pairMultiplicity N x y = k := by
  obtain ⟨A, N, hc, hP, hv, hN, hsum⟩ := h
  have hA : ((A.toList : List (Alloc s)) : Multiset (Alloc s)) = A := Multiset.coe_toList A
  have hlen : A.toList.length = m := by rw [Multiset.length_toList, hc]
  subst hlen
  refine ⟨fun i => A.toList[i.1], N, fun i => ?_, hN, fun x y hxy => ?_⟩
  · have hmem : A.toList[i.1] ∈ A := Multiset.mem_toList.mp (List.getElem_mem _)
    exact ⟨hv _ hmem, hP _ hmem⟩
  · have := hsum x y hxy
    rw [← hA, Multiset.map_coe, Multiset.sum_coe] at this
    rw [Fin.sum_univ_fun_getElem A.toList (fun a => a.mult x y)]
    exact this

end NewPairPartition

#print axioms edgeMult_map_equiv
#print axioms Shape.edgeMult_edges
#print axioms Shape.card_edges
#print axioms Alloc.mult_eq
#print axioms Alloc.relabel_mult
#print axioms Alloc.matching_involution
#print axioms Alloc.exists_of_partner
#print axioms IsNewPairPartition.add
#print axioms IsNewPairPartition.nsmul
#print axioms IsNewPairPartition.relabel
#print axioms NewPairPartition.add
#print axioms NewPairPartition.nsmul
#print axioms NewPairPartition.indexed

end SarvateZhang
