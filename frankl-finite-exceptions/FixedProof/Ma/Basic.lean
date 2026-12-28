module

public import FixedProof.Ma.Shift
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 2, on the layer of `d`-sets, `d = n - k`: the complemented families, their weights
`wt`, lifts, and models. The proof formalized in this package is Ma's. -/
open Finset
namespace Ma

/-- The range of Ma's Theorem 1.2 with `k > t`, in terms of `d = n - k`. -/
structure Par (r t n d : ℕ) : Prop where
  hr : 3 ≤ r
  ht : 1 ≤ t
  hkt : t + d < n
  hnd : n ≤ r * d
  h2 : n + 3 ≤ 2 * d + t + r

variable {n d m p r t i : ℕ}

/-- the first `m` points -/
def seg (n m : ℕ) : PointSet n := univ.filter fun x => x.val < m

@[simp] theorem mem_seg {x : Fin n} : x ∈ seg n m ↔ x.val < m := by simp [seg]

theorem card_seg (h : m ≤ n) : (seg n m).card = m := by
  have : seg n m = (univ : Finset (Fin m)).map (Fin.castLEEmb h) := by
    ext x; simp only [mem_seg, mem_map, mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem seg_mono (h : p ≤ m) : seg n p ⊆ seg n m := fun x hx => mem_seg.mpr ((mem_seg.mp hx).trans_le h)

/-- the number of ways to complete an `a`-set on `[m]` to a `d`-set on `[n]` -/
def wt (n d m a : ℕ) : ℕ := if a ≤ d then (n - m).choose (d - a) else 0

def W (n d m : ℕ) (D : Family n) : ℕ := ∑ A ∈ D, wt n d m A.card

def lift (d m : ℕ) (D : Family n) : Family n := univ.filter fun S => S.card = d ∧ S ∩ seg n m ∈ D

theorem mem_lift {D : Family n} {S : PointSet n} : S ∈ lift d m D ↔ S.card = d ∧ S ∩ seg n m ∈ D := by simp [lift]

theorem fiber_card {G A : PointSet n} (hA : A ⊆ G) :
    (univ.filter fun S : PointSet n => S.card = d ∧ S ∩ G = A).card = if A.card ≤ d then (n - G.card).choose (d - A.card) else 0 := by
  split_ifs with h
  · rw [show n - G.card = Gᶜ.card by rw [card_compl, Fintype.card_fin], ← card_powersetCard]
    refine card_bij' (fun S _ => S \ G) (fun B _ => A ∪ B) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hS
      refine mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
      have := card_sdiff_add_card_inter S G
      rw [h2] at this; omega
    · intro B hB
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
      have hd : Disjoint A B := disjoint_left.mpr fun x hx hx' => mem_compl.mp (h1 hx') (hA hx)
      refine mem_filter.mpr ⟨mem_univ _, by rw [card_union_of_disjoint hd]; omega, ?_⟩
      rw [union_inter_distrib_right, inter_eq_left.mpr hA, disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun x hx hx' => mem_compl.mp (h1 hx) hx'), union_empty]
    · intro S hS
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hS
      change A ∪ S \ G = S
      rw [← h2, union_comm]; exact sdiff_union_inter S G
    · intro B hB
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
      change (A ∪ B) \ G = B
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hA, empty_union]
      exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun x hx hx' => mem_compl.mp (h1 hx) hx')
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro S - ⟨h1, h2⟩
    exact h (by rw [← h1, ← h2]; exact card_le_card inter_subset_left)

theorem card_lift {D : Family n} (hm : m ≤ n) (hD : ∀ A ∈ D, A ⊆ seg n m) : (lift d m D).card = W n d m D := by
  rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ seg n m) (t := D) (fun S hS => (mem_lift.mp hS).2)]
  refine sum_congr rfl fun A hA => ?_
  have h : (lift d m D).filter (fun S => S ∩ seg n m = A) = univ.filter fun S => S.card = d ∧ S ∩ seg n m = A := by
    ext S; simp only [mem_filter, mem_lift, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hA⟩, h.2⟩⟩
  rw [h, fiber_card (hD A hA), wt, card_seg hm]

/-- the `d`-sets with at most `i` points in `M`: a model, Ma's `C_i(M)` -/
def modl (d i : ℕ) (M : PointSet n) : Family n := univ.filter fun S => S.card = d ∧ (S ∩ M).card ≤ i

theorem mem_modl {M S : PointSet n} : S ∈ modl d i M ↔ S.card = d ∧ (S ∩ M).card ≤ i := by simp [modl]

/-- the size of a model with a block of `M` points and index `i` -/
def ms (n d M i : ℕ) : ℕ := ∑ j ∈ range (i + 1), M.choose j * wt n d M j

theorem card_modl (M : PointSet n) : (modl d i M).card = ms n d M.card i := by
  rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ M) (t := M.powerset.filter fun A => A.card ≤ i)
    (fun S hS => mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, (mem_modl.mp hS).2⟩))]
  have h1 : ∀ A ∈ M.powerset.filter (fun A => A.card ≤ i), ((modl d i M).filter fun S => S ∩ M = A).card = wt n d M.card A.card := by
    intro A hA
    obtain ⟨hA, hi⟩ := mem_filter.mp hA
    rw [wt, ← fiber_card (mem_powerset.mp hA)]
    congr 1; ext S; simp only [mem_filter, mem_modl, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hi⟩, h.2⟩⟩
  rw [sum_congr rfl h1, ms, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (i + 1))
    (fun A hA => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hA).2))]
  refine sum_congr rfl fun j hj => ?_
  have h2 : ((M.powerset.filter fun A => A.card ≤ i).filter fun A => A.card = j) = M.powersetCard j := by
    ext A; simp only [mem_filter, mem_powerset, mem_powersetCard]
    have := mem_range.mp hj
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  rw [h2, sum_congr rfl (fun A hA => by rw [(mem_powersetCard.mp hA).2]), sum_const, card_powersetCard, nsmul_eq_mul, Nat.cast_id]

/-- the size of the model of index `i` in the problem -/
def bs (r t n d i : ℕ) : ℕ := ms n d (t + r * i) i

def idx (r t m : ℕ) : Finset ℕ := (range (m + 1)).filter fun i => t + r * i ≤ m

theorem mem_idx (hr : 1 ≤ r) : i ∈ idx r t m ↔ t + r * i ≤ m := by
  simp only [idx, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h; have := Nat.le_mul_of_pos_left i hr; omega

/-- Ma's `B_m`: the largest model with a block inside `[m]` -/
def bmax (r t n d m : ℕ) : ℕ := (idx r t m).sup (bs r t n d)

theorem bs_le (hr : 1 ≤ r) (h : t + r * i ≤ m) : bs r t n d i ≤ bmax r t n d m :=
  le_sup (f := bs r t n d) ((mem_idx hr).mpr h)

theorem bmax_mono (h : p ≤ m) (hr : 1 ≤ r) : bmax r t n d p ≤ bmax r t n d m :=
  Finset.sup_le fun _ hi => bs_le hr (((mem_idx hr).mp hi).trans h)

theorem bmax_attained (hr : 1 ≤ r) (h : t ≤ m) : ∃ i, t + r * i ≤ m ∧ bs r t n d i = bmax r t n d m := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_sup (idx r t m) ⟨0, (mem_idx hr).mpr (by simpa using h)⟩ (bs r t n d)
  exact ⟨i, (mem_idx hr).mp hi, h.symm⟩

/-- the family `G` of `d`-sets is a model with a block of `t + r i` points in `[m]` -/
def IsModel (r t d m : ℕ) (G : Family n) : Prop :=
  ∃ (i : ℕ) (M : PointSet n), M ⊆ seg n m ∧ M.card = t + r * i ∧ G = modl d i M

theorem IsModel.mono {G : Family n} (h : IsModel r t d p G) (hp : p ≤ m) : IsModel r t d m G := by
  obtain ⟨i, M, h1, h2, h3⟩ := h; exact ⟨i, M, h1.trans (seg_mono hp), h2, h3⟩

theorem IsModel.card_le {G : Family n} (h : IsModel r t d m G) (hm : m ≤ n) (hr : 1 ≤ r) : G.card ≤ bmax r t n d m := by
  obtain ⟨i, M, h1, h2, rfl⟩ := h
  rw [card_modl, h2]
  exact bs_le hr (by have := card_le_card h1; rwa [h2, card_seg hm] at this)

end Ma
