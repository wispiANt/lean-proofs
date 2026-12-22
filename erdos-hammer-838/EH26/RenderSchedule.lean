module

public import EH26.RenderCapacity

/-! Finite recognition of refinement trees and stage calendars.
Outside the proposed time interval the displayed replies are zero. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH25.Opt

structure Schedule where
  stop : Nat
  level : Nat → Nat
  data : Nat → Tree

namespace Schedule

set_option synthInstance.maxSize 512

def q (s : Schedule) (r : Nat) : Tree :=
  fun t x => if t < s.stop then s.data r t x else 0

variable (s : Schedule) (k : Nat) (a : Code) (r : Nat)

def localOK : Prop :=
  a.Legal k (cap k) ∧
  (∀ t < s.stop, ∀ x ≤ a.last, ∀ y ≤ a.last, 0 < s.q r t x →
    (0 < s.q r t y ↔ SamePast (s.q r) t x y)) ∧
  (∀ t < s.stop, ∀ y ≤ a.last, ∀ x < y, 0 < s.q r t x → 0 < s.q r t y →
    s.q r t x ≤ s.q r t y) ∧
  (∀ t < s.stop, ∀ x ≤ a.last, 0 < s.q r t x →
    ∃ y ≤ a.last, 0 < s.q r t y ∧ s.q r t x ≠ s.q r t y) ∧
  ∀ y ≤ a.last, ∀ x ≤ y, ∀ j < k,
    a.block j x = a.block j y ↔ ∀ t < s.stop, j < s.level t → s.q r t x = s.q r t y

/-- Compare bit lengths without materializing the very large cap. -/
def legality : Decidable (a.Legal k (cap k)) := by
  let n := 10 + 2*(mBase k)^3
  have iff : (a.last = 0 ∨ a.last.log2 < n) ↔ a.last < cap k := by
    by_cases h : a.last = 0
    · exact iff_of_true (.inl h) (h.symm ▸ cap_pos k)
    · simp only [h,false_or]
      exact Nat.log2_lt h
  letI : Decidable (a.last < cap k) := decidable_of_iff _ iff
  unfold Code.Legal
  exact instDecidableAnd

instance : Decidable (s.localOK k a r) := by
  letI := legality k a
  unfold localOK SamePast
  infer_instance

def OK (c : Nat) (A : Nat → Code) : Prop :=
  (∀ t < s.stop, 0 < s.level t ∧ s.level t < k) ∧
  (∀ t < s.stop, ∀ i ≤ t, s.level t ≤ s.level i) ∧
  (∀ r < c, s.localOK k (A r) r) ∧
  ∀ r < c, ∀ u < c, ∀ t < s.stop, ∀ x ≤ (A r).last, ∀ y ≤ (A u).last,
    0 < s.q r t x → 0 < s.q u t y → r = u

instance (c : Nat) (A : Nat → Code) : Decidable (s.OK k c A) := by
  unfold OK
  infer_instance

variable {s k a r} {c : Nat} {A : Nat → Code}

theorem timed {x t : Nat} (h : 0 < s.q r t x) : t < s.stop := by
  unfold q at h
  split at h <;> omega

theorem valid (st : ∀ t < s.stop, 0 < s.level t ∧ s.level t < k)
    (h : s.localOK k a r) : Refinement k s.stop s.level a (s.q r) := by
  obtain ⟨legal,act,ord,spl,part⟩ := h
  refine ⟨legal,fun t _ _ p => ⟨timed p,st t (timed p)⟩,
    fun t x y hx hy px => act t (timed px) x hx y hy px,
    fun t x y xy hy px => ord t (timed px) y hy x xy px,
    fun t x hx px => spl t (timed px) x hx px,?_⟩
  intro x y xy hy j
  have off (t : Nat) (ht : ¬t < s.stop) : s.q r t x = s.q r t y := by
    simp [q,ht]
  by_cases hj : j < k
  · rw [part y hy x xy j hj]
    constructor
    · intro u t lt
      exact if ht : t < s.stop then u t ht lt else off t ht
    · exact fun u t _ => u t
  · have b := (a.same_block xy j).mpr (by
      rcases Nat.eq_or_lt_of_le xy with e|lt
      · rw [e,a.edge_diag]; omega
      · have := (a.edge_range legal lt hy).2
        omega)
    exact ⟨fun _ t jt => off t (fun ht => by have := (st t ht).2; omega),fun _ => b⟩

def arena (h : s.OK k c A) : Arena k c A where
  stop := s.stop
  level := s.level
  tree := s.q
  order i t le ht := h.2.1 t ht i le
  refine r hr := valid h.1 (h.2.2.1 r hr)
  owner r hr u hu t x y hx hy px := h.2.2.2 r hr u hu t (timed px) x hx y hy px

/-- The finite predicate is insensitive to all off-board entries. -/
theorem ok_of (g : Arena k c A) (hs : Small g) (d : s.stop = g.stop)
    (l : ∀ t < s.stop, s.level t = g.level t)
    (e : ∀ r < c, ∀ t x, x ≤ (A r).last → s.q r t x = g.tree r t x) :
    s.OK k c A := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    rw [l t ht]
    exact hs.stages t (d ▸ ht)
  · intro t ht i it
    rw [l t ht,l i (by omega)]
    exact g.order i t it (d ▸ ht)
  · intro r hr
    have h := g.refine r hr
    refine ⟨h.legal,?_,?_,?_,?_⟩
    · intro t _ x hx y hy
      simp only [SamePast,e r hr _ x hx,e r hr _ y hy]
      exact h.active t x y hx hy
    · intro t _ y hy x xy
      rw [e r hr _ x (by omega),e r hr _ y hy]
      exact h.order t x y xy hy
    · intro t _ x hx px
      rw [e r hr _ x hx] at px
      obtain ⟨y,hy,py,ne⟩ := h.splits _ _ hx px
      refine ⟨y,hy,?_⟩
      rw [e r hr _ x hx,e r hr _ y hy]
      exact ⟨py,ne⟩
    · intro y hy x xy j _
      have hx : x ≤ (A r).last := by omega
      rw [h.partition _ _ xy hy]
      constructor
      · intro p t ht
        rw [l _ ht,e r hr _ x hx,e r hr _ y hy]
        exact p t
      · intro p t jt
        rw [← e r hr _ x hx,← e r hr _ y hy]
        by_cases ht : t < s.stop
        · exact p t ht (by rwa [l _ ht])
        · simp [q,ht]
  · intro r hr u hu t _ x hx y hy
    rw [e r hr _ x hx,e u hu _ y hy]
    exact g.owner r hr u hu t x y hx hy

end Schedule
end EH26.Geo.Words.Game.Render
