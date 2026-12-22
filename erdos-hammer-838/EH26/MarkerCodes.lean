module

public import EH26.MarkerHistory

/-! Build the optimization type directly from the slot partitions.
The first slot that separates adjacent surviving leaves sets their
cut level. No assumptions about the code's blocks are required. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker.Blocks
open EH25.Opt

variable {k : Nat} {H : Schedule k} (B : Blocks H)

theorem first (i : Nat) (hi : i < B.last) :
    ∃ s < H.slots, B.block (s+1) i ≠ B.block (s+1) (i+1) ∧
      ∀ u ≤ s, B.block u i = B.block u (i+1) := by
  have h : B.block H.slots i ≠ B.block H.slots (i+1) := fun e =>
    Nat.ne_of_lt (Nat.lt_succ_self i) (B.final i (by omega) (i+1) hi e)
  obtain ⟨s,ne,mn⟩ := least (P:=fun s => B.block s i ≠ B.block s (i+1)) ⟨_,h⟩
  have le := mn _ h
  cases s with
  | zero => exact False.elim (ne (B.root i (by omega) (i+1) hi))
  | succ s =>
    refine ⟨s,le,ne,fun u hu => ?_⟩
    exact Classical.byContradiction fun n => Nat.not_succ_le_self s (Nat.le_trans (mn u n) hu)

noncomputable def start (i : Nat) :=
  if hi : i < B.last then (B.first i hi).choose else 0

noncomputable def code : Code :=
  Code.canon ⟨B.last,fun i => H.level (B.start i),B.sign⟩

noncomputable def copy : Copy := ⟨B.code,B.answers,B.group⟩

variable {B} {s t i x y j : Nat}

theorem start_spec (hi : i < B.last) :
    B.start i < H.slots ∧ B.block (B.start i+1) i ≠ B.block (B.start i+1) (i+1) ∧
      ∀ u ≤ B.start i, B.block u i = B.block u (i+1) := by
  rw [start,dif_pos hi]
  exact (B.first i hi).choose_spec

theorem legal (B : Blocks H) : B.code.Legal k (cap k) :=
  Code.canon_legal _ ⟨B.bound,fun _ hi => H.range _ (start_spec (B:=B) hi).1⟩

theorem enumerated (B : Blocks H) : B.code ∈ Code.codes k (cap k) :=
  (Code.codes_iff ..).mpr ⟨B.legal,Code.canon_ok _⟩

theorem cut (hi : i < B.last) : B.code.cut i = H.level (B.start i) := by
  simp [code,Code.canon,hi]

theorem together (xy : x ≤ y) (hy : y ≤ B.last) (hs : s < H.slots)
    (lt : j < H.level s) (e : B.code.block j x = B.code.block j y) :
    B.block (s+1) x = B.block (s+1) y := by
  rw [B.code.same_block xy,B.code.edge_le xy] at e
  induction xy with
  | refl => rfl
  | @step y _ ih =>
    have hi : y < B.last := hy
    have u := e y (by omega) (by omega)
    rw [cut hi] at u
    obtain ⟨ht,_,eq⟩ := start_spec hi
    have l : s < B.start y := Nat.lt_of_not_ge fun p =>
      Nat.not_le_of_lt lt (Nat.le_trans (H.order _ _ p hs) u)
    exact (ih (by omega) (fun i p q => e i p (by omega))).trans (eq _ l)

theorem partition (xy : x ≤ y) (hy : y ≤ B.last) (j : Nat) :
    B.code.block j x = B.code.block j y ↔
    ∀ t, j < H.clock.level t → B.answers t x = B.answers t y := by
  have hx := Nat.le_trans xy hy
  constructor
  · intro e t lt
    by_cases hs : H.clock.slot t < H.slots
    · exact past_eq hx hy hs (Nat.lt_succ_self _) (together xy hy hs lt e)
    · have off (z : Nat) : B.answers t z = 0 :=
        Nat.eq_zero_of_not_pos fun p => hs (reached.mp p).1
      rw [off x,off y]
  · intro e
    rw [B.code.same_block xy,B.code.edge_le xy]
    intro i xi iy
    obtain ⟨hs,ne,_⟩ := start_spec (B:=B) (i:=i) (by omega)
    apply Nat.le_of_not_gt
    intro lt
    rw [cut (show i < B.last by omega)] at lt
    have eq := (recorded hx hy hs).mpr (fun t ht =>
      e t (Nat.lt_of_lt_of_le lt (H.order _ _ (Nat.le_of_lt_succ ht) hs)))
    have lo := B.order _ hs x i xi (by omega)
    have mid := B.order _ hs i (i+1) (by omega) (by omega)
    have hi := B.order _ hs (i+1) y iy hy
    exact ne (Nat.le_antisymm mid (Nat.le_trans hi (eq ▸ lo)))

theorem refinement (B : Blocks H) :
    Refinement k H.clock.stop H.clock.level B.code B.answers := by
  refine ⟨B.legal,fun _ _ _ p => ⟨timed p,H.range _ (reached.mp p).1⟩,
    fun _ _ _ hx hy p => active hx hy p,?_,fun _ _ hx p => splits hx p,
    fun _ _ xy hy => partition xy hy⟩
  intro t x y xy hy px py
  rw [value px,value py]
  exact Nat.succ_le_succ (B.order _ (reached.mp px).1 x y (Nat.le_of_lt xy) hy)

theorem valid {D : Type} {S : System D} (g : B.group < S.groups) :
    B.copy.Valid H.clock S k := ⟨g,B.refinement⟩

theorem flattened (B : Blocks H) : B.copy.Flat H.clock :=
  fun _ _ _ _ lt eq p => flat lt eq p

end EH26.Geo.Words.Game.Marker.Blocks
