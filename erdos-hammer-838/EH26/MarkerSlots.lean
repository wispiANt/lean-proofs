module

public import EH26.MarkerObserved

/-! Flattening a slot. Number every possible entrance block, including
ones that disappear under pruning. This gives fixed times even when
the surviving decisions on different branches are mutually exclusive.
Unary blocks give no positive answer. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt

structure Schedule (k : Nat) where
  slots : Nat
  level : Nat → Nat
  width : Nat
  pos : 0 < width
  order : ∀ s t, s ≤ t → t < slots → level t ≤ level s
  range : ∀ s < slots, 0 < level s ∧ level s < k

variable {k : Nat}

namespace Schedule

def clock (H : Schedule k) : Calendar where
  stop := H.slots * H.width
  slot t := t / H.width
  slots := H.slots
  level t := H.level (t / H.width)
  order _ _ le ht := H.order _ _ (Nat.div_le_div_right le) ((Nat.div_lt_iff_lt_mul H.pos).mpr ht)
  mono _ _ le _ := Nat.div_le_div_right le
  bound _ ht := (Nat.div_lt_iff_lt_mul H.pos).mpr ht

def time (H : Schedule k) (s i : Nat) := H.width * s + i

variable {H : Schedule k} {i s t : Nat}

theorem slot_time (s : Nat) (hi : i < H.width) : H.clock.slot (H.time s i) = s := by
  change (H.width * s + i) / H.width = s
  rw [Nat.mul_add_div H.pos,Nat.div_eq_of_lt hi,Nat.add_zero]

theorem index_time (s : Nat) (hi : i < H.width) : H.time s i % H.width = i := by
  rw [time,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem earlier (lt : H.clock.slot s < H.clock.slot t) : s < t :=
  Nat.lt_of_not_ge fun le => Nat.not_le_of_lt lt (Nat.div_le_div_right le)

theorem identify (e : H.clock.slot s = H.clock.slot t) (f : s % H.width = t % H.width) :
    s = t := by
  change s / H.width = t / H.width at e
  conv => lhs; rw [← Nat.div_add_mod s H.width,e,f,Nat.div_add_mod]

end Schedule

/-- The ordered partitions at slot entrances. The final partition
uses one retained representative per branch. The identifier of a
block may change between successive slots, even if it does not split. -/
structure Blocks (H : Schedule k) where
  last : Nat
  bound : last < cap k
  block : Nat → Nat → Nat
  small : ∀ s < H.slots, ∀ x ≤ last, block s x < H.width
  order : ∀ s, s ≤ H.slots → ∀ x y, x ≤ y → y ≤ last → block s x ≤ block s y
  root : ∀ x ≤ last, ∀ y ≤ last, block 0 x = block 0 y
  final : ∀ x ≤ last, ∀ y ≤ last, block H.slots x = block H.slots y → x = y
  refines : ∀ s t, s ≤ t → t ≤ H.slots → ∀ x ≤ last, ∀ y ≤ last,
    block t x = block t y → block s x = block s y
  sign : Nat → Nat → Nat → Bool
  group : Nat

namespace Blocks

variable {H : Schedule k} (B : Blocks H)

def Split (s x : Nat) :=
  ∃ y ≤ B.last, B.block s x = B.block s y ∧ B.block (s+1) x ≠ B.block (s+1) y

def Reached (t x : Nat) :=
  H.clock.slot t < H.slots ∧ t % H.width = B.block (H.clock.slot t) x ∧
  B.Split (H.clock.slot t) x

open Classical in
noncomputable def answers : Tree :=
  fun t x => if B.Reached t x then B.block (H.clock.slot t + 1) x + 1 else 0

variable {B} {s t x y : Nat}

theorem reached : 0 < B.answers t x ↔ B.Reached t x := by
  unfold answers
  split <;> simp_all

theorem value (p : 0 < B.answers t x) :
    B.answers t x = B.block (H.clock.slot t + 1) x + 1 := by
  rw [answers,if_pos (reached.mp p)]

theorem timed (p : 0 < B.answers t x) : t < H.clock.stop :=
  (Nat.div_lt_iff_lt_mul H.pos).mp (reached.mp p).1

theorem along (p : 0 < B.answers t x) (hx : x ≤ B.last) :
    0 < B.answers t y ↔ B.block (H.clock.slot t) x = B.block (H.clock.slot t) y := by
  obtain ⟨lt,e,z,hz,eq,ne⟩ := reached.mp p
  constructor
  · intro q
    exact e.symm.trans (reached.mp q).2.1
  · intro same
    apply reached.mpr
    refine ⟨lt,e.trans same,?_⟩
    by_cases other : B.block (H.clock.slot t + 1) x = B.block (H.clock.slot t + 1) y
    · exact ⟨z,hz,same.symm.trans eq,other ▸ ne⟩
    · exact ⟨x,hx,same.symm,Ne.symm other⟩

end Blocks
end EH26.Geo.Words.Game.Marker
