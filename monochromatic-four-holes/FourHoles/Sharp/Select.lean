module
public import FourHoles.Sharp.Turbo
@[expose] public section
namespace Corner

noncomputable def select : Store → Nat → Nat :=
  Store.rec (motive := fun _ => Nat → Nat)
    (fun n i => Nat.shiftRight n
      (Nat.mod (Nat.shiftRight n (Nat.mul (Nat.mod i 32) 16)) 65536))
    (fun _ _ left right i =>
      Bool.rec (motive := fun _ => Nat → Nat) right left
        (Nat.beq (Nat.mod i 2) 0) (Nat.shiftRight i 1))

theorem select_eq (s : Store) (i : Nat) : select s i = s.get i := by
  induction s generalizing i with
  | leaf n => rfl
  | fork a b ha hb =>
    change Bool.rec (motive := fun _ => Nat → Nat) (select b) (select a)
      (Nat.beq (i % 2) 0) (i >>> 1) = _
    rw [Store.get]
    by_cases h : i % 2 = 0
    · rw [ite_eq_left h, h]
      exact ha _
    · rw [ite_eq_right h, show i % 2 = 1 by omega]
      exact hb _

noncomputable def dispatch (s : Store) (i last : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ b => Nat.blt last i && inspectRow b 65536 (select s last))
    fun _ next x b =>
      let j := Nat.mod x 262144
      let p := Nat.mod (Nat.shiftRight x 18) 65536
      Nat.blt j i && inspectRow b p (select s j) &&
        next (Nat.shiftRight x 34) (Nat.lor b (Nat.shiftLeft 1 (Nat.xor p 1)))

theorem dispatch_eq (s i last n x b) : dispatch s i last n x b = walk s i last n x b := by
  have lt (a : Nat) : Nat.blt a i = decide (a < i) := by apply Bool.eq_iff_iff.mpr; simp
  induction n generalizing x b with
  | zero =>
    rw [walk, ← lt, ← inspectRow_eq, ← select_eq]
    rfl
  | succ n ih =>
    rw [walk, ← lt, ← inspectRow_eq, ← select_eq, ← ih, ← xor_flip]
    rfl

noncomputable def chosen (s : Store) : Nat → List Nat → Bool
  | _, [] => true
  | i, w::ws =>
    dispatch s i (Nat.mod w 262144) (Nat.mod (Nat.shiftRight w 18) 65536)
      (Nat.shiftRight w 34) (beginRow (quickGet s i)) && chosen s (i+1) ws

theorem chosen_eq (s i ws) : chosen s i ws = fast s i ws := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    rw [chosen, fast, dispatch_eq, ih, begin_eq]
    rfl

theorem chosenBlock {s : Store} {i j : Nat} (ws : List Nat)
    (ok : chosen s i ws = true) (size : i + ws.length = j)
    {v : Nat → Bool} (h : Prefix v s i) : Prefix v s j :=
  fastBlock ws ((chosen_eq ..).symm.trans ok) size h

end Corner
