module
public import FourHoles.Sharp.Fast
@[expose] public section
namespace Corner

/-- Nat.rec avoids the extra data in course-of-values recursion. -/
noncomputable def fields (b p : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) fun _ next x =>
    let a := Nat.mod x 65536
    (Nat.beq a p || !(Nat.beq (Nat.land 1 (Nat.shiftRight b a)) 0)) &&
      next (Nat.shiftRight x 16)

theorem fields_eq (b p n x : Nat) : fields b p n x = scan b p n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [scan, ← ih]
    rfl

noncomputable def test (b p y : Nat) :=
  fields b p (Nat.mod y 65536) (Nat.shiftRight y 16)

theorem test_eq (b p y : Nat) : test b p y = useRow b p y := fields_eq ..

noncomputable def quickGet : Store → Nat → Nat :=
  Store.rec (motive := fun _ => Nat → Nat)
    (fun n i => Nat.shiftRight n
      (Nat.mod (Nat.shiftRight n (Nat.mul (Nat.mod i 32) 16)) 65536))
    (fun _ _ left right i =>
      bif Nat.beq (Nat.mod i 2) 0 then left (Nat.shiftRight i 1)
      else right (Nat.shiftRight i 1))


theorem quick_eq (s : Store) (i : Nat) : quickGet s i = s.get i := by
  induction s generalizing i with
  | leaf n => rfl
  | fork a b ha hb =>
    change (bif Nat.beq (i % 2) 0 then quickGet a (i >>> 1) else quickGet b (i >>> 1)) = _
    rw [ha, hb, Store.get]
    by_cases h : i % 2 = 0
    · simp [h]
    · have e : Nat.beq (i % 2) 0 = false := by rw [show i % 2 = 1 by omega]; rfl
      simp [h,e]

noncomputable def loop (s : Store) (i last : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ b => Nat.blt last i && test b 65536 (quickGet s last))
    fun _ next x b =>
      let j := Nat.mod x 262144
      let p := Nat.mod (Nat.shiftRight x 18) 65536
      Nat.blt j i && test b p (quickGet s j) &&
        next (Nat.shiftRight x 34) (Nat.lor b (Nat.shiftLeft 1 (flip p)))

theorem loop_eq (s i last n x b) : loop s i last n x b = walk s i last n x b := by
  have lt (a : Nat) : Nat.blt a i = decide (a < i) := by apply Bool.eq_iff_iff.mpr; simp
  induction n generalizing x b with
  | zero =>
    rw [walk, ← lt, ← test_eq, ← quick_eq]
    rfl
  | succ n ih =>
    rw [walk, ← lt, ← test_eq, ← quick_eq, ← ih]
    rfl

noncomputable def raw (s : Store) : Nat → List Nat → Bool
  | _, [] => true
  | i, w::ws =>
    loop s i (Nat.mod w 262144) (Nat.mod (Nat.shiftRight w 18) 65536)
      (Nat.shiftRight w 34) (assumeNeg (s.row i)) && raw s (i+1) ws

theorem raw_eq (s i ws) : raw s i ws = fast s i ws := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    rw [raw, fast, loop_eq, ih]
    rfl

theorem rawBlock {s : Store} {i j : Nat} (ws : List Nat)
    (ok : raw s i ws = true) (size : i + ws.length = j)
    {v : Nat → Bool} (h : Prefix v s i) : Prefix v s j :=
  fastBlock ws ((raw_eq ..).symm.trans ok) size h

end Corner
