module
public import FourHoles.Sharp.Raw
@[expose] public section
namespace Corner

theorem xor_flip (p : Nat) : Nat.xor p 1 = flip p := by
  change p ^^^ 1 = _
  have div : (p ^^^ 1) / 2 = p / 2 := by rw [Nat.xor_div_two]; simp
  have par := Nat.xor_mod_two_eq_one (a := p) (b := 1)
  unfold flip
  split <;> omega

noncomputable def seed : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) fun _ next y =>
    Nat.lor (next (Nat.shiftRight y 16)) (Nat.shiftLeft 1 (Nat.mod y 65536))

theorem seed_eq (n y) : seed n y = assumeNeg (literals n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [literals, assumeNeg, ← ih]
    rfl

noncomputable def beginRow (y : Nat) := seed (Nat.mod y 65536) (Nat.shiftRight y 16)

theorem begin_eq (s i) : beginRow (quickGet s i) = assumeNeg (s.row i) := by
  rw [quick_eq]
  exact seed_eq ..

noncomputable def litOK (a p b : Nat) :=
  Bool.rec (motive := fun _ => Bool)
    (Nat.beq (Nat.land 1 (Nat.shiftRight b a)) 1) true (Nat.beq a p)

theorem lit_eq (a p b) : litOK a p b = (a == p || b.testBit a) := by
  unfold litOK
  change Bool.rec (motive := fun _ => Bool) _ _ (a == p) = _
  cases a == p
  · change Nat.beq (1 &&& (b >>> a)) 1 = (1 &&& (b >>> a) != 0)
    apply Bool.eq_iff_iff.mpr
    rw [Nat.beq_eq, Nat.one_and_eq_mod_two]
    simp
  · rfl

noncomputable def sweep (b p : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) fun _ next x =>
    Bool.rec (motive := fun _ => Bool) false (next (Nat.shiftRight x 16))
      (litOK (Nat.mod x 65536) p b)

theorem sweep_eq (b p n x) : sweep b p n x = scan b p n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [scan, ← ih, ← lit_eq]
    change Bool.rec (motive := fun _ => Bool) false _ (litOK (x % 65536) p b) = _
    cases litOK (x % 65536) p b <;> rfl

noncomputable def inspectRow (b p y : Nat) :=
  sweep b p (Nat.mod y 65536) (Nat.shiftRight y 16)

theorem inspectRow_eq (b p y : Nat) : inspectRow b p y = useRow b p y := sweep_eq ..

noncomputable def burst (s : Store) (i last : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ b => Nat.blt last i && inspectRow b 65536 (quickGet s last))
    fun _ next x b =>
      let j := Nat.mod x 262144
      let p := Nat.mod (Nat.shiftRight x 18) 65536
      Nat.blt j i && inspectRow b p (quickGet s j) &&
        next (Nat.shiftRight x 34) (Nat.lor b (Nat.shiftLeft 1 (Nat.xor p 1)))

theorem burst_eq (s i last n x b) : burst s i last n x b = walk s i last n x b := by
  have lt (a : Nat) : Nat.blt a i = decide (a < i) := by apply Bool.eq_iff_iff.mpr; simp
  induction n generalizing x b with
  | zero =>
    rw [walk, ← lt, ← inspectRow_eq, ← quick_eq]
    rfl
  | succ n ih =>
    rw [walk, ← lt, ← inspectRow_eq, ← quick_eq, ← ih, ← xor_flip]
    rfl

noncomputable def turbo (s : Store) : Nat → List Nat → Bool
  | _, [] => true
  | i, w::ws =>
    burst s i (Nat.mod w 262144) (Nat.mod (Nat.shiftRight w 18) 65536)
      (Nat.shiftRight w 34) (beginRow (quickGet s i)) && turbo s (i+1) ws

theorem turbo_eq (s i ws) : turbo s i ws = fast s i ws := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    rw [turbo, fast, burst_eq, ih, begin_eq]
    rfl

theorem turboBlock {s : Store} {i j : Nat} (ws : List Nat)
    (ok : turbo s i ws = true) (size : i + ws.length = j)
    {v : Nat → Bool} (h : Prefix v s i) : Prefix v s j :=
  fastBlock ws ((turbo_eq ..).symm.trans ok) size h

end Corner
