module
public import FourHoles.Sharp.Blocks
@[expose] public section
namespace Corner

/-- Scan exactly the counted 16-bit fields of a packed row. -/
def scan (b p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x =>
    let a := x % 65536
    (a == p || b.testBit a) && scan b p n (x >>> 16)

theorem scan_ok {b p n x} (ok : scan b p n x = true) :
    ∀ a ∈ literals n x, a = p ∨ b.testBit a = true := by
  induction n generalizing x with
  | zero => simp [literals]
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ok.1
    · exact ih ok.2 a h

def useRow (b p y : Nat) := scan b p (y % 65536) (y >>> 16)

theorem forced {s : Store} {v b p j}
    (fb : FalseBits v b) (sat : Sat v (s.row j))
    (ok : useRow b p (s.get j) = true) : Holds v p := by
  obtain ⟨a,ha,h⟩ := sat
  exact ((scan_ok ok a ha).resolve_right (fun bit => fb a bit h)) ▸ h

/-- Last row requires all bits set. The sentinel cannot fit in a field. -/
theorem conflict {s : Store} {v b j} (fb : FalseBits v b)
    (sat : Sat v (s.row j)) (ok : useRow b 65536 (s.get j) = true) : False := by
  obtain ⟨a,ha,h⟩ := sat
  have small : ∀ n x, a ∈ literals n x → a < 65536 := by
    intro n
    induction n with
    | zero => simp [literals]
    | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ ht
  exact fb a ((scan_ok ok a ha).resolve_left (Nat.ne_of_lt (small _ _ ha))) h

def walk (s : Store) (i last : Nat) : Nat → Nat → Nat → Bool
  | 0, _, b => decide (last < i) && useRow b 65536 (s.get last)
  | n+1, x, b =>
    let j := x % 262144
    let p := (x >>> 18) % 65536
    decide (j < i) && useRow b p (s.get j) &&
      walk s i last n (x >>> 34) (mark b (flip p))

theorem walk_sound {s i v last n x b} (h : Prefix v s i)
    (fb : FalseBits v b) (ok : walk s i last n x b = true) : False := by
  induction n generalizing x b with
  | zero =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact conflict fb (h _ ok.1) ok.2
  | succ n ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ih (extend fb (opposite (forced fb (h _ ok.1.1) ok.1.2))) ok.2

def fast (s : Store) : Nat → List Nat → Bool
  | _, [] => true
  | i, w::ws =>
    walk s i (w % 262144) ((w >>> 18) % 65536) (w >>> 34)
      (assumeNeg (s.row i)) && fast s (i+1) ws

theorem fastBlock {s : Store} {i j : Nat} (ws : List Nat)
    (ok : fast s i ws = true) (size : i + ws.length = j)
    {v : Nat → Bool} (h : Prefix v s i) : Prefix v s j := by
  induction ws generalizing i with
  | nil => simp at size; subst j; exact h
  | cons w ws ih =>
    simp only [fast,Bool.and_eq_true] at ok
    apply ih ok.2 (by simp at size; omega)
    intro k hk
    by_cases he : k = i
    · subst k
      exact Classical.byContradiction fun hn => walk_sound h (assumeSound hn) ok.1
    · exact h k (by omega)

end Corner
