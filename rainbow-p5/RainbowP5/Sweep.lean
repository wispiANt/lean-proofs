module

public import RainbowP5.Sound

@[expose] public section
namespace RainbowP5
namespace Sweep

def loop : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && loop n f

theorem get {n : Nat} {f : Nat → Bool} (h : loop n f = true) {i : Nat}
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i; exact h.1
    · exact ih h.2 (by omega)

def positive (a b c d : Nat) := Nat.ble 1120000000000001 (total a b c d)
def slice (d c : Nat) :=
  loop (c+1) fun b => loop (b+1) fun a => positive a b c d

theorem sound (h : loop 64 (fun d => loop (d+1) (slice d)) = true)
    (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < 64) :
    0 < coeff a b c d := by
  have hc := get (get h hd) (Nat.lt_succ_of_le hcd)
  unfold slice at hc
  have ha := get (get hc (Nat.lt_succ_of_le hbc)) (Nat.lt_succ_of_le hab)
  rw [positive, Nat.ble_eq] at ha
  have := total_ok a b c d
  omega

theorem step {n : Nat} {f : Nat → Bool} (x : f n = true)
    (xs : loop n f = true) : loop (n+1) f = true := by
  rw [loop,x,xs]; rfl

end Sweep
end RainbowP5
