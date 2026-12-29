module

public import Mathlib

@[expose] public section

/-! Pack a function on small ranks into base 1024.
All updates below are identities in ℕ; a digit is read only after
bounding all of its predecessors strictly below 1024. -/
namespace Myers.Word.Digits

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 1024 * pack n (fun i => f (i+1))

def read (p i : ℕ) : ℕ := Nat.mod (Nat.div p (Nat.pow 1024 i)) 1024

theorem lookup (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < n)
    (hf : ∀ j, f j < 1024) : read (pack n f) i = f i := by
  unfold read
  change pack n f / 1024^i % 1024 = f i
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun j => f (j+1)) i (by omega) (fun j => hf _)

theorem add (n : ℕ) (f g : ℕ → ℕ) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, pack, ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem scale (n a : ℕ) (f : ℕ → ℕ) :
    pack n (fun i => a*f i) = a*pack n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, ih (fun i => f (i+1))]
    ring

theorem zero (n : ℕ) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, ih]

def mask (k : ℕ) := Nat.div (Nat.sub (Nat.pow 1024 k) 1) 1023

theorem low (n k : ℕ) (hk : k ≤ n) :
    pack n (fun i => if i < k then 1 else 0) = mask k := by
  have he : 1023 * pack n (fun i => if i < k then 1 else 0) + 1 = 1024 ^ k := by
    induction k generalizing n with
    | zero => simp [zero]
    | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [pack, pow_succ]
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
        specialize ih n (by omega)
        omega
  change _ = (1024 ^ k - 1) / 1023
  omega

theorem high (n k : ℕ) (hk : k ≤ n) :
    pack n (fun i => if k ≤ i then 1 else 0) = mask n - mask k := by
  have he : pack n (fun i => if k ≤ i then 1 else 0) + pack n (fun i => if i < k then 1 else 0) =
      pack n (fun i => if i < n then 1 else 0) := by
    rw [← add]
    suffices hc : ∀ (m : ℕ) (f g : ℕ → ℕ), (∀ i < m, f i = g i) → pack m f = pack m g by
      exact hc _ _ _ (by intro i hi; split_ifs <;> omega)
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro f g hg
      rw [pack, pack, hg 0 (by omega), ih _ (fun i => g (i+1)) (fun i hi => hg _ (by omega))]
  rw [low n k hk, low n n le_rfl] at he
  omega
end Myers.Word.Digits
