module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord.Packing

/-- Little-endian coefficient stream. For X-degree < R, index i + R*j
represents X^i Y^j, padding missing terms with zeroes. -/
def eval (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + B * eval B as

/-- Test the low digit against half the radix, then drop it. -/
def clear (H : ℤ) : ℕ → ℤ → Prop
  | 0, _ => True
  | n+1, z => z % (2*H) < H ∧ clear H n (z / (2*H))

theorem digit {H a q : ℤ} (hH : 0 < H) (ha : -H < a ∧ a < H)
    (hc : (a + 2*H*q) % (2*H) < H) :
    0 ≤ a ∧ (a + 2*H*q) / (2*H) = q := by
  let z := a + 2*H*q
  have hm := Int.emod_nonneg z (by omega : 2*H ≠ 0)
  have he := Int.emod_add_mul_ediv z (2*H)
  change z % (2*H) < H at hc
  have he' : z % (2*H) + 2*H*(z / (2*H)) = a + 2*H*q := he
  have hq : z / (2*H) = q := by
    rcases lt_trichotomy (z / (2*H)) q with h | h | h
    · have := mul_le_mul_of_nonneg_left (show z / (2*H) + 1 ≤ q by omega)
        (show 0 ≤ 2*H by omega)
      linarith
    · exact h
    · have := mul_le_mul_of_nonneg_left (show q + 1 ≤ z / (2*H) by omega)
        (show 0 ≤ 2*H by omega)
      linarith
  rw [hq] at he'
  exact ⟨by omega, hq⟩

/-- Lemma 13 in flattened form. For β positive take H = 2^(β-1).
The sign of the entire packed value is unnecessary. -/
theorem sound {H : ℤ} (hH : 0 < H) (as : List ℤ)
    (bound : ∀ a ∈ as, -H < a ∧ a < H)
    (test : clear H as.length (eval (2*H) as)) :
    ∀ a ∈ as, 0 ≤ a := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, eval, clear] at test
    obtain ⟨ha, hq⟩ := digit hH (bound a (by simp)) test.1
    have ht := test.2
    rw [hq] at ht
    exact List.forall_mem_cons.mpr ⟨ha, ih (fun b hb => bound b (by simp [hb])) ht⟩

theorem of_bits (b n z : ℕ)
    (bits : ∀ i < n, z.testBit (b + i*(b+1)) = false) :
    clear (2^b) n z := by
  induction n generalizing z with
  | zero => trivial
  | succ n ih =>
    rw [clear, mul_comm (2 : ℤ), ← pow_succ]
    constructor
    · suffices z % 2^(b+1) < 2^b by exact_mod_cast this
      by_contra! h
      obtain ⟨i, hi, ht⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
      rw [Nat.testBit_mod_two_pow] at ht
      have h0 : z.testBit b = false := by simpa using bits 0 (Nat.zero_lt_succ n)
      by_cases he : i = b
      · simp [he, h0] at ht
      · simp [show ¬i < b+1 by omega] at ht
    · have eq : (z : ℤ) / 2^(b+1) = ↑(z / 2^(b+1)) := by
        rw [Int.natCast_ediv]
        simp
      rw [eq]
      apply ih
      intro i hi
      rw [Nat.testBit_div_two_pow, show b + i*(b+1) + (b+1) = b + (i+1)*(b+1) by ring]
      exact bits (i+1) (by omega)

theorem lemma13 (b : ℕ) (as : List ℤ) (N mask : ℕ)
    (packed : eval (2^(b+1)) as = N)
    (bound : ∀ a ∈ as, -(2^b) < a ∧ a < 2^b)
    (covers : ∀ i < as.length, mask.testBit (b+i*(b+1)) = true)
    (test : N &&& mask = 0) : ∀ a ∈ as, 0 ≤ a := by
  apply sound (H := 2^b) (by positivity) as bound
  rw [mul_comm, ← pow_succ, packed]
  apply of_bits
  intro i hi
  have h := congrArg (fun x : ℕ => x.testBit (b+i*(b+1))) test
  simpa [Nat.testBit_and, covers i hi] using h

def poly (x y : ℤ) (rows : List (List ℤ)) : ℤ :=
  eval y (rows.map (eval x))

theorem append (x : ℤ) (r s : List ℤ) :
    eval x (r ++ s) = eval x r + x^r.length * eval x s := by
  induction r with
  | nil => simp [eval]
  | cons a r ih => simp only [List.cons_append, eval, ih, List.length_cons, pow_succ]; ring

theorem flatten (x : ℤ) (R : ℕ) (rows : List (List ℤ))
    (width : ∀ r ∈ rows, r.length = R) :
    eval x rows.flatten = poly x (x^R) rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [List.flatten_cons, append, width r (by simp), ih (fun a ha => width a (by simp [ha]))]
    rfl

theorem rectangle (b R : ℕ) (rows : List (List ℤ)) (mask : ℕ)
    (width : ∀ r ∈ rows, r.length = R)
    (bound : ∀ r ∈ rows, ∀ a ∈ r, -(2^b) < a ∧ a < 2^b)
    (covers : ∀ i < rows.flatten.length, mask.testBit (b+i*(b+1)) = true)
    (sign : 0 ≤ poly (2^(b+1)) (2^((b+1)*R)) rows)
    (test : (poly (2^(b+1)) (2^((b+1)*R)) rows).toNat &&& mask = 0) :
    ∀ r ∈ rows, ∀ a ∈ r, 0 ≤ a := by
  have h := lemma13 b rows.flatten _ mask (by
    rw [flatten _ R rows width, ← pow_mul, Int.toNat_of_nonneg sign]) (by
    intro a ha
    obtain ⟨r, hr, har⟩ := List.mem_flatten.mp ha
    exact bound r hr a har) covers test
  exact fun r hr a ha => h a (List.mem_flatten.mpr ⟨r, hr, ha⟩)

end Chord.Packing
