module
public import Multipartite.FourProjection
/-!
The nine possible entries in each of four positions give 6561 bit indices.
The four constants encode the indices whose corresponding digit is zero.
The proofs check only one period and one shift of each constant.
-/
@[expose] public section
namespace Gap.Four.Mask
open Project

def ix (w : Code) := w 0 + 9*w 1 + 81*w 2 + 729*w 3

def Valid (w : Code) := ∀ i, w i < 9

def base (i : Fin 4) : ℕ :=
  ![0x1008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201,
    0x1ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff000000000000000000ff8000000000000000007fc000000000000000003fe000000000000000001ff,
    0x1ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff,
    0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff] i

def letter (i : Fin 4) (j : ℕ) : ℕ :=
  if j < 9 then base i <<< (j * 9^i.val) else 0

def allow (star limit : ℕ) (w : Code) : ℕ :=
  let a := letter 0 (w 0)
  let b := letter 1 (w 1)
  let c := letter 2 (w 2)
  let d := letter 3 (w 3)
  let x := if w 0 < star then a else 0
  let y := if w 1 < star then b else 0
  let z := if w 2 < star then c else 0
  let t := if w 3 < star then d else 0
  let excluded := if limit = 1 then
      (x &&& y) ||| (z &&& t) ||| ((x ||| y) &&& (z ||| t))
    else if limit = 2 then
      ((x &&& y) &&& (z ||| t)) ||| ((z &&& t) &&& (x ||| y))
    else x &&& y &&& z &&& t
  (a ||| b ||| c ||| d) ^^^ excluded

theorem ix_lt {w : Code} (h : Valid w) : ix w < 6561 := by
  unfold ix
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

theorem ix_inj {u v : Code} (hu : Valid u) (hv : Valid v) (he : ix u = ix v) : u = v := by
  unfold ix at he
  have := hu 0
  have := hu 1
  have := hu 2
  have := hu 3
  have := hv 0
  have := hv 1
  have := hv 2
  have := hv 3
  funext i
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega

/-- One period and one shift suffice to certify each numerical constant. -/
theorem low : ∀ i : Fin 4, base i % 2 ^ (9 ^ i.val * 9) = 2 ^ (9 ^ i.val) - 1 := by
  decide +kernel

theorem shifted : ∀ i : Fin 4, base i >>> (9 ^ i.val * 9) =
    base i % 2 ^ (6561 - 9 ^ i.val * 9) := by
  decide +kernel

theorem base_spec (i : Fin 4) (n : ℕ) (h : n < 6561) :
    (base i).testBit n = decide (n % (9 ^ i.val * 9) < 9 ^ i.val) := by
  let p := 9 ^ i.val * 9
  have hp : 0 < p := by unfold p; positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p
    · have e := congrArg (fun a : ℕ => a.testBit n) (low i)
      rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
        decide_eq_true hn,Bool.true_and] at e
      rwa [Nat.mod_eq_of_lt hn]
    · have e := congrArg (fun a : ℕ => a.testBit (n-p)) (shifted i)
      have ht : n - p < 6561 - p := by omega
      rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,decide_eq_true ht,
        Bool.true_and,Nat.add_sub_of_le (show p ≤ n by omega)] at e
      rw [e,ih _ (by omega) (by omega),← Nat.mod_eq_sub_mod (show p ≤ n by omega)]

theorem letter_spec {w : Code} (hw : Valid w) (i : Fin 4) (j : ℕ) :
    (letter i j).testBit (ix w) = true ↔ w i = j := by
  unfold letter
  split
  next hj =>
    rw [Nat.testBit_shiftLeft,base_spec i _ (by have := ix_lt hw; omega)]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    have := hw 0
    have := hw 1
    have := hw 2
    have := hw 3
    unfold ix
    fin_cases i <;> norm_num <;> omega
  next hj =>
    have h := hw i
    simp [show w i ≠ j by omega]

def pass (l : ℕ) (a b c d x y z t : Bool) :=
  let excluded := if l = 1 then
      (x && y) || (z && t) || ((x || y) && (z || t))
    else if l = 2 then
      ((x && y) && (z || t)) || ((z && t) && (x || y))
    else x && y && z && t
  (a || b || c || d) ^^ excluded

theorem pass_spec (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 3) :
    ∀ a b c d x y z t : Bool, (x → a) → (y → b) → (z → c) → (t → d) →
    (pass l a b c d x y z t ↔
      ((a ∨ b ∨ c ∨ d) ∧
      (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) +
        (if t then 1 else 0) ≤ l)) := by
  rcases (show l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl <;> decide +kernel

theorem conditional_bit {p : Prop} [Decidable p] (a b i : ℕ) :
    (if p then a else b).testBit i = if p then a.testBit i else b.testBit i := by
  split <;> rfl

theorem possible {u v : Code} (hu : Valid u) (i : Fin 4) :
    (letter i (v i)).testBit (ix u) = decide (u i = v i) := by
  apply Bool.eq_iff_iff.mpr
  simp [letter_spec hu]

theorem certain {u v : Code} (hu : Valid u) (star : ℕ) (i : Fin 4) :
    (if v i < star then (letter i (v i)).testBit (ix u) else (0 : ℕ).testBit (ix u)) =
      decide (u i = v i ∧ u i < star) := by
  apply Bool.eq_iff_iff.mpr
  split <;> simp [letter_spec hu] <;> grind

theorem allow_spec {u v : Code} (hu : Valid u) (_hv : Valid v) (star l : ℕ)
    (hl : 1 ≤ l) (hl' : l ≤ 3) :
    (allow star l v).testBit (ix u) = true ↔ compatible star l (0,u) (1,v) = true := by
  let a (i : Fin 4) := decide (u i = v i)
  let x (i : Fin 4) := decide (u i = v i ∧ u i < star)
  have sub (i : Fin 4) : x i → a i := by simp [x,a]; grind
  have e : (allow star l v).testBit (ix u) =
      pass l (a 0) (a 1) (a 2) (a 3) (x 0) (x 1) (x 2) (x 3) := by
    unfold allow pass a x
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,conditional_bit]
    rw [certain hu star 0,certain hu star 1,certain hu star 2,certain hu star 3]
    simp only [possible hu]
  rw [e,pass_spec l hl hl' _ _ _ _ _ _ _ _ (sub 0) (sub 1) (sub 2) (sub 3)]
  unfold compatible
  rw [Finset.card_filter,Fin.sum_univ_four]
  simp [a,x,List.any_eq_true,Fin.exists_fin_succ]

end Gap.Four.Mask
