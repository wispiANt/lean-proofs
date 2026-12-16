module
public import FK.FiniteDefs
@[expose] public section
namespace FK.Finite
open Finset

def dig (w x i : ℕ) := x / 2^(w*i) % 2^w

theorem noCarry {w x y m : ℕ}
    (h : ∀ i < m, dig w x i + dig w y i < 2^w) :
    x % 2^(w*m) + y % 2^(w*m) < 2^(w*m) := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h m (by omega)
    unfold dig at b
    rw [Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mod_mul (x := y)]
    rw [show x % 2^(w*m) + 2^(w*m)*(x/2^(w*m)%2^w) +
      (y % 2^(w*m) + 2^(w*m)*(y/2^(w*m)%2^w)) =
      x % 2^(w*m) + y % 2^(w*m) + 2^(w*m)*(x/2^(w*m)%2^w + y/2^(w*m)%2^w) by ring]
    have := Nat.mul_le_mul_left (2^(w*m)) b
    rw [Nat.mul_succ] at this
    omega

theorem dig_add {w x y m : ℕ} (h : ∀ i ≤ m, dig w x i + dig w y i < 2^w) :
    dig w (x+y) m = dig w x m + dig w y m := by
  have h' := noCarry (m := m) fun i hi => h i hi.le
  have h'' := h m le_rfl
  unfold dig at *
  rw [Nat.add_div (by positivity), ite_eq_right (by omega), add_zero, Nat.add_mod, Nat.mod_eq_of_lt h'']

def tile (w b : ℕ) : ℕ → ℕ
  | 0 => b
  | d+1 =>
    let a := tile w b d
    a + a * 2^(w*2^d)

theorem tile_lt {w b : ℕ} (h : b < 2^w) (d : ℕ) : tile w b d < 2^(w*2^d) := by
  induction d with
  | zero => simpa [tile]
  | succ d ih =>
    rw [tile, pow_succ, ← mul_assoc, pow_mul _ _ 2, sq]
    have a := Nat.mul_le_mul_right (2^(w*2^d)) ih
    rw [Nat.succ_mul] at a
    omega

theorem dig_tile {w b : ℕ} (h : b < 2^w) {d i : ℕ} (hi : i < 2^d) :
    dig w (tile w b d) i = b := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [dig, this, tile, Nat.mod_eq_of_lt h]
  | succ d ih =>
    have a := tile_lt h d
    rw [tile]
    by_cases c : i < 2^d
    · have dvd : 2^(w*i) * 2^w ∣ 2^(w*2^d) := by
        rw [← pow_add, ← Nat.mul_succ]
        exact pow_dvd_pow _ (Nat.mul_le_mul_left _ c)
      rw [dig, ← Nat.mod_mul_right_div_self, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dvd _), add_zero, Nat.mod_mod]
      rw [Nat.mod_mul_right_div_self]
      exact ih c
    · let j := i - 2^d
      have ji : i = 2^d + j := by unfold j; omega
      rw [pow_succ] at hi
      rw [dig, ji, Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt a, zero_add]
      exact ih (i := j) (by omega)


theorem dig_and (w x y i : ℕ) :
    dig w (x &&& y) i = dig w x i &&& dig w y i := by
  unfold dig
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    ← Nat.and_two_pow_sub_one_eq_mod]
  ac_rfl

theorem dig_low (w x i : ℕ) :
    dig (w+w) x i &&& (2^w-1) = dig w x (2*i) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, dig, dig, pow_add, Nat.mod_mul_right_mod,
      ← two_mul, mul_comm 2 w, mul_assoc]

def foldBits (x : ℕ) (D : ℕ) : ℕ → ℕ
  | 0 => x
  | d+1 =>
    let a := foldBits x D d
    let w := 2^d
    let m := tile (w+w) (2^w-1) (D-d-1)
    (a &&& m) + ((a >>> w) &&& m)

def ones (x start len : ℕ) :=
  ∑ i ∈ range len, if x.testBit (start+i) then 1 else 0

theorem ones_le (x s m : ℕ) : ones x s m ≤ m := by
  unfold ones
  exact le_trans (sum_le_card_nsmul _ _ 1 (by intros; split <;> omega)) (by simp)

theorem foldBits_spec (x D d i : ℕ) (hi : 2^d * (i+1) ≤ 2^D) :
    dig (2^d) (foldBits x D d) i = ones x (2^d*i) (2^d) := by
  induction d generalizing i with
  | zero =>
    simp only [ones, pow_zero, one_mul, sum_range_one, add_zero]
    simp [dig, foldBits, Nat.testBit_eq_decide_div_mod_eq]
    split <;> omega
  | succ d ih =>
    let w := 2^d
    let a := foldBits x D d
    let m := tile (w+w) (2^w-1) (D-d-1)
    rw [pow_succ, mul_two] at hi
    have hw : 0 < w := by unfold w; positivity
    change (w+w)*(i+1) ≤ 2^D at hi
    have eq (j : ℕ) (hj : j ≤ i) :
        dig (w+w) (a &&& m) j + dig (w+w) ((a >>> w) &&& m) j =
        ones x ((w+w)*j) (w+w) := by
      have bound := (Nat.mul_le_mul_left (w+w) (Nat.succ_le_succ hj)).trans hi
      have hj' : j < 2^(D-d-1) := by
        have hd : d+1 ≤ D := by
          by_contra! hz
          have h := Nat.pow_le_pow_right (n := 2) (by decide) (show D ≤ d by omega)
          change 2^D ≤ w at h
          have := Nat.le_mul_of_pos_right (w+w) (Nat.succ_pos j)
          omega
        rw [show w+w = 2^(d+1) by simp [w, pow_succ, mul_two],
          show D = d+1+(D-d-1) by omega, pow_add 2 (d+1)] at bound
        exact Nat.le_of_mul_le_mul_left bound (by positivity)
      have hm : dig (w+w) m j = 2^w-1 := dig_tile (by exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))) hj'
      have hs : dig w (a >>> w) (2*j) = dig w a (2*j+1) := by
        rw [dig, dig, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add,
          Nat.shiftRight_eq_div_pow, Nat.mul_succ, add_comm w]
      rw [dig_and, dig_and, hm, dig_low, dig_low, hs]
      change dig w a (2*j) + dig w a (2*j+1) = _
      have ha (q : ℕ) (hq : w*(q+1) ≤ 2^D) : dig w a q = ones x (w*q) w := ih q hq
      rw [ha _ (by nlinarith), ha _ (by nlinarith), show w*(2*j) = (w+w)*j by ring,
        show w*(2*j+1) = (w+w)*j+w by ring]
      unfold ones
      rw [sum_range_add]
      simp [add_assoc]
    rw [foldBits, pow_succ, mul_two]
    exact (dig_add (fun j hj => (eq j hj).trans_lt ((ones_le ..).trans_lt Nat.lt_two_pow_self))).trans (eq i le_rfl)

def pop (x D : ℕ) := foldBits x D D % 2^(2^D)

theorem pop_spec (x D : ℕ) :
    pop x D = #{i ∈ range (2^D) | x.testBit i} := by
  simpa [dig, ones, pop] using foldBits_spec x D D 0 (by simp)

end FK.Finite
