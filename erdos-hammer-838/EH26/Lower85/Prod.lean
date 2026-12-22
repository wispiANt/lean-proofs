module

/-! Finite products and sums over 0,...,n-1 of natural numbers. -/

@[expose] public section
namespace Count

def pr : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n+1, f => pr n f * f n

def su : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => su n f + f n

theorem pr_congr {f g : Nat → Nat} : ∀ n, (∀ i < n, f i = g i) → pr n f = pr n g
  | 0, _ => rfl
  | n+1, h => by rw [pr, pr, pr_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem pr_le {f g : Nat → Nat} : ∀ n, (∀ i < n, f i ≤ g i) → pr n f ≤ pr n g
  | 0, _ => Nat.le_refl _
  | n+1, h => Nat.mul_le_mul (pr_le n (fun i hi => h i (by omega))) (h n (by omega))

theorem pr_pos {f : Nat → Nat} : ∀ n, (∀ i < n, 0 < f i) → 0 < pr n f
  | 0, _ => Nat.one_pos
  | n+1, h => Nat.mul_pos (pr_pos n (fun i hi => h i (by omega))) (h n (by omega))

theorem pr_mul (f g : Nat → Nat) : ∀ n, pr n (fun i => f i * g i) = pr n f * pr n g
  | 0 => rfl
  | n+1 => by simp only [pr, pr_mul f g n]; ac_rfl

theorem pr_const (a : Nat) : ∀ n, pr n (fun _ => a) = a^n
  | 0 => rfl
  | n+1 => by rw [pr, pr_const a n, Nat.pow_succ]

theorem pr_append (f : Nat → Nat) (m : Nat) : ∀ n, pr (m+n) f = pr m f * pr n (fun i => f (m+i))
  | 0 => by simp [pr]
  | n+1 => by rw [← Nat.add_assoc, pr, pr_append f m n, pr, Nat.mul_assoc]

theorem pr_shift (f : Nat → Nat) (n : Nat) : pr (n+1) f = f 0 * pr n (fun i => f (i+1)) := by
  rw [Nat.add_comm, pr_append]
  congr 1
  · simp [pr]
  · exact pr_congr n (fun i _ => by rw [Nat.add_comm])

theorem pr_blocks (f : Nat → Nat) (r : Nat) :
    ∀ q, pr (q*r) f = pr q (fun k => pr r (fun s => f (k*r+s)))
  | 0 => by simp [pr]
  | q+1 => by rw [Nat.succ_mul, pr_append, pr_blocks f r q, pr]

theorem pr_comm (f : Nat → Nat → Nat) (m : Nat) :
    ∀ n, pr n (fun i => pr m (f i)) = pr m (fun j => pr n (fun i => f i j))
  | 0 => by rw [pr]; symm; simp only [pr]; rw [pr_const, Nat.one_pow]
  | n+1 => by simp only [pr]; rw [pr_comm f m n, pr_mul]

theorem pr_two (f : Nat → Nat) : ∀ n, pr n (fun i => 2^(f i)) = 2^(su n f)
  | 0 => rfl
  | n+1 => by rw [pr, pr_two f n, su, Nat.pow_add]

theorem su_congr {f g : Nat → Nat} : ∀ n, (∀ i < n, f i = g i) → su n f = su n g
  | 0, _ => rfl
  | n+1, h => by rw [su, su, su_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem su_add (f g : Nat → Nat) : ∀ n, su n (fun i => f i + g i) = su n f + su n g
  | 0 => rfl
  | n+1 => by simp only [su, su_add f g n]; omega

theorem su_const (a : Nat) : ∀ n, su n (fun _ => a) = n*a
  | 0 => by simp [su]
  | n+1 => by rw [su, su_const a n, Nat.succ_mul]

theorem su_mul (a : Nat) (f : Nat → Nat) : ∀ n, su n (fun i => a * f i) = a * su n f
  | 0 => by simp [su]
  | n+1 => by simp only [su, su_mul a f n, Nat.mul_add]

theorem su_append (f : Nat → Nat) (m : Nat) : ∀ n, su (m+n) f = su m f + su n (fun i => f (m+i))
  | 0 => by simp [su]
  | n+1 => by rw [← Nat.add_assoc, su, su_append f m n, su, Nat.add_assoc]

theorem su_blocks (f : Nat → Nat) (r : Nat) :
    ∀ q, su (q*r) f = su q (fun k => su r (fun s => f (k*r+s)))
  | 0 => by simp [su]
  | q+1 => by rw [Nat.succ_mul, su_append, su_blocks f r q, su]

theorem su_comm (f : Nat → Nat → Nat) (m : Nat) :
    ∀ n, su n (fun i => su m (f i)) = su m (fun j => su n (fun i => f i j))
  | 0 => by rw [su]; symm; simp only [su]; rw [su_const, Nat.mul_zero]
  | n+1 => by simp only [su]; rw [su_comm f m n, su_add]

/-- If a^q ≤ b^(q+c) for all q then a ≤ b. -/
theorem pow_limit {a b c : Nat} (hb : 0 < b) (h : ∀ q, a^q ≤ b^(q+c)) : a ≤ b := by
  apply Classical.byContradiction
  intro no
  have grow : ∀ q, b^q * (b+q) ≤ (b+1)^q * b := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e := Nat.mul_le_mul_right (b+1) ih
      have f : b * (b+(q+1)) ≤ (b+q) * (b+1) := by
        have := Nat.zero_le (q*1)
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        rw [Nat.mul_comm q b]; omega
      have g := Nat.mul_le_mul_left (b^q) f
      calc b^(q+1) * (b+(q+1)) = b^q * (b*(b+(q+1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ b^q * ((b+q)*(b+1)) := g
        _ = b^q * (b+q) * (b+1) := by rw [Nat.mul_assoc]
        _ ≤ (b+1)^q * b * (b+1) := e
        _ = (b+1)^(q+1) * b := by rw [Nat.pow_succ]; ac_rfl
  have k := fun q => Nat.le_trans (grow q) (Nat.mul_le_mul_right b
    (Nat.le_trans (Nat.pow_le_pow_left (by omega : b+1 ≤ a) q) (h q)))
  have l := k (b^c*b)
  rw [Nat.pow_add, Nat.mul_assoc] at l
  have := Nat.le_of_mul_le_mul_left l (Nat.pow_pos hb)
  omega

end Count
