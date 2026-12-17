module

public import KneserGrundy.Bounds

@[expose] public section

namespace KneserGrundy.Finite

theorem below_ext {m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i = g i) :
    below f m = below g m :=
  Nat.le_antisymm (below_le fun i hi => (h i hi).le) (below_le fun i hi => (h i hi).ge)

theorem below_split (f : Nat → Nat) (m : Nat) :
    below f (m+1) = f 0 + below (fun i => f (i+1)) m := by
  induction m with
  | zero => simp [below]
  | succ m ih => rw [below, ih, below, Nat.add_assoc]

theorem below_add (f g : Nat → Nat) (m : Nat) :
    below (fun i => f i + g i) m = below f m + below g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [below, ih]; omega

theorem below_zero (m : Nat) : below (fun _ => 0) m = 0 := by
  induction m <;> simp [below, *]

/-- Number of terms in the prefix with maximum at most r+t. -/
def mass (n r k t : Nat) := below (fun i => hist n r k (r+i)) (t+1)

theorem mass_zero (n r t : Nat) : mass n r 0 t = 0 := by
  unfold mass
  conv =>
    rhs
    rw [← below_zero (t+1)]
  apply below_ext
  intro i _
  cases r <;> cases n <;> simp [hist, Nat.succ_add]

theorem mass_sat {n r k t : Nat} (hk : n.choose r ≤ k) (ht : r+t ≤ n) :
    mass n r k t = (r+t).choose r := by
  unfold mass
  cases r with
  | zero =>
    rw [below_split]
    simp [hist, below_zero, min_eq_left (show 1 ≤ k by simpa using hk)]
  | succ r =>
    induction t with
    | zero =>
      simp only [below, Nat.zero_add, Nat.add_zero]
      rw [hist_saturated hk (by omega), Nat.choose_self, Nat.choose_self]
    | succ t ih =>
      rw [below, ih (by omega), Nat.add_succ (r+1) t, hist_saturated hk (by omega),
        Nat.choose_succ_succ' (r+1+t) r, Nat.add_comm]

theorem hist_small {j r : Nat} (hj : j < r) (n k : Nat) : hist n r k j = 0 := by
  induction n generalizing r j k with
  | zero => cases r <;> first | omega | simp [hist]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases j with
      | zero => simp [hist]
      | succ j => rw [hist, ih (show j < r by omega), ih (show j < r+1 by omega)]; simp

theorem mass_step (n r k t : Nat) :
    mass (n+1) (r+1) k (t+1) =
    mass n r (min k (n.choose r)) (t+1) + mass n (r+1) (k - n.choose r) t := by
  by_cases hk : k = 0
  · simp [hk, mass_zero]
  unfold mass
  simp only [Nat.succ_add, hist, ite_eq_right hk]
  rw [below_add, below_split (fun i => hist n (r+1) (k - n.choose r) (r+i))]
  simp [hist_small (show r < r+1 by omega)]
  rfl

def fastMass : Nat → Nat → Nat → Nat → Nat
  | _, 0, k, _ => min 1 k
  | 0, _+1, _, _ => 0
  | n+1, r+1, k, t =>
    if k ≤ Nat.fast_choose n r then fastMass n r k t
    else Nat.fast_choose (r+t) r +
      if t = 0 then 0 else fastMass n (r+1) (k-Nat.fast_choose n r) (t-1)

theorem fastMass_eq {n r t : Nat} (ht : r+t ≤ n) (k : Nat) :
    fastMass n r k t = mass n r k t := by
  induction n generalizing r k t with
  | zero =>
    have : r = 0 := by omega
    subst r
    simp [mass, below_split, fastMass, hist, below_zero]
  | succ n ih =>
    cases r with
    | zero => simp [mass, below_split, fastMass, hist, below_zero]
    | succ r =>
      rw [fastMass, ← Nat.choose_eq_fast_choose]
      cases t with
      | zero =>
        simp only [mass, below, Nat.add_zero, Nat.zero_add, hist, hist_small (show r < r+1 by omega)]
        split
        next h =>
          rw [ih (by omega), min_eq_left h]
          split
          next hz => rw [hz, mass_zero]
          simp [mass, below]
        next h =>
          rw [min_eq_right (by omega), ite_eq_right (show k ≠ 0 by omega)]
          have hh := mass_sat (n := n) (r := r) (t := 0) le_rfl (by omega)
          simpa [mass, below] using hh.symm
      | succ t =>
        rw [mass_step]
        split
        next h => simp [min_eq_left h, Nat.sub_eq_zero_of_le h, mass_zero, ih (show r+(t+1) ≤ n by omega)]
        next h =>
          rw [min_eq_right (by omega), mass_sat le_rfl (by omega)]
          simp [ih (show r+1+t ≤ n by omega)]

theorem below_short {a b : Nat} {f g : Nat → Nat} (hab : a ≤ b)
    (h : ∀ i < a, f i ≤ g i) : below f a ≤ below g b := by
  apply Nat.le_trans (below_le h)
  induction b, hab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => rw [below]; omega

theorem below_mul (f : Nat → Nat) (a m : Nat) :
    below f m * a = below (fun i => f i * a) m := by
  induction m <;> simp [below, Nat.add_mul, *]

/-- Restrict the triangular sum to i ≤ s and j ≤ t, and use the smallest
weight in this rectangle. -/
def rectangle (l m r k s t : Nat) :=
  fastMass (m-1) r k s * (fastMass (m-1) r k t * Nat.fast_choose (l-1-2*r-s-t) (l-3*r))

theorem rectangle_le {l m n r s t : Nat} (hr : 3*r ≤ l) (hl : l ≤ n) (hm : n ≤ m)
    (hst : s+t < r) (k : Nat) : rectangle l m r k s t ≤ B n r k k := by
  unfold rectangle
  rw [fastMass_eq (by omega), fastMass_eq (by omega), ← Nat.choose_eq_fast_choose]
  unfold mass
  rw [below_mul, below_mul (fun i => hist (m-1) r k (r+i)) _ (t+1)]
  apply below_short (by omega)
  intro i hi
  apply Nat.mul_le_mul (hist_antitone (by omega) (by omega) _ _)
  apply below_short (by omega)
  intro j hj
  apply Nat.mul_le_mul (hist_antitone (by omega) (by omega) _ _)
  apply Nat.le_trans (Nat.choose_le_choose (l-3*r)
    (show l-1-2*r-s-t ≤ l-1-2*r-i-j by omega))
  rw [Nat.choose_symm_of_eq_add (a := l-3*r) (b := r-1-i-j) (by omega),
    Nat.choose_symm_of_eq_add (a := n-3*r) (b := r-1-i-j) (by omega)]
  exact Nat.choose_le_choose _ (by omega)

def rectCover (l m r hi : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | a, [] => decide (hi < a)
  | a, (b,s,t) :: bs =>
    decide (s+t < r ∧ 2*b ≤ rectangle l m r a s t) && rectCover l m r hi (b+1) bs

theorem rectCover_sound {l m n r hi a k : Nat} {bs : List (Nat × Nat × Nat)}
    (hr : 3*r ≤ l) (hl : l ≤ n) (hm : n ≤ m)
    (h : rectCover l m r hi a bs = true) (ha : a ≤ k) (hu : k ≤ hi) :
    2*k ≤ B n r k k := by
  induction bs generalizing a with
  | nil => simp [rectCover] at h; omega
  | cons z bs ih =>
    obtain ⟨b,s,t⟩ := z
    simp only [rectCover, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hkb : k ≤ b
    · exact Nat.le_trans (Nat.le_trans (by omega) h.1.2)
        (Nat.le_trans (rectangle_le hr hl hm h.1.1 a) (B_mono ha ha))
    exact ih h.2 (by omega)

theorem rectInterval {l m n r u hi : Nat} {bs : List (Nat × Nat × Nat)}
    (hr : 3*r ≤ l) (hu : 3 ≤ u) (hu' : u ≤ r) (hu'' : r ≤ u+2)
    (hb : budget l r u hi = true) (hc : rectCover l m r hi 2 bs = true)
    (hl : l ≤ n) (hm : n ≤ m) : Balanced n r := by
  exact budget_sound hr hu hu' hu'' hb hl (rectCover_sound hr hl hm hc)

end KneserGrundy.Finite
