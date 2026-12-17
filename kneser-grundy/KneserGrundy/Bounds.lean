module

public import KneserGrundy.Finite

@[expose] public section

namespace KneserGrundy.Finite

theorem hist_saturated {n r k j : Nat} (hk : n.choose (r+1) ≤ k)
    (hj : j+1 ≤ n) : hist n (r+1) k (j+1) = j.choose r := by
  induction n generalizing r k j with
  | zero => omega
  | succ n ih =>
    rw [Nat.choose_succ_succ'] at hk
    rw [hist]
    split
    · have hz : n.choose r = 0 := by omega
      have h := Nat.choose_le_choose r (show j ≤ n by omega)
      omega
    rw [min_eq_right (by omega)]
    cases j with
    | zero =>
      cases n <;> cases r <;> simp [hist]
    | succ j =>
      rw [ih (by omega) (by omega)]
      cases r with
      | zero => simp [hist]
      | succ r =>
        rw [ih le_rfl (by omega), Nat.choose_succ_succ']

/-- One recursive call per point. A full prefix through the next point
contributes the entire corresponding binomial coefficient. -/
def fastHist : Nat → Nat → Nat → Nat → Nat
  | _, 0, k, j => if j = 0 then min 1 k else 0
  | 0, _+1, _, _ => 0
  | _+1, _+1, _, 0 => 0
  | n+1, r+1, k, j+1 =>
    if k = 0 then 0
    else if k ≤ Nat.fast_choose n r then fastHist n r k j
    else (if r = 0 then (if j = 0 then 1 else 0)
          else if j = 0 then 0 else Nat.fast_choose (j-1) (r-1)) +
         fastHist n (r+1) (k - Nat.fast_choose n r) j

theorem fastHist_eq {n j : Nat} (hj : j ≤ n) (r k : Nat) :
    fastHist n r k j = hist n r k j := by
  induction n generalizing r k j with
  | zero =>
    cases r <;> simp [fastHist, hist]
  | succ n ih =>
    cases r with
    | zero => simp [fastHist, hist]
    | succ r =>
      cases j with
      | zero => simp [fastHist, hist]
      | succ j =>
        rw [fastHist, hist, ← Nat.choose_eq_fast_choose]
        split
        · rfl
        split
        next h =>
          rw [min_eq_left h, Nat.sub_eq_zero_of_le h, ih (by omega)]
          have hz : hist n (r+1) 0 j = 0 := by
            cases n <;> cases j <;> simp [hist]
          rw [hz, Nat.add_zero]
        next h =>
          rw [min_eq_right (by omega), ih (by omega)]
          congr 1
          cases r with
          | zero => simp [hist]
          | succ r =>
            cases j with
            | zero => cases n <;> simp [hist]
            | succ j =>
              rw [hist_saturated le_rfl (by omega)]
              simp

theorem hist_cap {n j : Nat} (hj : j ≤ n) (r k : Nat) :
    hist n r (min k (n.choose r)) j = hist n r k j := by
  by_cases hk : k ≤ n.choose r
  · rw [min_eq_left hk]
  rw [min_eq_right (Nat.le_of_not_ge hk)]
  cases r with
  | zero =>
    simp only [hist, Nat.choose_zero_right] at *
    rw [min_eq_left (show 1 ≤ k by omega), min_self]
  | succ r =>
    cases j with
    | zero => cases n <;> simp [hist]
    | succ j => rw [hist_saturated le_rfl hj, hist_saturated (by omega) hj]

/-- Enlarging the alphabet can only push a given set later in lex order. -/
theorem hist_antitone {n m j : Nat} (hj : j ≤ n) (hn : n ≤ m) (r k : Nat) :
    hist m r k j ≤ hist n r k j := by
  induction n generalizing m r j k with
  | zero =>
    have : j = 0 := by omega
    subst j
    cases r <;> cases m <;> simp [hist]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases r with
      | zero => simp [hist]
      | succ r =>
        cases j with
        | zero => simp [hist]
        | succ j =>
          have h : j ≤ n := by omega
          have h' : n ≤ m := by omega
          rw [hist, hist, hist_cap (Nat.le_trans h h'), hist_cap h]
          split
          · exact Nat.le_refl _
          apply Nat.add_le_add (ih h h' _ _)
          exact Nat.le_trans (ih h h' _ _) (hist_mono _ _ _
            (Nat.sub_le_sub_left (Nat.choose_le_choose r h') _))

theorem below_le {m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i ≤ g i) :
    below f m ≤ below g m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

/-- For an interval [l,m] of alphabet parameters, take the histogram at m
and the binomial weight at l. -/
def lowerB (l m r k : Nat) :=
  below (fun i => fastHist (m-1) r k (r+i) *
    below (fun j => fastHist (m-1) r k (r+j) *
      Nat.fast_choose (l-1-2*r-i-j) (l-3*r)) (r-i)) r

theorem lowerB_le {l m n r : Nat} (hr : 3*r ≤ l) (hl : l ≤ n) (hm : n ≤ m)
    (k : Nat) : lowerB l m r k ≤ B n r k k := by
  have hh : ∀ i < r, fastHist (m-1) r k (r+i) ≤ hist (n-1) r k (r+i) := by
    intro i hi
    rw [fastHist_eq (by omega)]
    exact hist_antitone (by omega) (by omega) _ _
  apply below_le
  intro i hi
  apply Nat.mul_le_mul (hh i hi)
  apply below_le
  intro j hj
  apply Nat.mul_le_mul (hh j (by omega))
  rw [← Nat.choose_eq_fast_choose,
    Nat.choose_symm_of_eq_add (a := l-3*r) (b := r-1-i-j) (by omega),
    Nat.choose_symm_of_eq_add (a := n-3*r) (b := r-1-i-j) (by omega)]
  exact Nat.choose_le_choose _ (by omega)

/-- Each head is the inclusive upper endpoint of one interval. -/
def covers (l m r hi : Nat) : Nat → List Nat → Bool
  | a, [] => decide (hi < a)
  | a, b :: bs => decide (2*b ≤ lowerB l m r a) && covers l m r hi (b+1) bs

theorem covers_sound {l m n r hi a k : Nat} {bs : List Nat} (hr : 3*r ≤ l)
    (hl : l ≤ n) (hm : n ≤ m)
    (h : covers l m r hi a bs = true) (ha : a ≤ k) (hu : k ≤ hi) :
    2*k ≤ B n r k k := by
  induction bs generalizing a with
  | nil => simp [covers] at h; omega
  | cons b bs ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hkb : k ≤ b
    · exact Nat.le_trans (Nat.le_trans (by omega) h.1)
        (Nat.le_trans (lowerB_le hr hl hm a) (B_mono ha ha))
    exact ih h.2 (by omega)

/-- Numeric hypotheses of the diversity lemma and the balanced-cut estimate
on the whole range allowed by that lemma and the skew-pair bound. -/
def Balanced (n r : Nat) : Prop :=
  ∃ u, 3 ≤ u ∧ u ≤ r ∧
    (r+r).choose r + (n-u-1).choose (n-r-1) ≤ (n-u-1).choose (r-1) ∧
    ∀ k : Nat, 2 ≤ k → 2*k ≤ (r+r).choose r + (n-u-1).choose (n-r-1) →
      2*k ≤ B n r k k

def budget (l r u hi : Nat) : Bool :=
  let total := Nat.fast_choose (r+r) r + Nat.fast_choose (l-u-1) (r-u)
  decide (total ≤ Nat.fast_choose (l-u-1) (r-1) ∧ total / 2 ≤ hi)

theorem budget_sound {l n r u hi : Nat}
    (hr : 3*r ≤ l) (hu : 3 ≤ u) (hu' : u ≤ r) (hu'' : r ≤ u+2)
    (hb : budget l r u hi = true) (hl : l ≤ n)
    (hc : ∀ {k}, 2 ≤ k → k ≤ hi → 2*k ≤ B n r k k) : Balanced n r := by
  simp only [budget, ← Nat.choose_eq_fast_choose, decide_eq_true_eq] at hb
  let v := min r (n-l+u)
  have h1 : l-u-1 ≤ n-v-1 := by unfold v; omega
  have h2 : (n-v-1).choose (n-r-1) ≤ (l-u-1).choose (r-u) := by
    by_cases hv : v = r
    · rw [hv, Nat.choose_self]
      exact Nat.choose_pos (by omega)
    have he : n-v-1 = l-u-1 := by unfold v at *; omega
    rw [he, Nat.choose_symm_of_eq_add (a := n-r-1) (b := r-v) (by omega)]
    have hle : r-v ≤ r-u := Nat.sub_le_sub_left (show u ≤ v by unfold v; omega) _
    have : r-v = 0 ∨ r-v = r-u ∨ (r-v = 1 ∧ r-u = 2) := by omega
    rcases this with h|h|⟨h,h'⟩
    · rw [h, Nat.choose_zero_right]; exact Nat.choose_pos (by omega)
    · rw [h]
    · rw [h, h']
      exact Nat.choose_le_succ_of_lt_half_left (by omega)
  refine ⟨v, by unfold v; omega, by unfold v; omega, ?_, ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left h2 _)
      (Nat.le_trans hb.1 (Nat.choose_le_choose _ h1))
  · intro k hk hk'
    exact hc hk (by omega)

theorem interval {l m n r u hi : Nat} {bs : List Nat}
    (hr : 3*r ≤ l) (hu : 3 ≤ u) (hu' : u ≤ r) (hu'' : r ≤ u+2)
    (hb : budget l r u hi = true) (hc : covers l m r hi 2 bs = true)
    (hl : l ≤ n) (hm : n ≤ m) : Balanced n r := by
  exact budget_sound hr hu hu' hu'' hb hl (covers_sound hr hl hm hc)

end KneserGrundy.Finite
