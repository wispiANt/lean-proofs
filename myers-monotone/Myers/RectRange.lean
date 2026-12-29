module

public import Myers.RectRegion

@[expose] public section

namespace Myers.Rect

def N0 (s : ℕ) : ℕ := match s with
  | 3 => 96
  | 4 => 64
  | 5 => 80
  | 6 => 96
  | 7 => 112
  | _ => 12*s

def FiniteRange (o : Bool) (s h : ℕ) : Prop :=
  (s=2 ∧ (if o then 13 ≤ h ∧ h ≤ 197 else 5 ≤ h ∧ h ≤ 93)) ∨
  (3 ≤ s ∧ s ≤ 28 ∧ 2 ≤ h ∧ h < N0 s - s) ∨
  (29 ≤ s ∧ s ≤ 383 ∧ 1 ≤ h/2 ∧ s*(h/2) < 23*(s+h/2) ∧ s < 16*(h/2))

def lo (o : Bool) (s : ℕ) : ℕ :=
  if s = 2 then (if o then 13 else 5) else if s ≤ 28 then 2 else 2*(s/16+1)

def hi (o : Bool) (s : ℕ) : ℕ :=
  if s = 2 then (if o then 198 else 94) else if s ≤ 28 then N0 s - s
  else 2*((23*s-1)/(s-23)+1)

theorem window {o : Bool} {s h : ℕ} (hr : FiniteRange o s h) :
    2 ≤ s ∧ s < 384 ∧ lo o s ≤ h ∧ h < hi o s := by
  rcases hr with ⟨rfl,hh⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩
  · cases o <;> simp [lo,hi] at * <;> omega
  · simp [lo,hi,show s≠2 by omega,h2]; omega
  · have hi' : h/2 ≤ (23*s-1)/(s-23) := by
      rw [Nat.le_div_iff_mul_le (by omega),mul_comm,Nat.sub_mul]
      rw [Nat.mul_add] at h4
      omega
    simp [lo,hi,show s≠2 by omega,show ¬ s≤28 by omega]
    omega

end Myers.Rect
