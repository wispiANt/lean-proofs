module

public import Myers.RectRange
public import Myers.ScalarInitial
public import Myers.ScalarFinite
public import Myers.Assembly

@[expose] public section

/-! Coverage of the parameter ranges. The two arithmetic boundaries are strict
on the finite side, including both possible values of h with floor h/2=m. -/
namespace Myers.K7
open Rect

def cutoff (o : Bool) (s : ℕ) := if s = 2 then (if o then 200 else 96) else N0 s

def Dense : Prop := ∀ (o : Bool) (s h : ℕ), 29 ≤ s → 1 ≤ h/2 →
  23*(s+h/2) ≤ s*(h/2) → Bounded o s h

def Sparse : Prop := ∀ (o : Bool) (s h : ℕ), 29 ≤ s → 1 ≤ h/2 →
  16*(h/2) ≤ s → Bounded o s h

def Asymptotic : Prop := ∀ (o : Bool) (s h : ℕ), 2 ≤ s → s ≤ 28 →
  cutoff o s - s ≤ h → Bounded o s h

def Rectangles : Prop := ∀ (o : Bool) (s h : ℕ), FiniteRange o s h →
  Covered o s h (U o s h) (A o s h) (T s h)

theorem finite_cap {s m : ℕ} (h₁ : s*m < 23*(s+m)) (h₂ : s < 16*m) : s ≤ 383 := by
  by_contra! hs
  have hm : 25 ≤ m := by omega
  have hc := Nat.mul_le_mul_left s hm
  have he := Nat.mul_le_mul_right (m-25) (show 384 ≤ s by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at he
  rw [Nat.mul_add] at h₁
  omega

theorem ranges (d : Dense) (p : Sparse) (l : Asymptotic) (r : Rectangles)
    (o : Bool) (s h : ℕ) (hs : 2 ≤ s)
    (he : if o then ¬(s = 2 ∧ 1 ≤ h ∧ h ≤ 12) else ¬(s = 2 ∧ 2 ≤ h ∧ h ≤ 4)) :
    Scalar (F o s h) := by
  by_cases hh : h ≤ 1
  · interval_cases h
    · exact scalar_zero o s
    apply scalar_one o s hs
    rintro rfl
    simp at he
    omega
  have hm : 1 ≤ h/2 := by omega
  by_cases hbig : 29 ≤ s
  · by_cases hd : 23*(s+h/2) ≤ s*(h/2)
    · exact scalar o s h (d o s h hbig hm hd)
    by_cases hp : 16*(h/2) ≤ s
    · exact scalar o s h (p o s h hbig hm hp)
    exact covered_scalar o s h (by omega) (r o s h (.inr (.inr
      ⟨hbig,finite_cap (lt_of_not_ge hd) (lt_of_not_ge hp),hm,lt_of_not_ge hd,lt_of_not_ge hp⟩)))
  by_cases hl : cutoff o s - s ≤ h
  · exact scalar o s h (l o s h hs (by omega) hl)
  apply covered_scalar o s h (by omega)
  apply r
  by_cases hs' : s = 2
  · left
    subst s
    cases o <;> simp [cutoff] at * <;> omega
  simp [cutoff,hs'] at hl
  exact .inr (.inl ⟨by omega,by omega,by omega,by omega⟩)

theorem kernels (d : Dense) (p : Sparse) (l : Asymptotic) (r : Rectangles) :
    EvenKernels ∧ OddKernels :=
  ⟨fun s h => ranges d p l r false s h,fun s h => ranges d p l r true s h⟩

end Myers.K7
