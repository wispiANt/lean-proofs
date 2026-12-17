module

public import KneserGrundy.BoundsSmall
public import KneserGrundy.BoundsMedium
public import KneserGrundy.BoundsHigh
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

public section

namespace KneserGrundy.Finite

/-- Every point of the finite strip admits the balanced estimate, the
prime-power argument, or is one of the two exceptional cuts. -/
theorem grid {n r : Nat} (hr : 4 ≤ r) (hr' : r < 64) (hl : 3*r ≤ n) (hm : n ≤ 4*r+1) :
    Balanced n r ∨ (∃ p a : Nat, p.Prime ∧ r ≤ p^a ∧ p^a ∣ n-2*r) ∨
    (n = 16 ∧ r = 5) ∨ (n = 18 ∧ r = 6) := by
  interval_cases r
  · by_cases h : 14 ≤ n
    · exact .inl (balanced_row_4 h hm)
    have : n = 12 ∨ n = 13 := by omega
    rcases this with rfl|rfl
    · exact .inr (.inl ⟨2,2,by decide,by decide,by decide⟩)
    · exact .inr (.inl ⟨5,1,by decide,by decide,by decide⟩)
  · by_cases h : 17 ≤ n
    · exact .inl (balanced_row_5 h hm)
    have : n = 15 ∨ n = 16 := by omega
    rcases this with rfl|rfl
    · exact .inr (.inl ⟨5,1,by decide,by decide,by decide⟩)
    · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
  · by_cases h : 20 ≤ n
    · exact .inl (balanced_row_6 h hm)
    have : n = 18 ∨ n = 19 := by omega
    rcases this with rfl|rfl
    · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · exact .inr (.inl ⟨7,1,by decide,by decide,by decide⟩)
  · by_cases h : 22 ≤ n
    · exact .inl (balanced_row_7 h hm)
    have : n = 21 := by omega
    subst n
    exact .inr (.inl ⟨7,1,by decide,by decide,by decide⟩)
  · by_cases h : 25 ≤ n
    · exact .inl (balanced_row_8 h hm)
    have : n = 24 := by omega
    subst n
    exact .inr (.inl ⟨2,3,by decide,by decide,by decide⟩)
  · by_cases h : 28 ≤ n
    · exact .inl (balanced_row_9 h hm)
    have : n = 27 := by omega
    subst n
    exact .inr (.inl ⟨3,2,by decide,by decide,by decide⟩)
  · exact .inl (balanced_row_10 hl hm)
  · exact .inl (balanced_row_11 hl hm)
  · exact .inl (balanced_row_12 hl hm)
  · exact .inl (balanced_row_13 hl hm)
  · exact .inl (balanced_row_14 hl hm)
  · exact .inl (balanced_row_15 hl hm)
  · exact .inl (balanced_row_16 hl hm)
  · exact .inl (balanced_row_17 hl hm)
  · exact .inl (balanced_row_18 hl hm)
  · exact .inl (balanced_row_19 hl hm)
  · exact .inl (balanced_row_20 hl hm)
  · exact .inl (balanced_row_21 hl hm)
  · exact .inl (balanced_row_22 hl hm)
  · exact .inl (balanced_row_23 hl hm)
  · exact .inl (balanced_row_24 hl hm)
  · exact .inl (balanced_row_25 hl hm)
  · exact .inl (balanced_row_26 hl hm)
  · exact .inl (balanced_row_27 hl hm)
  · exact .inl (balanced_row_28 hl hm)
  · exact .inl (balanced_row_29 hl hm)
  · exact .inl (balanced_row_30 hl hm)
  · exact .inl (balanced_row_31 hl hm)
  · exact .inl (balanced_row_32 hl hm)
  · exact .inl (balanced_row_33 hl hm)
  · exact .inl (balanced_row_34 hl hm)
  · exact .inl (balanced_row_35 hl hm)
  · exact .inl (balanced_row_36 hl hm)
  · exact .inl (balanced_row_37 hl hm)
  · exact .inl (balanced_row_38 hl hm)
  · exact .inl (balanced_row_39 hl hm)
  · exact .inl (balanced_row_40 hl hm)
  · exact .inl (balanced_row_41 hl hm)
  · exact .inl (balanced_row_42 hl hm)
  · exact .inl (balanced_row_43 hl hm)
  · exact .inl (balanced_row_44 hl hm)
  · exact .inl (balanced_row_45 hl hm)
  · exact .inl (balanced_row_46 hl hm)
  · exact .inl (balanced_row_47 hl hm)
  · exact .inl (balanced_row_48 hl hm)
  · exact .inl (balanced_row_49 hl hm)
  · exact .inl (balanced_row_50 hl hm)
  · exact .inl (balanced_row_51 hl hm)
  · exact .inl (balanced_row_52 hl hm)
  · exact .inl (balanced_row_53 hl hm)
  · exact .inl (balanced_row_54 hl hm)
  · exact .inl (balanced_row_55 hl hm)
  · exact .inl (balanced_row_56 hl hm)
  · exact .inl (balanced_row_57 hl hm)
  · exact .inl (balanced_row_58 hl hm)
  · exact .inl (balanced_row_59 hl hm)
  · exact .inl (balanced_row_60 hl hm)
  · exact .inl (balanced_row_61 hl hm)
  · exact .inl (balanced_row_62 hl hm)
  · exact .inl (balanced_row_63 hl hm)

end KneserGrundy.Finite
