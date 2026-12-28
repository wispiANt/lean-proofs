module

public import Joined.TriplePartitionScore

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def tripleExtend {α β : Type*} (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool)
    (i : ℤ) (X : Finset α) (U : Finset β) :=
  if i ≤ l then true else if i ≤ h then f i X U else false

theorem triple_extend_test {α β : Type*} (A : Finset α) (B : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (f : ℤ → Finset α → Finset β → Bool)
    (hf : TrialRankTest l h A B f) (c : α → ℝ) (d : β → ℝ) (P e : ℝ)
    (he : TripleResidualFloor A B l h f c d P e) :
    TrialRankTest (l+l) (h+h) A B (tripleExtend l h f) ∧
    TripleResidualFloor A B l (h+h) (tripleExtend l h f) c d P e := by
  constructor
  · constructor
    · intro X U _ _
      simp [tripleExtend,show l+l ≤ l by omega]
    intro i _ j _ hij X Y U V hxy huv hx hy hu hv hp
    unfold tripleExtend at hp ⊢
    by_cases hi : i ≤ l
    · simp [hi]
    by_cases hj : j ≤ h
    · simp only [hi,show ¬j ≤ l by omega,show i ≤ h by omega,hj,↓reduceIte] at hp ⊢
      exact hf.2 i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega)) hij X Y U V hxy huv hx hy hu hv hp
    · simp [hj,show ¬j ≤ l by omega] at hp
  · intro i hi X U hx hu hp
    rw [mem_Ioc] at hi
    by_cases hh' : i ≤ h
    · exact he i (mem_Ioc.mpr ⟨hi.1,hh'⟩) X U hx hu (by simpa [tripleExtend,hi.1.not_ge,hh'] using hp)
    · simp [tripleExtend,hi.1.not_ge,hh'] at hp

end Window.Pairs
