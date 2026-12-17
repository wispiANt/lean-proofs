module

public import Bajnok

public section

open Finset
namespace Bajnok
variable {n m : ℕ} [NeZero n]

/-- Exact corrected minimum over m-element subsets of the cyclic group.
The first component of IsLeast gives attainment. -/
theorem restricted_minimum (lo : 3 ≤ m) (hi : m ≤ n) :
    IsLeast {r | ∃ A : Finset (ZMod n), A.card = m ∧ (wedge A A).card = r} (answer n m) :=
  restricted_minimum_of_nested (nested n) lo hi

theorem attained (lo : 3 ≤ m) (hi : m ≤ n) :
    ∃ A : Finset (ZMod n), A.card = m ∧ (wedge A A).card = answer n m :=
  (restricted_minimum lo hi).1


/-- Romman's example. The admissible divisor is 12. -/
lemma romman_values : ordinaryMin 444 19 = 36 ∧ answer 444 19 = 34 := by
  have h : ordinaryMin 444 19 = 36 := by
    apply le_antisymm
    · have h : 36 ∈ (Nat.divisors 444).image (cost 19) :=
        mem_image.mpr ⟨12,Nat.mem_divisors.mpr ⟨by decide,by decide⟩,by decide⟩
      exact min'_le _ _ h
    have mem : ordinaryMin 444 19 ∈ (Nat.divisors 444).image (cost 19) := min'_mem _ _
    obtain ⟨d,hd,eq⟩ := mem_image.mp mem
    rw [← eq]
    by_cases lt : d < 36
    · have small : ∀ e : Fin 36, e.val ∣ 444 → 36 ≤ cost 19 e.val := by decide
      exact small ⟨d,lt⟩ (Nat.dvd_of_mem_divisors hd)
    unfold cost
    rw [Nat.add_mul,one_mul]
    omega
  have eligible : Eligible 444 19 :=
    ⟨12,1,by decide,⟨6,rfl⟩,rfl,Or.inr ⟨1,by decide,by decide⟩⟩
  exact ⟨h,by rw [answer,h,ite_eq_left eligible]; decide⟩

theorem romman_minimum :
    IsLeast {r | ∃ A : Finset (ZMod 444), A.card = 19 ∧ (wedge A A).card = r} 34 := by
  rw [← romman_values.2]
  exact restricted_minimum (by decide) (by decide)
end Bajnok
#print axioms Bajnok.wang_diagonal
#print axioms Bajnok.restricted_minimum
#print axioms Bajnok.attained
#print axioms Bajnok.wang_proposition_2_1
#print axioms Bajnok.romman_minimum
