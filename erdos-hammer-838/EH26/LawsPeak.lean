module

public import EH26.LawsPrices

/-! A single band, chosen on the ordinary trajectory, pays for every
individual dense overshoot. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d : Nat}

theorem least (is : List Nat) (f : Nat → Rat) (h : 0 < is.length) :
    ∃ i ∈ is, ∀ j ∈ is, f i ≤ f j := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    by_cases p : 0 < is.length
    · obtain ⟨j,hj,u⟩ := ih p
      by_cases a : f i ≤ f j
      · refine ⟨i,List.mem_cons_self,?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl|m
        · exact Rat.le_refl
        · exact Rat.le_trans a (u t m)
      refine ⟨j,List.mem_cons_of_mem _ hj,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|m
      · exact Rat.le_of_lt (Rat.not_le.mp a)
      · exact u t m
    · rw [List.length_eq_zero_iff.mp (by omega : is.length = 0)]
      exact ⟨i,List.mem_cons_self,by simp [Rat.le_refl]⟩

theorem below {is : List Nat} {f : Nat → Rat} (rng : ∀ i ∈ is, 0 < f i ∧ f i ≤ 1)
    {j : Nat} (hj : j ∈ is) : prod is f ≤ f j := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨pi,ui⟩ := rng i List.mem_cons_self
    have t := fun a ha => rng a (List.mem_cons_of_mem i ha)
    obtain ⟨p,u⟩ := prod_range is f t
    rw [prod]
    rcases List.mem_cons.mp hj with rfl|m
    · simpa using Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt pi)
    · exact Rat.le_trans (by simpa using Rat.mul_le_mul_of_nonneg_right ui (Rat.le_of_lt p)) (ih t m)

namespace Source
variable (s : Source X k d) (w : s.Sample) {D : Nat → X → Rat}

noncomputable def peak (D : Nat → X → Rat) (x : X) :=
  least (List.range s.F.q) (fun j => s.bandPrice D j x)
    (by rw [List.length_range]; exact s.F.many) |>.choose

theorem peak_spec (D : Nat → X → Rat) (x : X) :
    s.peak D x < s.F.q ∧ ∀ j < s.F.q, s.bandPrice D (s.peak D x) x ≤ s.bandPrice D j x := by
  have e := (least (List.range s.F.q) (fun j => s.bandPrice D j x)
    (by rw [List.length_range]; exact s.F.many)).choose_spec
  exact ⟨List.mem_range.mp e.1,fun j hj => e.2 j (List.mem_range.mpr hj)⟩

theorem band_range (c : s.Calibrated D) {x : Path X} (hx : x ∈ w.xs) (j : Nat) :
    0 < s.bandPrice D j x.1 ∧ s.bandPrice D j x.1 ≤ 1 := by
  apply prod_range
  intro i hi
  split
  · exact s.range w c hi hx
  · exact ⟨by decide,Rat.le_refl⟩

theorem peak_le (c : s.Calibrated D) {x : Path X} (hx : x ∈ w.xs) {i : Nat} (hi : i ∈ s.times) :
    s.bandPrice D (s.peak D x.1) x.1 ≤ D i x.1 := by
  refine Rat.le_trans ((s.peak_spec D x.1).2 (s.band i) (s.valid _ hi)) ?_
  have t := below (f:=fun j => if s.band j = s.band i then D j x.1 else 1)
    (fun j hj => by split; exact s.range w c hj hx; exact ⟨by decide,Rat.le_refl⟩) hi
  simpa only [if_true] using! t

end Source
end EH26.Laws
