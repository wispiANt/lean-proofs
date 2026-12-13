module

public import SarvateZhang.NearMatchingOrbits
public import SarvateZhang.Alloc

@[expose] public section

namespace SarvateZhang

open Alloc
open scoped Classical

private def exceptionLabel : Fin 8 → ℤ := ![-3, 4, -2, 3, -4, -1, 1, 2]

private def exceptionMate : Fin 8 → Fin 8 := flipFin (by decide)

private theorem intCast_injective_close {n : ℕ} {a b : ℤ} (hclose : (b-a).natAbs < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hclose)
  omega

private theorem natAbs_lt_of_bounds {x : ℤ} {n : ℕ} (hl : -(n : ℤ) < x) (hu : x < n) :
    x.natAbs < n := by
  by_cases hx : 0 ≤ x
  · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hx hu
  · rw [← Int.natAbs_neg x]
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega : 0 ≤ -x) (by omega : -x < n)

/-- The exceptional pair switches have distinct oriented differences.
Their endpoint sums are odd and bounded by five. -/
theorem exists_nearMatchings_exception {u n : ℕ} (hu : 5 ≤ u) (hn : n = 9 * u - 1)
    (hodd : n % 2 = 1) :
    ∃ F : Fin (3 * u) → Equiv.Perm (ZMod n),
      (∀ i, Function.Involutive (F i)) ∧
      (∀ i x, F i x = x ↔ x = (i.val : ZMod n)) ∧
      (∀ i j x, F i x = F j x → i = j) ∧
      (∀ i x d, F i x ≠ x → d ∈ ({1, 2, 3} : Finset ℕ) →
        F i x - x ≠ (d : ZMod n) + d ∧ F i x - x ≠ -((d : ZMod n) + d)) := by
  classical
  let label (i : Fin 8) := (exceptionLabel i : ZMod n)
  have hdiffBound : ∀ i j : Fin 8, (exceptionLabel j - exceptionLabel i).natAbs ≤ 8 := by decide
  have hlabel0 : ∀ i : Fin 8, exceptionLabel i ≠ 0 := by decide
  have hlabelBound : ∀ i : Fin 8, (exceptionLabel i).natAbs ≤ 4 := by decide
  have hlabelInj : Function.Injective exceptionLabel := by
    intro i j h
    exact (show ∀ i j : Fin 8, exceptionLabel i = exceptionLabel j → i = j by decide) i j h
  have hlabel : Function.Injective label := by
    intro i j h
    exact hlabelInj (intCast_injective_close ((hdiffBound i j).trans_lt (by omega)) h)
  have hlabelNe (i : Fin 8) : label i ≠ 0 := by
    intro h
    have hv := intCast_injective_close (n := n) (a := exceptionLabel i) (b := 0)
      (by have := hlabelBound i; rw [zero_sub, Int.natAbs_neg]; omega) (by simpa [label] using h)
    exact hlabel0 i hv
  have hsign (i : Fin 8) : ∃ j : Fin 8, label j = -label i := by
    obtain ⟨j, hj⟩ := (show ∀ i : Fin 8, ∃ j : Fin 8, exceptionLabel j = -exceptionLabel i by decide) i
    exact ⟨j, by simp [label, hj]⟩
  have hinv : Function.Involutive exceptionMate := flipFin_flipFin _
  have hmate : ∀ i, exceptionMate i ≠ i := flipFin_ne _
  let base (x : ZMod n) := if h : x ∈ Set.range label then label (exceptionMate (Classical.choose h)) else -x
  have hbase (i : Fin 8) : base (label i) = label (exceptionMate i) := by
    have hi : label i ∈ Set.range label := ⟨i, rfl⟩
    have he : Classical.choose hi = i := hlabel (Classical.choose_spec hi)
    simp only [base, dif_pos hi, he]
  have hbaseOut {x : ZMod n} (hx : x ∉ Set.range label) : base x = -x := dite_eq_right hx
  have hrangeNeg {x : ZMod n} (hx : x ∉ Set.range label) : -x ∉ Set.range label := by
    rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hsign i
    exact hx ⟨j, by rw [hj, hi, neg_neg]⟩
  have hbI : Function.Involutive base := by
    intro x
    by_cases hx : x ∈ Set.range label
    · obtain ⟨i, rfl⟩ := hx
      rw [hbase, hbase, hinv]
    · rw [hbaseOut hx, hbaseOut (hrangeNeg hx), neg_neg]
  have dbl := (zmod_double_bijective (n := n) (by rw [Nat.odd_iff]; exact hodd)).1
  have hbfix (x : ZMod n) : base x = x ↔ x = 0 := by
    by_cases hx : x ∈ Set.range label
    · obtain ⟨i, rfl⟩ := hx
      rw [hbase, iff_false_intro (hlabelNe i)]
      exact iff_false_intro (fun h => hmate i (hlabel h))
    · rw [hbaseOut hx]
      constructor
      · intro he
        exact dbl (by linear_combination -he)
      · rintro rfl
        simp
  let p (i : Fin (3*u)) (x : ZMod n) := base (x - i.val) + i.val
  have hp (i : Fin (3*u)) : Function.Involutive (p i) := by
    intro x
    simp [p, hbI (x - i.val)]
  let F (i : Fin (3*u)) : Equiv.Perm (ZMod n) := Function.Involutive.toPerm (p i) (hp i)
  have hF (i : Fin (3*u)) (x : ZMod n) : F i x = x ↔ x = (i.val : ZMod n) := by
    change base (x - i.val) + i.val = x ↔ _
    rw [← eq_sub_iff_add_eq, hbfix, sub_eq_zero]
  let diff (i : Fin 8) := exceptionLabel (exceptionMate i) - exceptionLabel i
  let center (i : Fin 8) := exceptionLabel (exceptionMate i) + exceptionLabel i
  have hdiffInj : Function.Injective diff := by
    intro i j he
    exact (show ∀ i j : Fin 8, diff i = diff j → i = j by decide) i j he
  have hdiffLim (i : Fin 8) : -7 ≤ diff i ∧ diff i ≤ 7 ∧ diff i % 2 = 1 :=
    (show ∀ i : Fin 8, -7 ≤ diff i ∧ diff i ≤ 7 ∧ diff i % 2 = 1 by decide) i
  have hcenter (i : Fin 8) : -5 ≤ center i ∧ center i ≤ 5 ∧ center i % 2 = 1 :=
    (show ∀ i : Fin 8, -5 ≤ center i ∧ center i ≤ 5 ∧ center i % 2 = 1 by decide) i
  have hcastDiff (i : Fin 8) : (diff i : ZMod n) = base (label i) - label i := by
    simp [diff, label, hbase]
  have hpCenter (i : Fin 8) : (center i : ZMod n) = base (label i) + label i := by
    simp [center, label, hbase]
  have hsmallNo (i : Fin (3*u)) (j : Fin (3*u)) (t : Fin 8)
      (he : (center t : ZMod n) + i.val + i.val = (j.val : ZMod n) + j.val) : False := by
    have hi := i.isLt
    have hj := j.isLt
    obtain ⟨h₁, h₂, h₃⟩ := hcenter t
    have hv : ((center t + 2 * (i.val : ℤ) : ℤ) : ZMod n) = ((2 * (j.val : ℤ) : ℤ) : ZMod n) := by
      push_cast
      linear_combination he
    have heq := intCast_injective_close (by
      apply natAbs_lt_of_bounds <;> omega) hv
    omega
  refine ⟨F, hp, hF, ?_, ?_⟩
  · intro i j x he
    change base (x - i.val) + i.val = base (x - j.val) + j.val at he
    by_cases hi : x - (i.val : ZMod n) ∈ Set.range label
    · obtain ⟨a, ha⟩ := hi
      by_cases hj : x - (j.val : ZMod n) ∈ Set.range label
      · obtain ⟨b, hb⟩ := hj
        have hd : (diff a : ZMod n) = (diff b : ZMod n) := by
          rw [hcastDiff, hcastDiff, ha, hb]
          linear_combination he
        have h := hdiffInj (intCast_injective_close (by
          have ha := hdiffLim a
          have hb := hdiffLim b
          apply natAbs_lt_of_bounds <;> omega) hd)
        subst b
        have hz : (i.val : ZMod n) = (j.val : ZMod n) := by linear_combination ha - hb
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : i.val < n),
          Nat.mod_eq_of_lt (by omega : j.val < n)] at hz
      · apply (hsmallNo i j a ?_).elim
        rw [hpCenter, ha, hbaseOut hj] at *
        linear_combination he
    · by_cases hj : x - (j.val : ZMod n) ∈ Set.range label
      · obtain ⟨b, hb⟩ := hj
        apply (hsmallNo j i b ?_).elim
        rw [hpCenter, hb, hbaseOut hi] at *
        linear_combination -he
      · rw [hbaseOut hi, hbaseOut hj] at he
        have hz : (i.val : ZMod n) = (j.val : ZMod n) := dbl (by linear_combination he)
        apply Fin.ext
        have hi' := i.isLt
        have hj' := j.isLt
        rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : i.val < n),
          Nat.mod_eq_of_lt (by omega : j.val < n)] at hz
  · intro i x d _ hd
    let z := x - (i.val : ZMod n)
    have he : F i x - x = base z - z := by
      change base z + i.val - x = _
      dsimp [z]
      abel
    rw [he]
    have hdb : 1 ≤ d ∧ d ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      omega
    by_cases hz : z ∈ Set.range label
    · obtain ⟨a, ha⟩ := hz
      rw [← ha, ← hcastDiff a]
      obtain ⟨h₁, h₂, h₃⟩ := hdiffLim a
      have hplus : ((2 * (d : ℤ) : ℤ) : ZMod n) = (d : ZMod n) + d := by push_cast; ring
      constructor
      · intro he
        have h := intCast_injective_close (a := diff a) (b := 2 * (d : ℤ))
          (by apply natAbs_lt_of_bounds <;> omega) (he.trans hplus.symm)
        omega
      · intro he
        have hz : (diff a : ZMod n) = ((-(2 * (d : ℤ)) : ℤ) : ZMod n) := by
          rw [Int.cast_neg, hplus]
          exact he
        have h := intCast_injective_close (a := diff a) (b := -(2 * (d : ℤ)))
          (by apply natAbs_lt_of_bounds <;> omega) hz
        omega
    · rw [hbaseOut hz]
      have hh : ∃ a : Fin 8, exceptionLabel a = (d : ℤ) := by
        rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
        · exact ⟨6, by decide⟩
        · exact ⟨7, by decide⟩
        · exact ⟨3, by decide⟩
      obtain ⟨a, ha⟩ := hh
      have hcast : label a = (d : ZMod n) := by simp [label, ha]
      obtain ⟨b, hb⟩ := hsign a
      constructor
      · intro h
        have h' : -(z : ZMod n) = (d : ZMod n) := dbl (by linear_combination h)
        exact hz ⟨b, by rw [hb, hcast, ← h', neg_neg]⟩
      · intro h
        have h' : z = (d : ZMod n) := dbl (by linear_combination -h)
        exact hz ⟨a, hcast.trans h'.symm⟩

#print axioms exists_nearMatchings_exception

end SarvateZhang
