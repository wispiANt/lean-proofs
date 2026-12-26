module

public import MCycles.Good
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Sums over tuples that are injective on a set of indices
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Exchange a value with the entry at `w`. -/
def exch (w : ι) : (ι → V) × V ≃ (ι → V) × V :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 w p.2, p.1 w)) (by
    rintro ⟨y, v⟩; simp)

theorem sum_update (w : ι) (g : (ι → V) → ℝ) :
    ∑ y : ι → V, ∑ v, g (Function.update y w v) = (Fintype.card V : ℝ) * ∑ y, g y := by
  rw [← Fintype.sum_prod_type' (f := fun y v => g (Function.update y w v))]
  have : ∑ p : (ι → V) × V, g (Function.update p.1 w p.2) = ∑ p : (ι → V) × V, g p.1 :=
    Equiv.sum_comp (exch (V := V) w) (fun p : (ι → V) × V => g p.1)
  rw [this, Fintype.sum_prod_type]
  simp [mul_sum]

theorem sum_one (x : ι) (φ : V → ℝ) :
    (Fintype.card V : ℝ) * ∑ y : ι → V, φ (y x) =
      (Fintype.card V : ℝ) ^ Fintype.card ι * ∑ v, φ v := by
  rw [← sum_update x]; simp

theorem sum_two {x u : ι} (hxu : x ≠ u) (φ : V → V → ℝ) :
    (Fintype.card V : ℝ) ^ 2 * ∑ y : ι → V, φ (y x) (y u) =
      (Fintype.card V : ℝ) ^ Fintype.card ι * ∑ v, ∑ v', φ v v' := by
  rw [pow_two, mul_assoc, ← sum_update x]
  have e : ∀ y : ι → V, ∑ v, φ (Function.update y x v x) (Function.update y x v u) =
      ∑ v, φ v (y u) := by
    intro y; refine sum_congr rfl fun v _ => ?_
    rw [Function.update_self, Function.update_of_ne hxu.symm]
  simp only [e]
  rw [sum_one u (fun a => ∑ v, φ v a), sum_comm]

theorem injOn_update {S : Finset ι} {w : ι} (hw : w ∈ S) (y : ι → V) (v : V) :
    Set.InjOn (Function.update y w v) S ↔
      Set.InjOn y (S.erase w : Finset ι) ∧ v ∉ (S.erase w).image y := by
  have ne : ∀ z ∈ S.erase w, Function.update y w v z = y z := fun z hz =>
    Function.update_of_ne (ne_of_mem_erase hz) _ _
  constructor
  · intro h
    refine ⟨fun a ha b hb e => ?_, fun hv => ?_⟩
    · apply h (mem_of_mem_erase ha) (mem_of_mem_erase hb)
      rw [ne a ha, ne b hb]; exact e
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      have := h (mem_of_mem_erase hz) hw (by rw [ne z hz, Function.update_self])
      exact ne_of_mem_erase hz this
  · rintro ⟨h, hv⟩ a ha b hb e
    by_cases ea : a = w <;> by_cases eb : b = w
    · rw [ea, eb]
    · subst ea
      rw [Function.update_self, Function.update_of_ne eb] at e
      exact absurd (mem_image.mpr ⟨b, mem_erase.mpr ⟨eb, hb⟩, e.symm⟩) hv
    · subst eb
      rw [Function.update_self, Function.update_of_ne ea] at e
      exact absurd (mem_image.mpr ⟨a, mem_erase.mpr ⟨ea, ha⟩, e⟩) hv
    · rw [Function.update_of_ne eb, Function.update_of_ne ea] at e
      exact h (mem_erase.mpr ⟨ea, ha⟩) (mem_erase.mpr ⟨eb, hb⟩) e

open scoped Classical in
/-- The sum over the tuples that are injective on `S`. -/
noncomputable def iS (S : Finset ι) (F : (ι → V) → ℝ) : ℝ :=
  ∑ y : ι → V, if Set.InjOn y S then F y else 0

theorem iS_congr {S : Finset ι} {F G : (ι → V) → ℝ} (h : ∀ y, Set.InjOn y S → F y = G y) :
    iS S F = iS S G := by
  refine sum_congr rfl fun y _ => ?_
  split_ifs with g
  · exact h y g
  · rfl

theorem iS_add (S : Finset ι) (F G : (ι → V) → ℝ) :
    iS S (fun y => F y + G y) = iS S F + iS S G := by
  simp only [iS, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by split_ifs <;> simp

theorem iS_mul (S : Finset ι) (c : ℝ) (F : (ι → V) → ℝ) :
    iS S (fun y => c * F y) = c * iS S F := by
  simp only [iS, mul_sum]
  exact sum_congr rfl fun y _ => by split_ifs <;> simp

theorem iS_sum {κ : Type*} (S : Finset ι) (s : Finset κ) (F : κ → (ι → V) → ℝ) :
    iS S (fun y => ∑ k ∈ s, F k y) = ∑ k ∈ s, iS S (F k) := by
  simp only [iS]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by split_ifs <;> simp

theorem iS_abs_le {S : Finset ι} {F G : (ι → V) → ℝ} (h : ∀ y, Set.InjOn y S → |F y| ≤ G y)
    (hG : ∀ y, 0 ≤ G y) : |iS S F| ≤ ∑ y, G y := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  split_ifs with g
  · exact h y g
  · simpa using hG y

/-- Summation over the coordinate `w`. -/
theorem iS_elim {S : Finset ι} {w : ι} (hw : w ∈ S) (F : (ι → V) → ℝ) :
    (Fintype.card V : ℝ) * iS S F = iS (S.erase w) (fun y =>
      ∑ v, F (Function.update y w v) -
        ∑ z ∈ S.erase w, F (Function.update y w (y z))) := by
  classical
  rw [iS, ← sum_update w, iS]
  refine sum_congr rfl fun y _ => ?_
  simp only [injOn_update hw]
  split_ifs with g
  · simp only [g, true_and]
    rw [← sum_image (f := fun v => F (Function.update y w v)) (g := y) g, ← sum_filter,
      eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not univ (fun v => v ∉ (S.erase w).image y)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext v; simp [and_assoc]
  · simp only [g, false_and, ite_false, sum_const_zero]

end SavchenkoEight
