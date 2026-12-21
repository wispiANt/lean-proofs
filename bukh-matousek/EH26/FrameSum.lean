module

public import EH26.FrameValue

@[expose] public section

/-! Finite sums for actual field coordinates. -/
namespace EH26.Frame
open Lean.Grind Std

variable {A F : Type} [Field F] {d : Nat}

def total (xs : List A) (f : A → F) := xs.foldr (fun i z => f i + z) 0

@[simp] theorem total_nil (f : A → F) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : A) (xs : List A) (f : A → F) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_zero (xs : List A) (f : A → F) (z : ∀ i ∈ xs, f i = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total_cons,z _ (by simp),AddCommMonoid.zero_add]
    exact ih (fun j hj => z j (List.mem_cons_of_mem _ hj))

theorem total_add (xs : List A) (f g : A → F) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [AddCommMonoid.zero_add]
  | cons i xs ih =>
    simp only [total_cons,ih]
    grind

theorem total_factor (xs : List A) (x : F) (f : A → F) :
    total xs (fun i => x * f i) = x * total xs f := by
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons i xs ih =>
    simp only [total_cons,ih,Semiring.left_distrib]

theorem total_unit [DecidableEq A] (xs : List A) (nd : xs.Nodup) (r : A)
    (hr : r ∈ xs) (x : F) : total xs (fun i => if r = i then x else 0) = x := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    obtain ⟨ni,tail⟩ := List.nodup_cons.mp nd
    rw [total_cons]
    by_cases e : r = i
    · subst i
      rw [ite_eq_left rfl,total_zero,AddCommMonoid.add_zero]
      exact fun j hj => ite_eq_right (fun h : r = j => ni (h.symm ▸ hj))
    · rw [ite_eq_right e,AddCommMonoid.zero_add]
      exact ih tail ((List.mem_cons.mp hr).resolve_left e)

theorem split_term [DecidableEq A] (xs : List A) (nd : xs.Nodup)
    (r : A) (hr : r ∈ xs) (f : A → F) :
    total xs f = f r + total xs (fun i => if r = i then 0 else f i) := by
  let g (i : A) := if r = i then f r else 0
  have h : total xs g = f r := total_unit xs nd r hr (f r)
  rw [← h,← total_add]
  apply congrArg (total xs)
  funext i
  unfold g
  split <;> grind

theorem rows_distinct : (List.finRange d).Nodup := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨by simp; intro x h; have hh : x.val+1 = 0 := congrArg Fin.val h; omega,?_⟩
    suffices ∀ xs : List (Fin n), xs.Nodup → (xs.map Fin.succ).Nodup from this _ ih
    intro xs
    induction xs with
    | nil => simp
    | cons i xs hi =>
      intro h
      obtain ⟨nmem,tl⟩ := List.nodup_cons.mp h
      exact List.nodup_cons.mpr ⟨by simpa using nmem,hi tl⟩

section
variable {G : Type} [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]
variable (v : Valuation F G)

theorem total_small (xs : List A) (f : A → F) (a : G)
    (sm : ∀ i ∈ xs, v.Small (f i) a) : v.Small (total xs f) a := by
  induction xs with
  | nil => exact .inl rfl
  | cons i xs ih =>
    exact v.small_add (sm _ (by simp)) (ih (fun j hj => sm j (List.mem_cons_of_mem _ hj)))

theorem total_leader [DecidableEq A] (xs : List A) (nd : xs.Nodup)
    (r : A) (hr : r ∈ xs) (f : A → F) (nz : f r ≠ 0)
    (wins : ∀ s ∈ xs, s ≠ r → f s ≠ 0 → v.val (f s) < v.val (f r)) :
    total xs f ≠ 0 ∧ (0 < total xs f ↔ 0 < f r) ∧ v.val (total xs f) = v.val (f r) := by
  rw [split_term xs nd r hr f]
  apply v.signed nz
  apply total_small
  intro s hs
  by_cases e : r = s
  · exact .inl (ite_eq_left e)
  rw [ite_eq_right e]
  by_cases z : f s = 0
  · exact .inl z
  exact .inr (wins s hs (Ne.symm e) z)

end
end EH26.Frame
