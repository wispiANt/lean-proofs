module

public import EH26.NoiseDual

/-! Disagreement of histories costs the sum of the signed differences of
ordered tests. The centering of each test is free on a pair. -/

@[expose] public section
namespace EH26.Noise
open Erdos838.Core EH25.Geo Registers Param
variable {X H : Type} [DecidableEq H] (xs : List X) (e : Event X) (v : X → H)

def cmp (a b : Nat) : Rat := if b < a then 1 else if a < b then -1 else 0
def rank (x : X) := posterior xs e.base x (fun y => cmp (e.cell x) (e.cell y))

theorem union {m : Nat} (small : ∀ x ∈ xs, e.cell x < m)
    (erase : ∀ x ∈ xs, prob xs e.before e.cell x (e.cell x) =
      prob xs (pair e.base v) e.cell x (e.cell x))
    (js : List Nat) (g : Nat → X → Rat)
    (ord : ∀ x ∈ xs, ∀ y ∈ xs, e.base y = e.base x → e.cell y < e.cell x →
      ∀ j ∈ js, g j y ≤ g j x)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, e.base y = e.base x → e.cell y < e.cell x →
      v x ≠ v y → ∃ j ∈ js, 1 ≤ g j x - g j y) :
    total xs (variation xs e m) ≤
      2 * total js (fun j => total xs (fun x => g j x * rank xs e x)) := by
  let f := fun j x y => 2 * g j x * cmp (e.cell x) (e.cell y)
  let t := fun x y => total js (fun j => f j x y)
  have u (x) (hx : x ∈ xs) (y) (hy : y ∈ xs) (h : e.base y = e.base x)
      (a : e.cell y < e.cell x) :
      delta xs e v x y + delta xs e v y x ≤ t x y + t y x := by
    have q : t x y + t y x = 2 * total js (fun j => g j x - g j y) := by
      simp only [t,f,cmp,if_pos a,if_neg (Nat.not_lt.mpr (Nat.le_of_lt a)),← total_add,
        ← total_mul]
      exact total_eq _ _ _ fun _ _ => by grind
    rw [q]
    have p : ∀ j ∈ js, 0 ≤ g j x - g j y := fun j hj => by have := ord x hx y hy h a j hj; grind
    by_cases w : v x = v y
    · rw [delta_zero xs e v h.symm (.inr w)]
      exact Rat.mul_nonneg (by decide) (total_nonneg _ _ p)
    obtain ⟨j,hj,l⟩ := sep x hx y hy h a w
    have b := Cutting.item_le p hj
    have r := delta_le xs e v x y
    have s := delta_le xs e v y x
    grind
  have a : twins xs e.base (delta xs e v) ≤ twins xs e.base t := by
    apply sym_bound
    intro x hx y hy h
    rcases Nat.lt_trichotomy (e.cell y) (e.cell x) with l|l|l
    · exact u x hx y hy h l
    · rw [delta_zero xs e v h.symm (.inl l.symm)]
      simp [t,f,cmp,l,total_const,Rat.zero_add,Rat.le_refl]
    · rw [Rat.add_comm,Rat.add_comm (t x y)]
      exact u y hy x hx h.symm l
  rw [dual xs e v small erase]
  apply Rat.le_trans a
  unfold t
  rw [twins_sum xs e.base js f,← total_mul]
  apply total_le
  intro j _
  rw [← total_mul]
  apply total_le
  intro x _
  unfold f rank
  rw [post_mul,Rat.mul_assoc]
  exact Rat.le_refl

end EH26.Noise
