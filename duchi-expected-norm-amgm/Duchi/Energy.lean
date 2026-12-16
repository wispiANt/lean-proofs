module

public import Duchi.Counts

@[expose] public section

/-! Capping squared lattice distance at nine preserves the needed lower
bounds and gives a uniform upper bound of nine per edge. -/

noncomputable section
namespace Duchi
open Equiv Finset

def jump (a b : ℕ) : ℕ :=
  if a = b then 0 else if a ≤ b+1 ∧ b ≤ a+1 then 1
  else if a ≤ b+2 ∧ b ≤ a+2 then 4 else 9

lemma jump_le (a b : ℕ) : (jump a b : ℝ) ≤ ((a:ℝ)-b)^2 := by
  unfold jump
  split_ifs with h h1 h2
  · simp [h]
  · have e : (a:ℝ)+1 ≤ b ∨ (b:ℝ)+1 ≤ a := by exact_mod_cast (by omega : a+1 ≤ b ∨ b+1 ≤ a)
    push_cast
    rcases e with e|e <;> nlinarith
  · have e : (a:ℝ)+2 ≤ b ∨ (b:ℝ)+2 ≤ a := by exact_mod_cast (by omega : a+2 ≤ b ∨ b+2 ≤ a)
    push_cast
    rcases e with e|e <;> nlinarith
  · have e : (a:ℝ)+3 ≤ b ∨ (b:ℝ)+3 ≤ a := by exact_mod_cast (by omega : a+3 ≤ b ∨ b+3 ≤ a)
    push_cast
    rcases e with e|e <;> nlinarith

lemma jump_cases (a b : ℕ) :
    (a = b ∧ jump a b = 0) ∨
    (a ≤ b+1 ∧ b ≤ a+1 ∧ jump a b = 1) ∨
    (a ≤ b+2 ∧ b ≤ a+2 ∧ jump a b = 4) ∨ jump a b = 9 := by
  unfold jump; split_ifs <;> omega

variable {n : ℕ}
def raw : List (Fin n) → ℕ
  | [] => 0
  | [_] => 0
  | i::j::l => jump i.val j.val + raw (j::l)

lemma selector (l : List (Fin n)) :
    ∃ σ : Perm (Fin n), ∀ τ : Perm (Fin n), raw (l.map σ) ≤ raw (l.map τ) := by
  obtain ⟨σ,_,h⟩ := exists_min_image univ (fun σ : Perm (Fin n) => raw (l.map σ)) univ_nonempty
  exact ⟨σ,fun τ => h τ (mem_univ _)⟩

def energy (l : List (Fin n)) : ℝ := raw (l.map (selector l).choose)

lemma energy_le (l : List (Fin n)) (τ : Perm (Fin n)) : energy l ≤ raw (l.map τ) :=
  Nat.cast_le.mpr ((selector l).choose_spec τ)

lemma energy_nonneg (l : List (Fin n)) : 0 ≤ energy l := Nat.cast_nonneg _

lemma energy_split (a b c d e : Fin n) (l : List (Fin n)) :
    energy [a,b,c,d,e] + energy (e::l) ≤ energy (a::b::c::d::e::l) := by
  let σ := (selector (a::b::c::d::e::l)).choose
  apply le_trans (add_le_add (energy_le _ σ) (energy_le _ σ))
  change _ ≤ (raw ((a::b::c::d::e::l).map σ) : ℝ)
  simp [raw,add_assoc]

lemma edge_split (a b : Fin n) (l : List (Fin n)) :
    (if a = b then (0:ℝ) else 1) + energy (b::l) ≤ energy (a::b::l) := by
  let σ := (selector (a::b::l)).choose
  change _ ≤ (raw ((a::b::l).map σ) : ℝ)
  rw [List.map_cons,List.map_cons,raw,Nat.cast_add]
  apply add_le_add _ (energy_le (b::l) σ)
  split
  · positivity
  next h =>
    have e := Fin.val_injective.ne (σ.injective.ne h)
    unfold jump
    split_ifs <;> norm_num; contradiction

end Duchi
