module

public import Alspach.BM33a

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

/-! Lemma 3.3, case `n = 36t + 18`: definitions and the light checks. -/

def v_z18 (t i : ℕ) : ℕ :=
  if i < 3 then 0 + 4 * i
  else
    if i < 18 * t + 9 then 6 + 6 * ((i - (3)) / 3) + 4 * ((i - (3)) % 3)
    else
      if i < 27 * t + 14 then 3 + 4 * (i - (18 * t + 9))
      else
        5 + 4 * (i - (27 * t + 14))

def ga_z18 (t j : ℕ) : ℕ :=
  if j < 1 then 0
  else
    if j < 18 * t + 8 then 3 + 2 * (j - (1))
    else
      if j < 18 * t + 9 then 36 * t + 17
      else
        2 + 6 * (j - (18 * t + 9))

def gb_z18 (t j : ℕ) : ℕ :=
  if j < 1 then 1
  else
    if j < 18 * t + 8 then 4 + 2 * (j - (1))
    else
      if j < 18 * t + 9 then 1
      else
        4 + 6 * (j - (18 * t + 9))

def gc_z18 (t j : ℕ) : ℕ :=
  if j < 1 then 2
  else
    if j < 18 * t + 8 then 5 + 2 * (j - (1))
    else
      if j < 18 * t + 9 then 3
      else
        6 + 6 * (j - (18 * t + 9))

def L_z18 (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (24 * t + 12)).map (fun j => (ga_z18 t j, gb_z18 t j, gc_z18 t j))

theorem mem_L_z18 {t : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ L_z18 t) :
    ∃ j < 24 * t + 12, x = (ga_z18 t j, gb_z18 t j, gc_z18 t j) := by
  simp only [L_z18, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨j, hj, rfl⟩

theorem len_L_z18 (t : ℕ) : (L_z18 t).length = 24 * t + 12 := by simp [L_z18]

set_option maxHeartbeats 4000000 in
theorem tok_z18 {t : ℕ} (hn : n = 36 * t + 18) : ∀ x ∈ L_z18 t, tok n x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z18 hx
  unfold ga_z18 gb_z18 gc_z18
  dsimp only [tok, cg]
  split_ifs <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

set_option maxHeartbeats 4000000 in
theorem tE_z18 {t : ℕ} (hn : n = 36 * t + 18) :
    ∀ x ∈ L_z18 t, s(((x.1 : ℕ) : ZMod n), ((x.2.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.1 : ℕ) : ZMod n), ((x.2.2 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.2 : ℕ) : ZMod n), ((x.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z18 hx
  refine ⟨edge124 (by omega) ?_, edge124 (by omega) ?_, edge124 (by omega) ?_⟩ <;>
    (unfold ga_z18 gb_z18 gc_z18; split_ifs <;> first
       | (left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; right; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)))

set_option maxHeartbeats 4000000 in
theorem lt_z18 {t : ℕ} (hn : n = 36 * t + 18) : ∀ i < n, v_z18 t i < 2 * n := by
  intro i hi; unfold v_z18; split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 8000000 in
theorem inj_z18 {t : ℕ} (hn : n = 36 * t + 18) : ∀ i < n, ∀ j < n, cg n (v_z18 t i) (v_z18 t j) → i = j := by
  intro i hi j hj h
  unfold v_z18 at h; dsimp only [cg] at h
  rcases h with h | h | h <;> split_ifs at h <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

end BM33
end Alspach
