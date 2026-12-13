module

public import Alspach.BM33a

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

/-! Lemma 3.3, case `n = 36t + 27`: definitions and the light checks. -/

def v_z27 (t i : ℕ) : ℕ :=
  if i < 9 * t + 8 then 0 + 4 * i
  else
    if i < 9 * t + 9 then 5 + 4 * (i - (9 * t + 8))
    else
      if i < 27 * t + 21 then 3 + 6 * ((i - (9 * t + 9)) / 3) + 4 * ((i - (9 * t + 9)) % 3)
      else
        6 + 4 * (i - (27 * t + 21))

def ga_z27 (t j : ℕ) : ℕ :=
  if j < 18 * t + 13 then 0 + 2 * j
  else
    if j < 18 * t + 14 then 36 * t + 26
    else
      5 + 6 * (j - (18 * t + 14))

def gb_z27 (t j : ℕ) : ℕ :=
  if j < 18 * t + 13 then 1 + 2 * j
  else
    if j < 18 * t + 14 then 1
    else
      7 + 6 * (j - (18 * t + 14))

def gc_z27 (t j : ℕ) : ℕ :=
  if j < 18 * t + 13 then 2 + 2 * j
  else
    if j < 18 * t + 14 then 3
    else
      9 + 6 * (j - (18 * t + 14))

def L_z27 (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (24 * t + 18)).map (fun j => (ga_z27 t j, gb_z27 t j, gc_z27 t j))

theorem mem_L_z27 {t : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ L_z27 t) :
    ∃ j < 24 * t + 18, x = (ga_z27 t j, gb_z27 t j, gc_z27 t j) := by
  simp only [L_z27, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨j, hj, rfl⟩

theorem len_L_z27 (t : ℕ) : (L_z27 t).length = 24 * t + 18 := by simp [L_z27]

set_option maxHeartbeats 4000000 in
theorem tok_z27 {t : ℕ} (hn : n = 36 * t + 27) : ∀ x ∈ L_z27 t, tok n x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z27 hx
  unfold ga_z27 gb_z27 gc_z27
  dsimp only [tok, cg]
  split_ifs <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

set_option maxHeartbeats 4000000 in
theorem tE_z27 {t : ℕ} (hn : n = 36 * t + 27) :
    ∀ x ∈ L_z27 t, s(((x.1 : ℕ) : ZMod n), ((x.2.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.1 : ℕ) : ZMod n), ((x.2.2 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.2 : ℕ) : ZMod n), ((x.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z27 hx
  refine ⟨edge124 (by omega) ?_, edge124 (by omega) ?_, edge124 (by omega) ?_⟩ <;>
    (unfold ga_z27 gb_z27 gc_z27; split_ifs <;> first
       | (left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; right; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)))

set_option maxHeartbeats 4000000 in
theorem lt_z27 {t : ℕ} (hn : n = 36 * t + 27) : ∀ i < n, v_z27 t i < 2 * n := by
  intro i hi; unfold v_z27; split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 8000000 in
theorem inj_z27 {t : ℕ} (hn : n = 36 * t + 27) : ∀ i < n, ∀ j < n, cg n (v_z27 t i) (v_z27 t j) → i = j := by
  intro i hi j hj h
  unfold v_z27 at h; dsimp only [cg] at h
  rcases h with h | h | h <;> split_ifs at h <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

end BM33
end Alspach
