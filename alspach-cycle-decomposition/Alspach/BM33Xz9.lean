module

public import Alspach.BM33a

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

/-! Lemma 3.3, case `n = 36t + 9`: definitions and the light checks. -/

def v_z9 (t i : ℕ) : ℕ :=
  if i < 3 then 0 + 4 * i
  else
    if i < 6 then 9 + 4 * (i - (3))
    else
      if i < 9 * t + 5 then 18 + 4 * (i - (6))
      else
        if i < 9 * t + 6 then 5 + 4 * (i - (9 * t + 5))
        else
          if i < 9 * t + 9 then 6 + 4 * (i - (9 * t + 6))
          else
            if i < 27 * t + 6 then 15 + 6 * ((i - (9 * t + 9)) / 3) + 4 * ((i - (9 * t + 9)) % 3)
            else
              if i < 27 * t + 9 then 3 + 4 * (i - (27 * t + 6))
              else
                12 + 4 * (i - (27 * t + 9))

def ga_z9 (t j : ℕ) : ℕ :=
  if j < 6 then 0 + 3 * j
  else
    if j < 18 * t + 1 then 18 + 2 * (j - (6))
    else
      if j < 18 * t + 2 then 36 * t + 8
      else
        if j < 18 * t + 7 then 2 + 3 * (j - (18 * t + 2))
        else
          17 + 6 * (j - (18 * t + 7))

def gb_z9 (t j : ℕ) : ℕ :=
  if j < 6 then 1 + 3 * j
  else
    if j < 18 * t + 1 then 19 + 2 * (j - (6))
    else
      if j < 18 * t + 2 then 1
      else
        if j < 18 * t + 7 then 4 + 3 * (j - (18 * t + 2))
        else
          19 + 6 * (j - (18 * t + 7))

def gc_z9 (t j : ℕ) : ℕ :=
  if j < 6 then 2 + 3 * j
  else
    if j < 18 * t + 1 then 20 + 2 * (j - (6))
    else
      if j < 18 * t + 2 then 3
      else
        if j < 18 * t + 7 then 6 + 3 * (j - (18 * t + 2))
        else
          21 + 6 * (j - (18 * t + 7))

def L_z9 (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (24 * t + 6)).map (fun j => (ga_z9 t j, gb_z9 t j, gc_z9 t j))

theorem mem_L_z9 {t : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ L_z9 t) :
    ∃ j < 24 * t + 6, x = (ga_z9 t j, gb_z9 t j, gc_z9 t j) := by
  simp only [L_z9, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨j, hj, rfl⟩

theorem len_L_z9 (t : ℕ) : (L_z9 t).length = 24 * t + 6 := by simp [L_z9]

set_option maxHeartbeats 4000000 in
theorem tok_z9 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) : ∀ x ∈ L_z9 t, tok n x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z9 hx
  unfold ga_z9 gb_z9 gc_z9
  dsimp only [tok, cg]
  split_ifs <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

set_option maxHeartbeats 4000000 in
theorem tE_z9 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) :
    ∀ x ∈ L_z9 t, s(((x.1 : ℕ) : ZMod n), ((x.2.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.1 : ℕ) : ZMod n), ((x.2.2 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.2 : ℕ) : ZMod n), ((x.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z9 hx
  refine ⟨edge124 (by omega) ?_, edge124 (by omega) ?_, edge124 (by omega) ?_⟩ <;>
    (unfold ga_z9 gb_z9 gc_z9; split_ifs <;> first
       | (left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; right; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)))

set_option maxHeartbeats 4000000 in
theorem lt_z9 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) : ∀ i < n, v_z9 t i < 2 * n := by
  intro i hi; unfold v_z9; split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 8000000 in
theorem inj_z9 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) : ∀ i < n, ∀ j < n, cg n (v_z9 t i) (v_z9 t j) → i = j := by
  intro i hi j hj h
  unfold v_z9 at h; dsimp only [cg] at h
  rcases h with h | h | h <;> split_ifs at h <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

end BM33
end Alspach
