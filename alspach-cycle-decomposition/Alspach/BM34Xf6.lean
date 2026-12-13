module

public import Alspach.BM33a

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

/-! Lemma 3.4, case `n = 12t + 6`: the two Hamilton cycles and the light checks. -/

def p_f6 (t i : ℕ) : ℕ :=
  if i < 2 then 2 + 4 * i
  else
    if i < 4 then 4 - 4 * (i - (2))
    else
      if i < 5 then 12 * t + 5 + 4 * (i - (4))
      else
        if i < 6 then 3 + 4 * (i - (5))
        else
          if i < 8 then 1 + 4 * (i - (6))
          else
            (if (i - (8)) % 3 = 1 then 7 + (i - (8)) + 1 else if (i - (8)) % 3 = 2 then 7 + (i - (8)) - 1 else 7 + (i - (8)))

def q_f6 (t i : ℕ) : ℕ :=
  if i < 1 then 2 + 4 * i
  else
    if i < 3 * t + 2 then 4 + 4 * (i - (1))
    else
      if i < 6 * t + 3 then 12 * t + 6 - 4 * (i - (3 * t + 2))
      else
        if i < 9 * t + 4 then 5 + 4 * (i - (6 * t + 3))
        else
          12 * t + 7 - 4 * (i - (9 * t + 4))

/-- The triangles `(3j, 3j+1, 3j+2)`. -/
def S_f6 (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (4 * t + 2)).map (fun j => (3 * j, 3 * j + 1, 3 * j + 2))

theorem mem_S_f6 {t : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ S_f6 t) :
    ∃ j < 4 * t + 2, x = (3 * j, 3 * j + 1, 3 * j + 2) := by
  simp only [S_f6, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨j, hj, rfl⟩

set_option maxHeartbeats 4000000 in
theorem tok_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) : ∀ x ∈ S_f6 t, tok n x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_S_f6 hx
  dsimp only [tok, cg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 4000000 in
theorem pw_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) : (S_f6 t).Pairwise (tdisj n) := by
  refine pw_range (fun i j hij hj => ?_)
  dsimp only [tdisj, nd, cg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 4000000 in
theorem tE_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) :
    ∀ x ∈ S_f6 t, s(((x.1 : ℕ) : ZMod n), ((x.2.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.1 : ℕ) : ZMod n), ((x.2.2 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((x.2.2 : ℕ) : ZMod n), ((x.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_S_f6 hx
  refine ⟨edge124 (by omega) ?_, edge124 (by omega) ?_, edge124 (by omega) ?_⟩ <;>
    first
       | (left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; right; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

set_option maxHeartbeats 4000000 in
theorem lt_p_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) : ∀ i < n, p_f6 t i < 2 * n := by
  intro i hi; unfold p_f6; split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 8000000 in
theorem inj_p_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) : ∀ i < n, ∀ j < n, cg n (p_f6 t i) (p_f6 t j) → i = j := by
  intro i hi j hj h
  unfold p_f6 at h; dsimp only [cg] at h
  rcases h with h | h | h <;> split_ifs at h <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 4000000 in
theorem lt_q_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) : ∀ i < n, q_f6 t i < 2 * n := by
  intro i hi; unfold q_f6; split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

set_option maxHeartbeats 8000000 in
theorem inj_q_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) : ∀ i < n, ∀ j < n, cg n (q_f6 t i) (q_f6 t j) → i = j := by
  intro i hi j hj h
  unfold q_f6 at h; dsimp only [cg] at h
  rcases h with h | h | h <;> split_ifs at h <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)

end BM33
end Alspach
