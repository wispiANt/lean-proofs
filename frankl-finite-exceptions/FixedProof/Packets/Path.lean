module

public import FixedProof.Packets.Words

@[expose] public section

/-!
# Monotonicity in the times, scores along the grid, partitions
-/

open Finset LastTools

namespace Packets
section one
variable {r N : ℕ} [NeZero r]

/-- change of the score of the row above the edge `e` when the edge is read at time `x` -/
noncomputable def jump (v : Fin r → ℝ) (e : Fin r) (x : ℤ) (ω : Out r N) : ℝ := v (rd (e + 1) x 0 ω) - v (ω.1 (e + 1))

lemma jump_none (v : Fin r → ℝ) (e : Fin r) (x : ℤ) (π : Equiv.Perm (Fin r)) : jump (N := N) v e x (π, none) = 0 := by
  simp [jump]

lemma jump_some (v : Fin r → ℝ) (e : Fin r) (x : ℤ) (π : Equiv.Perm (Fin r)) (q : Fin r × Slot N) :
    jump v e x (π, some q) = if q.1 = e ∧ Sees x q.2 then v (π e) - v (π (e + 1)) else 0 := by
  simp only [jump, rd_some, not_sees_zero, and_false, ite_false, add_left_inj]
  by_cases h : q.1 = e ∧ Sees x q.2
  · simp only [h, and_self, ite_true]
  · simp only [h, ite_false, sub_self]

lemma score_rd (hr : 2 ≤ r) (v : Fin r → ℝ) (i : Fin r) (x y : ℤ) (ω : Out r N) :
    v (rd i x y ω) = v (ω.1 i) + jump v (i - 1) x ω - jump v i y ω := by
  obtain ⟨π, _ | q⟩ := ω
  · simp [jump_none]
  · rw [jump_some, jump_some, rd_some, sub_add_cancel]
    by_cases h : q.1 = i ∧ Sees y q.2
    · have : ¬ (q.1 = i - 1 ∧ Sees x q.2) := by
        rintro ⟨h1, -⟩; rw [h.1] at h1
        exact add_one_ne hr i (by nth_rw 1 [h1]; simp)
      simp only [h, and_self, ite_true]; rw [h.1] at this; simp only [this, ite_false]; ring
    · simp only [h, ite_false]
      by_cases h2 : q.1 + 1 = i ∧ Sees x q.2
      · have h3 : q.1 = i - 1 := by rw [← h2.1]; simp
        simp only [h3, h2.2, sub_add_cancel, and_self, ite_true]; ring
      · have h3 : ¬ (q.1 = i - 1 ∧ Sees x q.2) := by
          rintro ⟨h1, h4⟩; exact h2 ⟨by rw [h1]; simp, h4⟩
        simp only [h2, h3, ite_false]; ring

lemma pos_rate {η : ℝ} (hη : 0 < η) (hr : 2 ≤ r) {v : Fin r → ℝ} {π : Equiv.Perm (Fin r)} {q : Fin r × Slot N}
    (h : 0 < wt η v (π, some q)) :
    if 0 ≤ (q.2 : ℤ) then v (π (q.1 + 1)) < v (π q.1) else v (π q.1) < v (π (q.1 + 1)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [wt] at h
  have h1 : 0 < rate v π q.1 q.2 := by
    by_contra hc; push Not at hc
    have h2 := rate_nonneg (by omega) v π q.1 q.2
    rw [le_antisymm hc h2] at h; simp at h
  unfold rate at h1
  have h3 : (0 : ℝ) ≤ (r - 1) / r := div_nonneg (by linarith) (by linarith)
  split_ifs at h1 ⊢ with h4
  all_goals
    by_contra hc; push Not at hc
    rw [max_eq_right (by linarith), mul_zero] at h1; exact lt_irrefl _ h1

/-- letters read later on the left are the same or better -/
lemma rd_left {η : ℝ} (hη : 0 < η) (hr : 2 ≤ r) {v : Fin r → ℝ} {ω : Out r N} (h : 0 < wt η v ω) (i : Fin r) {x x' : ℤ}
    (hx : x ≤ x') (y : ℤ) : rd i x y ω = rd i x' y ω ∨ v (rd i x y ω) < v (rd i x' y ω) := by
  obtain ⟨π, _ | q⟩ := ω
  · simp
  have h1 := pos_rate hη hr h
  rw [rd_some, rd_some]
  by_cases c1 : q.1 = i ∧ Sees y q.2
  · simp [c1]
  simp only [c1, ite_false]
  by_cases c2 : q.1 + 1 = i
  · subst c2
    by_cases c3 : 0 ≤ (q.2 : ℤ)
    · rw [ite_eq_left c3] at h1
      by_cases c4 : Sees x q.2
      · have : Sees x' q.2 := by unfold Sees at *; omega
        simp [c4, this]
      · by_cases c5 : Sees x' q.2 <;> simp [c4, c5, h1]
    · rw [ite_eq_right c3] at h1
      by_cases c4 : Sees x' q.2
      · have : Sees x q.2 := by unfold Sees at *; omega
        simp [c4, this]
      · by_cases c5 : Sees x q.2 <;> simp [c4, c5, h1]
  · simp [c2]

/-- letters read later on the right are the same or worse -/
lemma rd_right {η : ℝ} (hη : 0 < η) (hr : 2 ≤ r) {v : Fin r → ℝ} {ω : Out r N} (h : 0 < wt η v ω) (i : Fin r) (x : ℤ)
    {y y' : ℤ} (hy : y ≤ y') : rd i x y' ω = rd i x y ω ∨ v (rd i x y' ω) < v (rd i x y ω) := by
  obtain ⟨π, _ | q⟩ := ω
  · simp
  have h1 := pos_rate hη hr h
  rw [rd_some, rd_some]
  by_cases c2 : q.1 = i
  · subst c2
    simp only [true_and]
    rw [ite_eq_right (c := q.1 + 1 = q.1 ∧ Sees x q.2) fun h => add_one_ne hr _ h.1]
    by_cases c3 : 0 ≤ (q.2 : ℤ)
    · rw [ite_eq_left c3] at h1
      by_cases c4 : Sees y q.2
      · have : Sees y' q.2 := by unfold Sees at *; omega
        simp [c4, this]
      · by_cases c5 : Sees y' q.2 <;> simp [c4, c5, h1]
    · rw [ite_eq_right c3] at h1
      by_cases c4 : Sees y' q.2
      · have : Sees y q.2 := by unfold Sees at *; omega
        simp [c4, this]
      · by_cases c5 : Sees y q.2 <;> simp [c4, c5, h1]
  · simp [c2]

/-- one time per edge gives a placement -/
lemma rd_inj (hr : 2 ≤ r) (ω : Out r N) (x : Fin r → ℤ) : Function.Injective fun j => rd j (x (j - 1)) (x j) ω := by
  obtain ⟨π, _ | q⟩ := ω
  · intro i j h; exact π.injective h
  have key : ∀ j, rd j (x (j - 1)) (x j) (π, some q) =
      if Sees (x q.1) q.2 then (π * Equiv.swap q.1 (q.1 + 1)) j else π j := by
    intro j
    rw [rd_some, Equiv.Perm.mul_apply]
    by_cases c : Sees (x q.1) q.2
    · rw [ite_eq_left c]
      by_cases h1 : q.1 = j
      · subst h1; simp [c]
      · by_cases h2 : q.1 + 1 = j
        · subst h2; simp [h1, c]
        · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]; simp [h1, h2]
    · rw [ite_eq_right c, ite_eq_right, ite_eq_right]
      · rintro ⟨rfl, h⟩; rw [add_sub_cancel_right] at h; exact c h
      · rintro ⟨rfl, h⟩; exact c h
  intro i j h
  simp only [key] at h
  split_ifs at h
  · exact (π * Equiv.swap q.1 (q.1 + 1)).injective h
  · exact π.injective h

lemma jump_mono {η : ℝ} (hη : 0 < η) (hr : 2 ≤ r) {v : Fin r → ℝ} {ω : Out r N} (h : 0 < wt η v ω) (e : Fin r) {x x' : ℤ}
    (hx : x ≤ x') : jump v e x ω ≤ jump v e x' ω := by
  unfold jump
  rcases rd_left hη hr h (e + 1) hx 0 with h1 | h1
  · rw [h1]
  · linarith

lemma jump_abs {v : Fin r → ℝ} {a : ℝ} (ha : ∀ j, |v j| ≤ a) (e : Fin r) (x : ℤ) (ω : Out r N) : |jump v e x ω| ≤ 2 * a := by
  unfold jump
  have h1 := abs_le.1 (ha (rd (e + 1) x 0 ω)); have h2 := abs_le.1 (ha (ω.1 (e + 1)))
  rw [abs_le]; constructor <;> linarith

lemma jump_mean (hr : 2 ≤ r) (η : ℝ) {v : Fin r → ℝ} (hv : ∑ j, v j = 0) (e : Fin r) {x : ℤ} (hx : |x| ≤ N) :
    ∑ ω : Out r N, wt η v ω * jump v e x ω = η * x * ((∑ j, v j ^ 2) / r) := by
  have h1 := sum_rd (N := N) hr η hv (e + 1) hx (y := 0) (by simp) v
  have h2 := sum_rd (N := N) hr η hv (e + 1) (x := 0) (y := 0) (by simp) (by simp) v
  simp only [rd_zero] at h2
  simp only [jump, mul_sub, sum_sub_distrib, h1, h2]
  rw [← sum_sub_distrib, sum_div, mul_sum]
  exact sum_congr rfl fun j _ => by push_cast; ring

end one

namespace World
variable {r : ℕ} [NeZero r] (X : World r)

include X in
lemma r2 : 2 ≤ r := by have := X.hr; omega

/-- the score moved over the edge `e` up to time `x` -/
noncomputable def F (e : Fin r) (x : ℤ) (ω : X.Ω) : ℝ := ∑ p, jump (X.v p) e x (ω p)

lemma V_Y (i : Fin r) (x y : ℤ) (ω : X.Ω) : X.V (X.Y i x y ω) = X.V0 i ω + X.F (i - 1) x ω - X.F i y ω := by
  simp only [V, Y, V0_eq, F, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => score_rd X.r2 _ _ _ _ _

variable {X}

lemma Test.phi {ϑ : ℝ} {B : Fin r → Finset (X.ι → Fin r)} (h : ∀ j, X.Test ϑ (B j)) {ω : X.Ω} (hω : X.Good ω) :
    Mono fun j x y => X.Y j x y ω ∈ B j :=
  ⟨fun j _ _ y hx => (h j).mono _ _ fun p => rd_left X.η_pos X.r2 (hω p) j hx y,
    fun j x _ _ hy => (h j).mono _ _ fun p => rd_right X.η_pos X.r2 (hω p) j x hy⟩

/-- no placement of all packets is accepted by all tests -/
def Forbidden (X : World r) (B : Fin r → Finset (X.ι → Fin r)) : Prop :=
  ¬ ∃ W : Fin r → X.ι → Fin r, (∀ p, Function.Injective fun j => W j p) ∧ ∀ j, W j ∈ B j

lemma Forbidden.phi {B : Fin r → Finset (X.ι → Fin r)} (h : X.Forbidden B) (ω : X.Ω) :
    ¬ ∃ x : Fin r → ℤ, ∀ j, X.Y j (x (j - 1)) (x j) ω ∈ B j := by
  rintro ⟨x, hx⟩
  exact h ⟨fun j => X.Y j (x (j - 1)) (x j) ω, fun p => rd_inj X.r2 (ω p) x, hx⟩

end World
end Packets
