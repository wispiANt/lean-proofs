module

public import BollobasThomason.Order

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace BollobasThomason
variable {V : Type*} [DecidableEq V] [Fintype V]
variable (G : Finset V → Prop) (e B : Finset V)

def D : ℝ := ∑ v ∈ e, risk (bad G) (univ \ e) (insert v B)

theorem D_nonneg : 0 ≤ D G e B :=
  sum_nonneg fun _ _ => risk_nonneg _ _ _ (bad_nonneg _)

theorem D_anti (hg : Monotone G) : Antitone (D G e) :=
  fun _ _ h => sum_le_sum fun v _ => risk_anti _ _ (bad_anti hg) (insert_subset_insert v h)

theorem force_sum :
    ∑ x ∈ univ \ e, (D G e (insert x B) - D G e B) =
      D G e B - ∑ v ∈ e, bad G (insert v B) := by
  unfold D
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  let X := (univ : Finset V) \ e
  have q := exposeFirst (bad G) X (insert v B)
  have r : (∑ x ∈ X, risk (bad G) X (insert v (insert x B))) =
      ∑ x ∈ X, risk (bad G) (X.erase x) (insert x (insert v B)) := by
    apply sum_congr rfl
    intro x hx
    rw [insert_comm, risk_forced _ _ _ hx (mem_insert_self _ _)]
  rw [sum_sub_distrib, r, sum_const, nsmul_eq_mul]
  dsimp [X] at *
  linarith

def den (h d : ℝ) := 1 + (1 - 1/h)*d

lemma den_pos {h d : ℝ} (hh : 1 ≤ h) (hd : 0 ≤ d) : 0 < den h d := by
  have t : 0 ≤ 1 - 1/h := sub_nonneg.mpr (div_le_self zero_le_one hh)
  unfold den
  positivity

def potential : ℝ :=
  if Disjoint e B then D G e B / den e.card (D G e B) else 1

/-- Take a point if doing so keeps the set bad. -/
def takePoint (x : V) := if G (insert x B) then B else insert x B

def gain (x : V) := potential G e (takePoint G B x) - potential G e B

variable {G e B}

lemma outside_gain (hg : Monotone G) (he : 1 ≤ e.card) (hb : Disjoint e B)
    {x : V} (hx : x ∉ e) :
    D G e (insert x B) - D G e B ≤ den e.card (D G e B) * gain G e B x := by
  have hh : (1 : ℝ) ≤ e.card := by exact_mod_cast he
  have le := D_anti G e hg (subset_insert x B)
  unfold gain takePoint
  split
  · simpa using sub_nonpos.mpr le
  · simp only [potential, disjoint_insert_right, hx, not_false_eq_true, hb, and_self, ite_true]
    have h₀ := den_pos hh (D_nonneg G e B)
    have h₁ := den_pos hh (D_nonneg G e (insert x B))
    rw [mul_sub, mul_div_cancel₀ _ h₀.ne', ← mul_div_assoc, sub_le_sub_iff_right]
    apply (le_div_iff₀ h₁).mpr
    have t : 0 ≤ 1 - 1/(e.card : ℝ) := sub_nonneg.mpr (div_le_self zero_le_one hh)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left le t)) (D_nonneg _ _ _)

lemma inside_gain (he : 1 ≤ e.card) (hb : Disjoint e B) {x : V} (hx : x ∈ e) :
    den e.card (D G e B) * gain G e B x =
      bad G (insert x B) * (1 - D G e B / e.card) := by
  have hh : (1 : ℝ) ≤ e.card := by exact_mod_cast he
  have h₀ := den_pos hh (D_nonneg G e B)
  by_cases h : G (insert x B)
  · simp [gain, takePoint, h, bad]
  simp only [gain, takePoint, h, ite_false, potential, disjoint_insert_right, hx,
    not_true_eq_false, false_and, hb, ite_true, bad]
  rw [mul_sub, mul_div_cancel₀ _ h₀.ne']
  unfold den
  ring

/-- The marker estimate in one-step form. The right hand side vanishes
only when D vanishes or every marker rejects the current prefix. -/
theorem marker_step (hg : Monotone G) (he : 1 ≤ e.card) (hb : Disjoint e B) :
    ((e.card : ℝ) - ∑ v ∈ e, bad G (insert v B)) * (D G e B / e.card) ≤
    den e.card (D G e B) * ∑ x, gain G e B x := by
  have hh : (1 : ℝ) ≤ e.card := by exact_mod_cast he
  have hp : (e.card : ℝ) ≠ 0 := by linarith
  rw [mul_sum, ← sum_sdiff (subset_univ e)]
  have a := sum_le_sum (s := univ \ e) (fun x hx =>
    outside_gain hg he hb (mem_sdiff.mp hx).2)
  rw [force_sum] at a
  rw [sum_congr (s₁ := e) rfl (fun x hx => inside_gain he hb hx), ← sum_mul]
  have c : (e.card : ℝ) * (D G e B / e.card) = D G e B := mul_div_cancel₀ _ hp
  linarith

theorem gain_nonneg (hg : Monotone G) (he : 1 ≤ e.card) (B : Finset V) :
    0 ≤ ∑ x, gain G e B x := by
  by_cases hb : Disjoint e B
  · have hh : (1 : ℝ) ≤ e.card := by exact_mod_cast he
    apply nonneg_of_mul_nonneg_right _ (den_pos hh (D_nonneg G e B))
    apply le_trans _ (marker_step hg he hb)
    apply mul_nonneg _ (div_nonneg (D_nonneg _ _ _) (by positivity))
    apply sub_nonneg.mpr
    simpa using (sum_le_sum (s := e) (f := fun v => bad G (insert v B))
      (g := fun _ => (1 : ℝ)) fun v _ => by unfold bad; split <;> simp)
  · apply sum_nonneg
    intro x _
    have h : ¬Disjoint e (takePoint G B x) := by
      unfold takePoint
      split
      · exact hb
      · simp [disjoint_insert_right, hb]
    simp [gain, potential, hb, h]
end BollobasThomason
