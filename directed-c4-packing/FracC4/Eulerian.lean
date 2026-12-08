module

public import FracC4.Defs

@[expose] public section

/-!
# Eulerian orientations of `K_{r,c}`: the fractional `C₄`-packing number is `r c / 4`

Definitions are in `FracC4/Defs.lean`. Weights: with `N u v = #{x : u → x → v}`,
`w (u, x, v, y) = 1 / (r · N u v)` on directed 4-cycles, `0` elsewhere.
-/

namespace FracC4

namespace Bipartite

variable {r c : ℕ}

namespace Eulerian

open Finset

/-- `N A u v = #{x : u → x → v}`. -/
def N (A : Fin r → Fin c → Bool) (u v : Fin r) : ℕ :=
  (univ.filter fun x => A u x = true ∧ A v x = false).card

/-- The packing: `1 / (r · N u v)` on the cycle `u → x → v → y → u`, else `0`. -/
noncomputable def w (A : Fin r → Fin c → Bool) : Fin r × Fin c × Fin r × Fin c → ℝ
  | (u, x, v, y) =>
    if A u x = true ∧ A v x = false then
      (if A v y = true ∧ A u y = false then 1 / ((r : ℝ) * N A u v) else 0)
    else 0

lemma sum_ite_const {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (a : ℝ) :
    ∑ y, (if P y then a else 0) = ((univ.filter P).card : ℝ) * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

variable {A : Fin r → Fin c → Bool}

lemma rowcount (hA : IsEulerian A) (u : Fin r) :
    ∑ x, (if A u x = true then (1 : ℝ) else 0) = c / 2 := by
  rw [sum_ite_const, mul_one]
  have h : (2 : ℝ) * ((univ.filter fun x => A u x = true).card : ℝ) = c := by
    exact_mod_cast hA.1 u
  linarith

/-- A1: balance `N u v = N v u`. -/
lemma N_symm (hA : IsEulerian A) (u v : Fin r) : (N A u v : ℝ) = N A v u := by
  have key : ∀ x, (if A u x = true ∧ A v x = false then (1 : ℝ) else 0) =
      (if A v x = true ∧ A u x = false then 1 else 0) +
        ((if A u x = true then 1 else 0) - (if A v x = true then 1 else 0)) := by
    intro x
    cases A u x <;> cases A v x <;> norm_num
  have e1 : (N A u v : ℝ) = ∑ x, (if A u x = true ∧ A v x = false then (1 : ℝ) else 0) := by
    rw [sum_ite_const, mul_one]; rfl
  have e2 : (N A v u : ℝ) = ∑ x, (if A v x = true ∧ A u x = false then (1 : ℝ) else 0) := by
    rw [sum_ite_const, mul_one]; rfl
  rw [e1, e2, Finset.sum_congr rfl fun x _ => key x, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, rowcount hA u, rowcount hA v]
  ring

lemma colcount (hA : IsEulerian A) (x : Fin c) (b : Bool) :
    2 * (univ.filter fun u => A u x = b).card = r := by
  have h1 := hA.2 x
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun u => A u x = true)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (univ.filter fun u => ¬ (fun u => A u x = true) u) =
      univ.filter fun u => A u x = false := by
    ext u; simp
  rw [h3] at h2
  cases b
  · omega
  · exact h1

lemma half (hA : IsEulerian A) (x0 : Fin c) (b : Bool) (hr : 0 < r) :
    ∑ u, (if A u x0 = b then (1 : ℝ) / r else 0) = 1 / 2 := by
  rw [sum_ite_const]
  have h := colcount hA x0 b
  have hk : (univ.filter fun u => A u x0 = b).card ≠ 0 := by omega
  have hk' : ((univ.filter fun u => A u x0 = b).card : ℝ) ≠ 0 := by exact_mod_cast hk
  have hr' : (r : ℝ) = 2 * ((univ.filter fun u => A u x0 = b).card : ℝ) := by
    exact_mod_cast h.symm
  rw [hr', mul_one_div, mul_comm (2 : ℝ), ← div_div, div_self hk']

lemma sum_y (u v : Fin r) (x : Fin c) :
    ∑ y, w A (u, x, v, y) = if A u x = true ∧ A v x = false then
      (N A v u : ℝ) * (1 / ((r : ℝ) * N A u v)) else 0 := by
  by_cases h : A u x = true ∧ A v x = false
  · simp only [w, if_pos h]
    rw [sum_ite_const]; rfl
  · simp only [w, if_neg h, Finset.sum_const_zero]

lemma sum_x (u v : Fin r) (y : Fin c) :
    ∑ x, w A (u, x, v, y) = if A v y = true ∧ A u y = false then
      (N A u v : ℝ) * (1 / ((r : ℝ) * N A u v)) else 0 := by
  by_cases h : A v y = true ∧ A u y = false
  · simp only [w, if_pos h]
    rw [sum_ite_const]; rfl
  · simp only [w, if_neg h, ite_self, Finset.sum_const_zero]

lemma sum_y' (hA : IsEulerian A) (u v : Fin r) (x : Fin c) :
    ∑ y, w A (u, x, v, y) = if A u x = true ∧ A v x = false then 1 / (r : ℝ) else 0 := by
  rw [sum_y]
  by_cases h : A u x = true ∧ A v x = false
  · rw [if_pos h, if_pos h, N_symm hA v u]
    have hpos : 0 < N A u v := Finset.card_pos.mpr ⟨x, by simp [h]⟩
    have hN : (N A u v : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [mul_one_div, mul_comm (r : ℝ), ← div_div, div_self hN]
  · rw [if_neg h, if_neg h]

lemma sum_x' (hA : IsEulerian A) (u v : Fin r) (y : Fin c) :
    ∑ x, w A (u, x, v, y) = if A v y = true ∧ A u y = false then 1 / (r : ℝ) else 0 := by
  rw [sum_x]
  by_cases h : A v y = true ∧ A u y = false
  · rw [if_pos h, if_pos h]
    have hpos : 0 < N A v u := Finset.card_pos.mpr ⟨y, by simp [h]⟩
    have hN : (N A u v : ℝ) ≠ 0 := by rw [N_symm hA]; exact_mod_cast hpos.ne'
    rw [mul_one_div, mul_comm (r : ℝ), ← div_div, div_self hN]
  · rw [if_neg h, if_neg h]

/-! Reindexing a load by the position of the edge in the tuple. -/

lemma L1 (F : Fin r × Fin c × Fin r × Fin c → ℝ) (u0 : Fin r) (x0 : Fin c) :
    ∑ t, F t * (if (u0, x0) = (t.1, t.2.1) then (1 : ℝ) else 0) =
      ∑ v, ∑ y, F (u0, x0, v, y) := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single u0, Fintype.sum_eq_single x0]
  · simp
  all_goals intro z hz; simp [Ne.symm hz]

lemma L2 (F : Fin r × Fin c × Fin r × Fin c → ℝ) (u0 : Fin r) (x0 : Fin c) :
    ∑ t, F t * (if (u0, x0) = (t.2.2.1, t.2.1) then (1 : ℝ) else 0) =
      ∑ u, ∑ y, F (u, x0, u0, y) := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single x0, Fintype.sum_eq_single u0]
  · simp
  all_goals intro z hz; simp [Ne.symm hz]

lemma L3 (F : Fin r × Fin c × Fin r × Fin c → ℝ) (u0 : Fin r) (x0 : Fin c) :
    ∑ t, F t * (if (u0, x0) = (t.2.2.1, t.2.2.2) then (1 : ℝ) else 0) =
      ∑ u, ∑ x, F (u, x, u0, x0) := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single u0, Fintype.sum_eq_single x0]
  · simp
  all_goals intro z hz; simp [Ne.symm hz]

lemma L4 (F : Fin r × Fin c × Fin r × Fin c → ℝ) (u0 : Fin r) (x0 : Fin c) :
    ∑ t, F t * (if (u0, x0) = (t.1, t.2.2.2) then (1 : ℝ) else 0) =
      ∑ x, ∑ v, F (u0, x, v, x0) := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single u0]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_eq_single x0]
    · simp
    · intro z hz; simp [Ne.symm hz]
  · intro z hz; simp [Ne.symm hz]

/-- A2: nonnegativity. -/
lemma w_nonneg (A : Fin r → Fin c → Bool) (t : Fin r × Fin c × Fin r × Fin c) : 0 ≤ w A t := by
  obtain ⟨u, x, v, y⟩ := t
  simp only [w]
  split_ifs <;> first | exact le_rfl | positivity

/-- A2: vanishing off directed 4-cycles. -/
lemma w_off (A : Fin r → Fin c → Bool) (t : Fin r × Fin c × Fin r × Fin c)
    (ht : ¬ IsC4 A t) : w A t = 0 := by
  obtain ⟨u, x, v, y⟩ := t
  simp only [w]
  split_ifs with h1 h2
  · exfalso
    apply ht
    simp only [IsC4]
    refine ⟨?_, h1.1, h1.2, h2.1, h2.2⟩
    intro huv
    subst huv
    have := h1.1.symm.trans h1.2
    simp at this
  · rfl
  · rfl

/-- A3: every edge has load exactly `1/2 + 1/2`, so at most `1`. -/
lemma load_le (hA : IsEulerian A) (p : Fin r × Fin c) : ∑ t, w A t * edgeInd t p ≤ 1 := by
  obtain ⟨u0, x0⟩ := p
  have hr : 0 < r := u0.pos
  have S1 : ∑ v, ∑ y, w A (u0, x0, v, y) = if A u0 x0 = true then 1 / 2 else 0 := by
    simp only [sum_y' hA]
    by_cases hb : A u0 x0 = true
    · rw [if_pos hb, ← half hA x0 false hr]
      exact Finset.sum_congr rfl fun v _ => by simp [hb]
    · rw [if_neg hb]
      exact Finset.sum_eq_zero fun v _ => by simp [hb]
  have S2 : ∑ u, ∑ y, w A (u, x0, u0, y) = if A u0 x0 = false then 1 / 2 else 0 := by
    simp only [sum_y' hA]
    by_cases hb : A u0 x0 = false
    · rw [if_pos hb, ← half hA x0 true hr]
      exact Finset.sum_congr rfl fun u _ => by simp [hb]
    · rw [if_neg hb]
      exact Finset.sum_eq_zero fun u _ => by simp [hb]
  have S3 : ∑ u, ∑ x, w A (u, x, u0, x0) = if A u0 x0 = true then 1 / 2 else 0 := by
    simp only [sum_x' hA]
    by_cases hb : A u0 x0 = true
    · rw [if_pos hb, ← half hA x0 false hr]
      exact Finset.sum_congr rfl fun u _ => by simp [hb]
    · rw [if_neg hb]
      exact Finset.sum_eq_zero fun u _ => by simp [hb]
  have S4 : ∑ x, ∑ v, w A (u0, x, v, x0) = if A u0 x0 = false then 1 / 2 else 0 := by
    rw [Finset.sum_comm]
    simp only [sum_x' hA]
    by_cases hb : A u0 x0 = false
    · rw [if_pos hb, ← half hA x0 true hr]
      exact Finset.sum_congr rfl fun v _ => by simp [hb]
    · rw [if_neg hb]
      exact Finset.sum_eq_zero fun v _ => by simp [hb]
  simp only [edgeInd, mul_add, Finset.sum_add_distrib]
  rw [L1, L2, L3, L4, S1, S2, S3, S4]
  cases A u0 x0 <;> norm_num

/-- A4: the total weight is `r c / 4`. -/
lemma total (hA : IsEulerian A) : ∑ t, w A t = (r : ℝ) * c / 4 := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0; simp
  simp only [Fintype.sum_prod_type, sum_y' hA]
  rw [Finset.sum_comm]
  have hx : ∀ x : Fin c,
      ∑ u, ∑ v, (if A u x = true ∧ A v x = false then (1 : ℝ) / r else 0) = r / 4 := by
    intro x
    have e : ∀ u, ∑ v, (if A u x = true ∧ A v x = false then (1 : ℝ) / r else 0) =
        if A u x = true then 1 / 2 else 0 := by
      intro u
      by_cases hb : A u x = true
      · rw [if_pos hb, ← half hA x false hr]
        exact Finset.sum_congr rfl fun v _ => by simp [hb]
      · rw [if_neg hb]
        exact Finset.sum_eq_zero fun v _ => by simp [hb]
    rw [Finset.sum_congr rfl fun u _ => e u, sum_ite_const]
    have h' : (2 : ℝ) * ((univ.filter fun u => A u x = true).card : ℝ) = r := by
      exact_mod_cast colcount hA x true
    linarith
  rw [Finset.sum_congr rfl fun x _ => hx x]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Eulerian

/-- **Lower bound.** Every Eulerian orientation of `K_{r,c}` has a fractional `C₄`-packing of
total weight `r c / 4`. -/
theorem fractional_c4_eulerian_proof (A : Fin r → Fin c → Bool) (hA : IsEulerian A) :
    ∃ w, IsFracPacking A w ∧ ∑ t, w t = (r : ℝ) * c / 4 :=
  ⟨Eulerian.w A, ⟨Eulerian.w_nonneg A, Eulerian.w_off A, Eulerian.load_le hA⟩, Eulerian.total hA⟩

/-- **Upper bound.** No fractional `C₄`-packing of an orientation of `K_{r,c}` exceeds
`r c / 4` (each cycle uses four of the `r c` arcs). Together with the lower bound, the fractional
packing number of an Eulerian orientation is exactly `r c / 4`. -/
theorem fractional_c4_eulerian_le_proof (A : Fin r → Fin c → Bool)
    (w : Fin r × Fin c × Fin r × Fin c → ℝ) (hw : IsFracPacking A w) :
    ∑ t, w t ≤ (r : ℝ) * c / 4 := by
  have h4 : ∀ t : Fin r × Fin c × Fin r × Fin c, ∑ p, edgeInd t p = 4 := by
    intro t
    simp only [edgeInd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  calc ∑ t, w t = (∑ t, w t * ∑ p, edgeInd t p) / 4 := by
        simp only [h4, ← Finset.sum_mul]; ring
    _ = (∑ p, ∑ t, w t * edgeInd t p) / 4 := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ (∑ _p : Fin r × Fin c, (1 : ℝ)) / 4 := by
        gcongr with p
        exact hw.2.2 p
    _ = (r : ℝ) * c / 4 := by simp

end Bipartite

end FracC4
