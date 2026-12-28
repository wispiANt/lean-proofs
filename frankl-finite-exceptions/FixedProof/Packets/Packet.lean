module

public import FixedProof.Packets.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# The packet experiment on a finite grid

A placement `π` puts the `r` letters of a packet on the rows (cyclic order). At most one swap happens, at an edge `e`
(between the rows `e` and `e + 1`) and in a slot `s ∈ [-N, N)`. Time `x` sees a slot `s ≥ 0` iff `s < x` and a slot `s < 0`
iff `x ≤ s`, so `π` is the placement at time `0`. Row `i` is read with its left edge at time `x` and its right edge at
time `y`: `rd i x y`. The letter has the law `(1 - η (y - x) v j) / r` (`sum_rd`).
-/

open Finset

namespace Packets

/-- slots of the grid -/
abbrev Slot (N : ℕ) := {s : ℤ // s ∈ Ico (-(N : ℤ)) N}

/-- outcomes: a placement and possibly one swap -/
abbrev Out (r N : ℕ) := Equiv.Perm (Fin r) × Option (Fin r × Slot N)

/-- time `x` sees the slot `s` -/
def Sees (x s : ℤ) : Prop := (0 ≤ s ∧ s < x) ∨ (s < 0 ∧ x ≤ s)

instance (x s : ℤ) : Decidable (Sees x s) := by unfold Sees; infer_instance

lemma not_sees_zero (s : ℤ) : ¬ Sees 0 s := by unfold Sees; omega

variable {r N : ℕ} [NeZero r]

/-- rate of a swap at the edge `e` in the slot `s` -/
noncomputable def rate (v : Fin r → ℝ) (π : Equiv.Perm (Fin r)) (e : Fin r) (s : ℤ) : ℝ :=
  (r - 1) / r * if 0 ≤ s then max (v (π e) - v (π (e + 1))) 0 else max (v (π (e + 1)) - v (π e)) 0

/-- total rate of a placement -/
noncomputable def total (N : ℕ) (η : ℝ) (v : Fin r → ℝ) (π : Equiv.Perm (Fin r)) : ℝ :=
  ∑ q : Fin r × Slot N, η * rate v π q.1 q.2

/-- the law of the experiment -/
noncomputable def wt (η : ℝ) (v : Fin r → ℝ) (ω : Out r N) : ℝ :=
  (r.factorial : ℝ)⁻¹ * match ω.2 with
    | none => 1 - total N η v ω.1
    | some q => η * rate v ω.1 q.1 q.2

/-- the letter of row `i` with the left edge at time `x` and the right edge at time `y` -/
def rd (i : Fin r) (x y : ℤ) (ω : Out r N) : Fin r :=
  match ω.2 with
  | none => ω.1 i
  | some q => if q.1 = i ∧ Sees y q.2 then ω.1 (i + 1) else if q.1 + 1 = i ∧ Sees x q.2 then ω.1 q.1 else ω.1 i

@[simp] lemma rd_none (i : Fin r) (x y : ℤ) (π : Equiv.Perm (Fin r)) : rd (N := N) i x y (π, none) = π i := rfl

lemma rd_some (i : Fin r) (x y : ℤ) (π : Equiv.Perm (Fin r)) (q : Fin r × Slot N) :
    rd i x y (π, some q) =
      if q.1 = i ∧ Sees y q.2 then π (i + 1) else if q.1 + 1 = i ∧ Sees x q.2 then π q.1 else π i := rfl

@[simp] lemma rd_zero (i : Fin r) (ω : Out r N) : rd i 0 0 ω = ω.1 i := by
  obtain ⟨π, _ | q⟩ := ω <;> simp [rd_some, not_sees_zero]

lemma rate_nonneg (hr : 1 ≤ r) (v : Fin r → ℝ) (π : Equiv.Perm (Fin r)) (e : Fin r) (s : ℤ) : 0 ≤ rate v π e s := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold rate
  refine mul_nonneg (div_nonneg (by linarith) (by linarith)) ?_
  split_ifs <;> exact le_max_right _ _

lemma rate_le (hr : 1 ≤ r) {v : Fin r → ℝ} {a : ℝ} (hv : ∀ j, |v j| ≤ a) (π : Equiv.Perm (Fin r)) (e : Fin r) (s : ℤ) :
    rate v π e s ≤ 2 * a := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ha : 0 ≤ a := (abs_nonneg _).trans (hv (π e))
  have h2 : ∀ j l, max (v j - v l) 0 ≤ 2 * a := fun j l =>
    max_le (by linarith [(abs_le.1 (hv j)).2, (abs_le.1 (hv l)).1]) (by linarith)
  have h3 : ((r : ℝ) - 1) / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 : 0 ≤ ((r : ℝ) - 1) / r := div_nonneg (by linarith) (by linarith)
  unfold rate
  split_ifs
  · nlinarith [h2 (π e) (π (e + 1)), le_max_right (v (π e) - v (π (e + 1))) 0]
  · nlinarith [h2 (π (e + 1)) (π e), le_max_right (v (π (e + 1)) - v (π e)) 0]

lemma card_slot (N : ℕ) : Fintype.card (Slot N) = 2 * N := by
  rw [Fintype.card_coe, Int.card_Ico]; omega

lemma total_nonneg (hr : 1 ≤ r) {η : ℝ} (hη : 0 ≤ η) (v : Fin r → ℝ) (π : Equiv.Perm (Fin r)) : 0 ≤ total N η v π :=
  sum_nonneg fun _ _ => mul_nonneg hη (rate_nonneg hr _ _ _ _)

lemma total_le (hr : 1 ≤ r) {η : ℝ} (hη : 0 ≤ η) {v : Fin r → ℝ} {a : ℝ} (hv : ∀ j, |v j| ≤ a)
    (π : Equiv.Perm (Fin r)) : total N η v π ≤ 4 * r * η * N * a := by
  refine (sum_le_card_nsmul _ _ (η * (2 * a)) fun q _ => mul_le_mul_of_nonneg_left (rate_le hr hv _ _ _) hη).trans ?_
  rw [card_univ, Fintype.card_prod, card_slot, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-- sums over the outcomes -/
lemma sum_wt {M : Type*} [AddCommMonoid M] [Module ℝ M] (η : ℝ) (v : Fin r → ℝ) (g : Out r N → M) :
    ∑ ω, wt η v ω • g ω = (r.factorial : ℝ)⁻¹ • ∑ π, ((1 - total N η v π) • g (π, none) +
      ∑ q : Fin r × Slot N, (η * rate v π q.1 q.2) • g (π, some q)) := by
  rw [Fintype.sum_prod_type, smul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_option, smul_add, smul_smul, smul_sum]
  simp only [wt, smul_smul]

lemma sum_wt' (η : ℝ) (v : Fin r → ℝ) (g : Out r N → ℝ) :
    ∑ ω, wt η v ω * g ω = (r.factorial : ℝ)⁻¹ * ∑ π, (g (π, none) +
      ∑ q : Fin r × Slot N, (η * rate v π q.1 q.2) * (g (π, some q) - g (π, none))) := by
  have := sum_wt η v g
  simp only [smul_eq_mul] at this
  rw [this]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [total]; ring

lemma wt_nonneg (hr : 1 ≤ r) {η : ℝ} (hη : 0 ≤ η) {v : Fin r → ℝ} (h : ∀ π, total N η v π ≤ 1) (ω : Out r N) :
    0 ≤ wt η v ω := by
  refine mul_nonneg (by positivity) ?_
  obtain ⟨π, _ | q⟩ := ω
  · exact sub_nonneg.2 (h π)
  · exact mul_nonneg hη (rate_nonneg hr _ _ _ _)

lemma sum_wt_one (η : ℝ) (v : Fin r → ℝ) : ∑ ω : Out r N, wt η v ω = 1 := by
  have := sum_wt' (N := N) η v fun _ => 1
  simp only [mul_one, sub_self, mul_zero, sum_const_zero, add_zero] at this
  rw [this]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast r.factorial_ne_zero)

/-- the number of slots seen at time `x`, split by the sign -/
lemma sum_sees {x : ℤ} (hx : |x| ≤ N) (P M : ℝ) :
    ∑ s : Slot N, (if Sees x s then (if 0 ≤ s.1 then P else M) else 0) = max (x : ℝ) 0 * P + max (-(x : ℝ)) 0 * M := by
  have hx1 := abs_le.1 hx
  refine (sum_coe_sort (Ico (-(N : ℤ)) N) (fun s => if Sees x s then (if 0 ≤ s then P else M) else 0)).trans ?_
  rw [← sum_filter]
  rcases le_total 0 x with h | h
  · have e : (Ico (-(N : ℤ)) N).filter (Sees x) = Ico 0 x := by
      ext s; simp only [mem_filter, mem_Ico, Sees]; omega
    rw [e, sum_congr rfl fun s hs => ite_eq_left (mem_Ico.1 hs).1, sum_const, Int.card_Ico, nsmul_eq_mul]
    have h' : (0 : ℝ) ≤ x := by exact_mod_cast h
    rw [max_eq_left h', max_eq_right (by linarith)]
    have : ((x - 0).toNat : ℝ) = x := by exact_mod_cast (by omega : ((x - 0).toNat : ℤ) = x)
    rw [this]; ring
  · have e : (Ico (-(N : ℤ)) N).filter (Sees x) = Ico x 0 := by
      ext s; simp only [mem_filter, mem_Ico, Sees]; omega
    rw [e, sum_congr rfl fun s hs => ite_eq_right (by have := (mem_Ico.1 hs).2; omega), sum_const, Int.card_Ico,
      nsmul_eq_mul]
    have h' : (x : ℝ) ≤ 0 := by exact_mod_cast h
    rw [max_eq_right h', max_eq_left (by linarith)]
    have : ((0 - x).toNat : ℝ) = -x := by exact_mod_cast (by omega : ((0 - x).toNat : ℤ) = -x)
    rw [this]; ring

/-- effect of the swaps at one edge that are seen at time `x` -/
lemma edge_sum (hr : 2 ≤ r) {v : Fin r → ℝ} (hv : ∑ j, v j = 0) (e : Fin r) {x : ℤ} (hx : |x| ≤ N) (f : Fin r → ℝ) :
    (r.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin r), ∑ s : Slot N,
      (if Sees x s then rate v π e s * (f (π (e + 1)) - f (π e)) else 0) = -(x / r * ∑ j, v j * f j) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hf0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hne : e ≠ e + 1 := by
    intro h
    have h1 := congrArg Fin.val h
    rw [Fin.val_add] at h1
    have h2 : ((1 : Fin r) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [h2] at h1
    have h3 := e.2
    rcases Nat.lt_or_ge (e.1 + 1) r with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h1; omega
    · rw [show e.1 + 1 = r by omega, Nat.mod_self] at h1; omega
  have key : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∑ π : Equiv.Perm (Fin r),
      max (sgn * (v (π e) - v (π (e + 1)))) 0 * (f (π (e + 1)) - f (π e)) =
      (r.factorial : ℝ) / (r * (r - 1)) * (-(sgn * r * ∑ j, v j * f j)) := by
    intro sgn hs
    rw [sum_perm_two hr hne fun j l => max (sgn * (v j - v l)) 0 * (f l - f j)]
    congr 1
    have h1 : ∑ j, max (sgn * (v j - v j)) 0 * (f j - f j) = 0 := sum_eq_zero fun j _ => by simp
    rw [h1, sub_zero]
    have h2 : ∀ j l, max (sgn * (v j - v l)) 0 * (f l - f j) =
        max (sgn * (v j - v l)) 0 * f l - max (sgn * (v j - v l)) 0 * f j := fun j l => by ring
    simp only [h2, sum_sub_distrib]
    rw [sum_comm, ← sum_sub_distrib]
    have h3 : ∀ j l : Fin r, max (sgn * (v l - v j)) 0 - max (sgn * (v j - v l)) 0 = sgn * (v l - v j) := by
      intro j l
      rcases le_total 0 (sgn * (v l - v j)) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have h4 : ∀ j, ∑ l, max (sgn * (v l - v j)) 0 * f j - ∑ l, max (sgn * (v j - v l)) 0 * f j =
        -(sgn * r * (v j * f j)) := by
      intro j
      rw [← sum_sub_distrib]
      simp only [← sub_mul, h3]
      rw [← sum_mul, ← mul_sum, sum_sub_distrib, hv]
      simp; ring
    rw [sum_congr rfl fun j _ => h4 j, sum_neg_distrib, mul_sum]
  have e1 : ∀ π : Equiv.Perm (Fin r), ∑ s : Slot N,
      (if Sees x s then rate v π e s * (f (π (e + 1)) - f (π e)) else 0) =
      (r - 1) / r * (max (x : ℝ) 0 * (max (1 * (v (π e) - v (π (e + 1)))) 0 * (f (π (e + 1)) - f (π e))) +
        max (-(x : ℝ)) 0 * (max (-1 * (v (π e) - v (π (e + 1)))) 0 * (f (π (e + 1)) - f (π e)))) := by
    intro π
    rw [← sum_sees hx, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold rate
    rw [show -1 * (v (π e) - v (π (e + 1))) = v (π (e + 1)) - v (π e) by ring, one_mul]
    split_ifs <;> ring
  simp only [e1]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, key 1 (Or.inl rfl), key (-1) (Or.inr rfl)]
  have : max (x : ℝ) 0 - max (-(x : ℝ)) 0 = x := by
    rcases le_total 0 (x : ℝ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have e2 : ∀ S : ℝ, (r.factorial : ℝ)⁻¹ * (((r : ℝ) - 1) / r * (max (x : ℝ) 0 * ((r.factorial : ℝ) / (r * (r - 1)) *
      (-(1 * r * S))) + max (-(x : ℝ)) 0 * ((r.factorial : ℝ) / (r * (r - 1)) * (-(-1 * r * S))))) =
      -((max (x : ℝ) 0 - max (-(x : ℝ)) 0) / r * S) := by
    intro S; field_simp; ring
  rw [e2, this]

/-- **Law of a letter**, for a test function. -/
theorem sum_rd (hr : 2 ≤ r) (η : ℝ) {v : Fin r → ℝ} (hv : ∑ j, v j = 0) (i : Fin r) {x y : ℤ} (hx : |x| ≤ N)
    (hy : |y| ≤ N) (f : Fin r → ℝ) :
    ∑ ω : Out r N, wt η v ω * f (rd i x y ω) = ∑ j, (1 - η * (y - x) * v j) / r * f j := by
  have hf0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  rw [sum_wt']
  simp only [rd_none, rd_some]
  have hne : ∀ e : Fin r, e + 1 ≠ e := by
    intro e h
    have h1 := congrArg Fin.val h
    rw [Fin.val_add] at h1
    have h2 : ((1 : Fin r) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [h2] at h1
    have h3 := e.2
    rcases Nat.lt_or_ge (e.1 + 1) r with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h1; omega
    · rw [show e.1 + 1 = r by omega, Nat.mod_self] at h1; omega
  have e1 : ∀ π : Equiv.Perm (Fin r), ∑ q : Fin r × Slot N, η * rate v π q.1 q.2 *
      (f (if q.1 = i ∧ Sees y q.2 then π (i + 1) else if q.1 + 1 = i ∧ Sees x q.2 then π q.1 else π i) - f (π i)) =
      η * (∑ s : Slot N, (if Sees y s then rate v π i s * (f (π (i + 1)) - f (π i)) else 0)) -
      η * ∑ s : Slot N, (if Sees x s then rate v π (i - 1) s * (f (π (i - 1 + 1)) - f (π (i - 1))) else 0) := by
    intro π
    rw [Fintype.sum_prod_type, mul_sum, mul_sum]
    have hi : i ≠ i - 1 := fun h => hne (i - 1) (by rw [sub_add_cancel]; exact h)
    rw [Fintype.sum_eq_add i (i - 1) hi]
    · refine (congrArg₂ (· + ·) ?_ ?_).trans (sub_eq_add_neg _ _).symm
      · refine sum_congr rfl fun s _ => ?_
        by_cases h : Sees y s
        · simp [h]; ring
        · simp [h, hne]
      · rw [← sum_neg_distrib]
        refine sum_congr rfl fun s _ => ?_
        by_cases h : Sees x s
        · simp [h, hi.symm]; ring
        · simp [h, hi.symm]
    · rintro e ⟨h1, h2⟩
      refine sum_eq_zero fun s _ => ?_
      have h3 : e + 1 ≠ i := fun h => h2 (by rw [← h, add_sub_cancel_right])
      simp [h1, h3]
  simp only [e1]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, mul_add, mul_sub, sum_perm_one]
  have h1 := edge_sum hr hv i hy f
  have h2 := edge_sum hr hv (i - 1) hx f
  rw [show ∀ A : ℝ, (r.factorial : ℝ)⁻¹ * (η * A) = η * ((r.factorial : ℝ)⁻¹ * A) from fun A => by ring, h1,
    show ∀ A : ℝ, (r.factorial : ℝ)⁻¹ * (η * A) = η * ((r.factorial : ℝ)⁻¹ * A) from fun A => by ring, h2]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have e3 : ∑ j, (1 - η * (y - x) * v j) / r * f j = (∑ j, f j) / r - η * (y - x) / r * ∑ j, v j * f j := by
    rw [sum_div, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by field_simp
  rw [e3]
  field_simp
  ring

end Packets
