module

public import Alspach.DeanHam

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph

/-! ## Coordinates -/

section Coord
variable (m x : ℕ) [NeZero m] [NeZero x]

/-- Dean's vertex `i_j = i x + j`. -/
def pt (i : ZMod m) (j : ℕ) : ZMod (m * x) := ((i.val * x + j : ℕ) : ZMod (m * x))

/-- The column of a vertex. -/
def colm (v : ZMod (m * x)) : ZMod m := ((v.val / x : ℕ) : ZMod m)

/-- The row of a vertex. -/
def row (v : ZMod (m * x)) : ℕ := v.val % x

variable {m x}

theorem x_pos : 0 < x := Nat.pos_of_ne_zero (NeZero.ne x)

theorem lt_mx {i j : ℕ} (hi : i < m) (hj : j < x) : i * x + j < m * x := by
  have h1 : (i + 1) * x ≤ m * x := Nat.mul_le_mul_right x hi
  have h2 : (i + 1) * x = i * x + x := by ring
  omega

theorem val_pt (i : ZMod m) {j : ℕ} (hj : j < x) : (pt m x i j).val = i.val * x + j :=
  ZMod.val_natCast_of_lt (lt_mx (ZMod.val_lt i) hj)

theorem row_pt (i : ZMod m) {j : ℕ} (hj : j < x) : row m x (pt m x i j) = j := by
  rw [row, val_pt i hj, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem colm_pt (i : ZMod m) {j : ℕ} (hj : j < x) : colm m x (pt m x i j) = i := by
  rw [colm, val_pt i hj]
  have : (i.val * x + j) / x = i.val := by
    rw [add_comm, Nat.add_mul_div_right _ _ x_pos, Nat.div_eq_of_lt hj, zero_add]
  rw [this, ZMod.natCast_zmod_val]

theorem row_lt (v : ZMod (m * x)) : row m x v < x := Nat.mod_lt _ x_pos

theorem pt_colm_row (v : ZMod (m * x)) : pt m x (colm m x v) (row m x v) = v := by
  unfold pt colm row
  have hlt : v.val / x < m :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt v) (Nat.mul_comm m x))
  rw [ZMod.val_natCast_of_lt hlt, Nat.div_add_mod', ZMod.natCast_zmod_val]

theorem natCast_eq_mx {A B : ℕ} (j : ℕ) (h : (A : ZMod m) = (B : ZMod m)) :
    ((A * x + j : ℕ) : ZMod (m * x)) = ((B * x + j : ℕ) : ZMod (m * x)) := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.ModEq.mul_right' x (h : Nat.ModEq m A B)).add_right j

theorem pt_add (i : ZMod m) (s j : ℕ) :
    pt m x (i + (s : ZMod m)) j = pt m x i j + ((s * x : ℕ) : ZMod (m * x)) := by
  unfold pt
  rw [natCast_eq_mx (B := i.val + s) j (by
    rw [ZMod.natCast_zmod_val]; push_cast; rw [ZMod.natCast_zmod_val])]
  push_cast; ring

theorem pt_sub (i : ZMod m) (s j : ℕ) :
    pt m x (i - (s : ZMod m)) j = pt m x i j - ((s * x : ℕ) : ZMod (m * x)) := by
  have h := pt_add (x := x) (i - (s : ZMod m)) s j
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem pt_succ (i : ZMod m) (j : ℕ) : pt m x i j + 1 = pt m x i (j + 1) := by
  unfold pt; push_cast; ring

theorem pt_pred (i : ZMod m) {j : ℕ} (hj : 0 < j) : pt m x i j - 1 = pt m x i (j - 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← pt_succ]; ring

theorem pt_pred_zero (i : ZMod m) : pt m x i 0 - 1 = pt m x (i - 1) (x - 1) := by
  have h1 : pt m x (i - ((1 : ℕ) : ZMod m)) (x - 1) =
      pt m x (i - ((1 : ℕ) : ZMod m)) 0 + ((x - 1 : ℕ) : ZMod (m * x)) := by
    unfold pt; rw [Nat.add_zero, Nat.cast_add]
  rw [show (i - 1 : ZMod m) = i - ((1 : ℕ) : ZMod m) by simp, h1, pt_sub,
    Nat.cast_pred x_pos]
  push_cast; ring

/-- A column given by a natural number below `m`. -/
theorem pt_natCast {c : ℕ} (hc : c < m) (j : ℕ) :
    pt m x (c : ZMod m) j = ((c * x + j : ℕ) : ZMod (m * x)) := by
  unfold pt; rw [ZMod.val_natCast_of_lt hc]

end Coord

/-! ## Parameters, directions -/

/-- Dean's standing assumptions on `⟨{1, px, qx}⟩_{mx}`, after translating the W-path to `c = q`. -/
structure Hyp (m x p q : ℕ) : Prop where
  p_pos : 0 < p
  p_lt_q : p < q
  two_q_lt : 2 * q < m
  /-- For `x = 1` the generator `1` must differ from `p` (6-regular). -/
  two_le_p : x = 1 → 2 ≤ p

section Dirs
variable (m x p q : ℕ) [NeZero m] [NeZero x]

/-- The three forward differences `1, px, qx`. -/
def δf (t : Fin 3) : ZMod (m * x) :=
  ![1, ((p * x : ℕ) : ZMod (m * x)), ((q * x : ℕ) : ZMod (m * x))] t

/-- The six differences: `(t, false)` is `+δf t`, `(t, true)` is `-δf t`. -/
def δ (d : Fin 3 × Bool) : ZMod (m * x) := if d.2 then -δf m x p q d.1 else δf m x p q d.1

/-- The opposite direction. -/
def opp (d : Fin 3 × Bool) : Fin 3 × Bool := (d.1, !d.2)

variable {m x p q}

theorem δ_opp (d : Fin 3 × Bool) : δ m x p q (opp d) = -δ m x p q d := by
  obtain ⟨t, b⟩ := d
  cases b <;> simp [δ, opp]

theorem ne_neg_of_sum {a b : ℕ} (h0 : 0 < a + b) (hlt : a + b < m * x) :
    (a : ZMod (m * x)) ≠ -(b : ZMod (m * x)) := by
  intro h
  have h2 : ((a + b : ℕ) : ZMod (m * x)) = ((0 : ℕ) : ZMod (m * x)) := by
    push_cast; rw [h]; ring
  have := eq_of_natCast_eq hlt (NeZero.pos (m * x)) h2
  omega

theorem facts (h : Hyp m x p q) : 1 < p * x ∧ p * x < q * x ∧ 2 * (q * x) < m * x := by
  have hx := x_pos (x := x)
  obtain ⟨hp, hpq, hqm, h2⟩ := h
  refine ⟨?_, Nat.mul_lt_mul_of_pos_right hpq hx, ?_⟩
  · rcases Nat.lt_or_ge 1 x with hx1 | hx1
    · calc 1 < x := hx1
        _ ≤ p * x := Nat.le_mul_of_pos_left x hp
    · have : x = 1 := by omega
      subst this; have := h2 rfl; omega
  · rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hqm hx

/-- The three forward differences as natural numbers. -/
def a3 (x p q : ℕ) (t : Fin 3) : ℕ := ![1, p * x, q * x] t

theorem δf_eq_cast (t : Fin 3) : δf m x p q t = ((a3 x p q t : ℕ) : ZMod (m * x)) := by
  fin_cases t <;> simp [δf, a3]

theorem a3_facts (h : Hyp m x p q) (t t' : Fin 3) :
    0 < a3 x p q t ∧ a3 x p q t + a3 x p q t' < m * x ∧ (a3 x p q t = a3 x p q t' → t = t') := by
  obtain ⟨h1, h2, h3⟩ := facts h
  have := h.p_lt_q
  have := h.two_le_p
  have hx := x_pos (x := x)
  have hqx : 0 < q * x := Nat.mul_pos (by have := h.p_pos; omega) hx
  have hpx : 0 < p * x := Nat.mul_pos h.p_pos hx
  have v : ∀ t : Fin 3, (t = 0 ∧ a3 x p q t = 1) ∨ (t = 1 ∧ a3 x p q t = p * x) ∨
      (t = 2 ∧ a3 x p q t = q * x) := by
    intro t; fin_cases t <;> simp [a3]
  rcases v t with ⟨rt, ht⟩ | ⟨rt, ht⟩ | ⟨rt, ht⟩ <;>
    rcases v t' with ⟨rt', ht'⟩ | ⟨rt', ht'⟩ | ⟨rt', ht'⟩ <;> rw [ht, ht'] <;> subst rt rt' <;>
    exact ⟨by omega, by omega, fun he => by first | rfl | exact absurd he (by omega)⟩

theorem δf_ne_δf (h : Hyp m x p q) {t t' : Fin 3} (he : δf m x p q t = δf m x p q t') :
    t = t' := by
  rw [δf_eq_cast, δf_eq_cast] at he
  obtain ⟨-, h1, -⟩ := a3_facts h t t
  obtain ⟨-, h2, h3⟩ := a3_facts h t' t'
  exact (a3_facts h t t').2.2 (eq_of_natCast_eq (by omega) (by omega) he)

theorem δf_ne_neg (h : Hyp m x p q) (t t' : Fin 3) : δf m x p q t ≠ -δf m x p q t' := by
  rw [δf_eq_cast, δf_eq_cast]
  obtain ⟨h0, h1, -⟩ := a3_facts h t t'
  exact ne_neg_of_sum (by omega) h1

theorem δ_injective (h : Hyp m x p q) : Function.Injective (δ m x p q) := by
  rintro ⟨t, b⟩ ⟨t', b'⟩ he
  cases b <;> cases b' <;> simp only [δ, if_true, if_false, Bool.false_eq_true] at he
  · rw [δf_ne_δf h he]
  · exact absurd he (δf_ne_neg h t t')
  · exact absurd he.symm (δf_ne_neg h t' t)
  · rw [δf_ne_δf h (neg_injective he)]

theorem δ_ne_zero (h : Hyp m x p q) (d : Fin 3 × Bool) : δ m x p q d ≠ 0 := by
  intro h0
  have h1 : δ m x p q d = δ m x p q (opp d) := by rw [δ_opp, h0, neg_zero]
  have := congrArg Prod.snd (δ_injective h h1)
  simp [opp] at this

end Dirs

end Dean
end Alspach
