module

public import Myers.Mixed

@[expose] public section

/-! The dual bound without integrals. With `K` a finite sum of indicator functions of rectangles, every
area in this bound is a finite sum of products `min x R_j * min y R_{h-j}`. Everything is rational. -/
open Finset
namespace Myers
set_option linter.all false

theorem Pit_eq_sum (s : ℕ) (f : ℕ → ℕ) (h : ℕ) : P^[s] f h = ∑ j ∈ range (h + 1), w s j * f (h - j) := by
  induction s generalizing h with
  | zero => rw [sum_eq_single 0] <;> simp +contextual [w]
  | succ s ih =>
    rw [Function.iterate_succ_apply', P]
    simp only [ih, w_succ, P, sum_mul]
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun a _ => ⟨h - (a.1 - a.2), a.2⟩) (fun a _ => ⟨h - (a.1 - a.2), a.2⟩) ?_ ?_ ?_ ?_ ?_
    · simp; omega
    · simp; omega
    · rintro ⟨a, b⟩ hh; simp at hh ⊢; omega
    · rintro ⟨a, b⟩ hh; simp at hh ⊢; omega
    · rintro ⟨a, b⟩ hh; simp at hh ⊢; left; congr 1; omega

theorem R_sub (s j : ℕ) : R s (j + 1) = R s j + w s (j + 1) := by unfold R; rw [w_succ, P_succ]
theorem R_mono (s) : Monotone (R s) := w_mono s

/-- `δ_j(u)`: the part of `[0,u]` of rank `j` -/
def dl (s : ℕ) (u : ℚ) : ℕ → ℚ
  | 0 => min u (R s 0)
  | j + 1 => min u (R s (j + 1)) - min u (R s j)
theorem dl_sum (s u m) : ∑ j ∈ range (m + 1), dl s u j = min u (R s m) := by
  induction m with
  | zero => simp [dl]
  | succ m ih => rw [sum_range_succ, ih, dl]; ring
theorem dl_nonneg {s u} (hu : 0 ≤ u) (j) : 0 ≤ dl s u j := by
  cases j with
  | zero => exact le_min hu (Nat.cast_nonneg _)
  | succ j => exact sub_nonneg.2 (min_le_min_left _ (by exact_mod_cast R_mono s (Nat.le_succ j)))
theorem dl_le {s u} (j) : dl s u j ≤ w s j := by
  cases j with
  | zero =>
    have : w s 0 = R s 0 := by unfold R; rw [w_succ, P_zero]
    rw [this]; exact min_le_right _ _
  | succ j =>
    have h : (R s (j+1) : ℚ) = R s j + w s (j+1) := by exact_mod_cast R_sub s j
    have h0 : (0 : ℚ) ≤ w s (j+1) := Nat.cast_nonneg _
    change min u (R s (j+1) : ℚ) - min u (R s j) ≤ _
    rw [h]
    rcases le_total u (R s j) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
    · rw [min_eq_right h1]; linarith [min_le_right u ((R s j : ℚ) + w s (j+1))]

/-- `Z(x,y)`: odd kernel `(h+1-r-r')₊ = #{j | r ≤ j, r' ≤ h-j}` -/
def Zo (s h : ℕ) (x y : ℚ) : ℚ := ∑ j ∈ range (h + 1), min x (R s j) * min y (R s (h - j))
/-- `Z(x,y)`: even kernel `1{r+r' ≤ h}` -/
def Ze (s h : ℕ) (x y : ℚ) : ℚ := ∑ j ∈ range (h + 1), dl s x j * min y (R s (h - j))

theorem Zo_dl (s h : ℕ) (g : ℕ → ℚ) (x : ℚ) :
    ∑ j ∈ range (h + 1), dl s x j * ∑ i ∈ range (h - j + 1), g i = ∑ i ∈ range (h + 1), min x (R s (h - i)) * g i := by
  simp only [mul_sum, ← dl_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2, a.1⟩) (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

/-- lower bound of a sum of positive parts by the part of `[0,u]` -/
theorem pos_part_bound {s h : ℕ} {u y : ℚ} (hu : 0 ≤ u) (hy : 0 ≤ y) (L : ℕ → ℚ) :
    ∑ j ∈ range (h + 1), dl s u j * L j - u * y ≤ ∑ j ∈ range (h + 1), (w s j : ℚ) * max (L j - y) 0 := by
  have h1 : ∑ j ∈ range (h + 1), dl s u j * y ≤ u * y := by
    rw [← sum_mul, dl_sum]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hy
  have h2 : ∑ j ∈ range (h + 1), dl s u j * (L j - y) ≤ ∑ j ∈ range (h + 1), (w s j : ℚ) * max (L j - y) 0 :=
    sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (le_max_left _ _) (dl_nonneg hu j)).trans
      (mul_le_mul_of_nonneg_right (dl_le j) (le_max_right _ _))
  simp only [mul_sub, sum_sub_distrib] at h2; linarith

theorem cast_tsub (a b : ℕ) : ((a - b : ℕ) : ℚ) = max ((a : ℚ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left]; exact sub_nonneg.2 (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right] <;> simp; exact_mod_cast h
theorem sub_min (r x : ℚ) : max (r - x) 0 = r - min x r := by
  rcases le_total x r with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

variable (s h : ℕ)
def Uo (x : ℚ) := Zo s h x (R s h)
def Ue (x : ℚ) := Ze s h x (R s h)
/-- `F_t(a,b)` -/
def Fo (t a b : ℚ) := Uo s h t + (Uo s h (a-t) - Zo s h (a-t) b) + (Uo s h (b-t) - Zo s h (b-t) a) - Uo s h (a+b)
def Fe (t a b : ℚ) := Ue s h t + (Ue s h (a-t) - Ze s h (a-t) b) + (Ue s h (b-t) - Ze s h (b-t) a) - Ue s h (a+b)

theorem Uo_eq (x) : Uo s h x = ∑ i ∈ range (h + 1), min x (R s (h - i)) * R s i := by
  unfold Uo Zo
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [show h + 1 - 1 - j = h - j by omega, show h - (h - j) = j by omega]
  congr 1; exact min_eq_right (by exact_mod_cast R_mono s (by omega))
theorem Ue_eq (x) : Ue s h x = ∑ j ∈ range (h + 1), dl s x j * R s (h - j) := by
  unfold Ue Ze
  refine sum_congr rfl fun j _ => ?_
  congr 1; exact min_eq_right (by exact_mod_cast R_mono s (Nat.sub_le _ _))
theorem Ze_symm (x y : ℚ) : Ze s h x y = Ze s h y x := by
  have e : ∀ x y : ℚ, Ze s h x y = ∑ a ∈ (range (h + 1)).sigma (fun j => range (h - j + 1)), dl s x a.1 * dl s y a.2 := by
    intro x y
    rw [sum_sigma]
    exact sum_congr rfl fun j _ => by simp only; rw [← mul_sum, dl_sum]
  rw [e, e]
  refine sum_bij' (fun a _ => ⟨a.2, a.1⟩) (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_ ?_
  · simp; omega
  · simp; omega
  · simp
  · simp
  · intros; exact mul_comm _ _

/-- `H(x,y) ≥ A(u,x) - u y`, odd case -/
theorem Hodd_ge {u : ℚ} (hu : 0 ≤ u) (x y : ℕ) : Uo s h u - Zo s h u x - u * y ≤ Hodd s x y h := by
  have e : (Hodd s x y h : ℚ) = ∑ j ∈ range (h + 1), (w s j : ℚ) * max ((∑ i ∈ range (h - j + 1), ((R s i : ℚ) - min (x:ℚ) (R s i))) - y) 0 := by
    rw [Hodd, Pit_eq_sum]; push_cast [cast_tsub, P, sub_min]; rfl
  rw [e]
  refine le_trans (le_of_eq ?_) (pos_part_bound hu (Nat.cast_nonneg y) _)
  rw [Zo_dl]; simp only [mul_sub, sum_sub_distrib, Uo_eq]
  congr 2; unfold Zo
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [show h + 1 - 1 - j = h - j by omega, show h - (h - j) = j by omega]
/-- `H(x+y) ≥ A(u,x) - u y`, even case -/
theorem Heven_ge {u : ℚ} (hu : 0 ≤ u) (x y : ℕ) :
    Ue s h u - Ze s h u x - u * y ≤ (P^[s] (fun r => R s r - (x + y)) h : ℕ) := by
  have e : ((P^[s] (fun r => R s r - (x + y)) h : ℕ) : ℚ) = ∑ j ∈ range (h + 1), (w s j : ℚ) * max ((R s (h-j) : ℚ) - x - y) 0 := by
    rw [Pit_eq_sum]; push_cast [cast_tsub]
    simp only [sub_sub]
  have e2 : ∀ j, max ((R s (h-j) : ℚ) - min (x:ℚ) (R s (h-j)) - y) 0 = max ((R s (h-j) : ℚ) - x - y) 0 := fun j => by
    have hy : (0:ℚ) ≤ y := Nat.cast_nonneg _
    rcases le_total (x:ℚ) (R s (h-j)) with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, max_eq_right (by linarith), max_eq_right (by linarith)]
  rw [e]
  refine le_trans (le_of_eq ?_) ((pos_part_bound hu (Nat.cast_nonneg y) (fun j => (R s (h-j) : ℚ) - min (x:ℚ) (R s (h-j)))).trans (le_of_eq (sum_congr rfl fun j _ => by rw [e2])))
  simp only [mul_sub, sum_sub_distrib, Ue_eq]; rfl

theorem Uo_top : Uo s h (R s h) = w (2*s+2) h := by
  have := Pit_eq_sum (s+1) (w (s+1)) h
  rw [Pit_w, show s + 1 + (s+1) = 2*s+2 by ring] at this
  rw [this, Uo_eq]; push_cast
  refine sum_congr rfl fun j hj => ?_
  rw [min_eq_right (by exact_mod_cast R_mono s (Nat.sub_le _ _))]; exact mul_comm _ _
/-- `H(x,0) = D - U(x)`, odd case -/
theorem Hodd_zero (x : ℕ) : (Hodd s x 0 h : ℚ) = w (2*s+2) h - Uo s h x := by
  rw [show Hodd s x 0 h = P^[s+1] (fun r => R s r - x) h by simp [Hodd], Pit_eq_sum, ← Uo_top, Uo_eq, Uo_eq, ← sum_sub_distrib]
  push_cast [cast_tsub, sub_min]
  refine sum_congr rfl fun j hj => ?_
  rw [min_eq_right (a := (R s h : ℚ)) (by exact_mod_cast R_mono s (Nat.sub_le _ _))]
  change (R s j : ℚ) * _ = _; ring

/-- Odd case. `F_t(a,b) ≥ 0` for one `t` gives the four-variable inequality for all `c, d`. -/
theorem dual_odd {a b : ℕ} {t : ℚ} (h0 : 0 ≤ t) (hb : t ≤ b) (ha : t ≤ a) (hF : 0 ≤ Fo s h t a b) (c d : ℕ) :
    w (2*s+2) h ≤ a*c + b*d + Hodd s (a+b) 0 h + Hodd s 0 (c+d) h + Hodd s a d h + Hodd s b c h := by
  have h1 := Hodd_zero s h (a+b)
  have h2 := Hodd_ge s h h0 0 (c+d)
  have h3 := Hodd_ge s h (sub_nonneg.2 ha) b c
  have h4 := Hodd_ge s h (sub_nonneg.2 hb) a d
  have h5 : Zo s h t (0:ℕ) = 0 := by simp [Zo]
  unfold Fo at hF
  push_cast at *
  have : (w (2*s+2) h : ℚ) ≤ a*c + b*d + Hodd s (a+b) 0 h + Hodd s 0 (c+d) h + Hodd s a d h + Hodd s b c h := by linarith
  exact_mod_cast this

theorem Ue_top : Ue s h (R s h) = w (2*s+1) h := by
  have := Pit_eq_sum s (w (s+1)) h
  rw [Pit_w, show s + (s+1) = 2*s+1 by ring] at this
  rw [this, Ue_eq]; push_cast
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  congr 1
  rcases j with _ | j
  · have : w s 0 = R s 0 := by unfold R; rw [w_succ, P_zero]
    rw [dl, this, min_eq_right]; exact_mod_cast R_mono s (Nat.zero_le _)
  · rw [dl, min_eq_right (by exact_mod_cast R_mono s (by omega)), min_eq_right (by exact_mod_cast R_mono s (by omega))]
    have : (R s (j+1) : ℚ) = R s j + w s (j+1) := by exact_mod_cast R_sub s j
    rw [this]; ring

/-- Even case. The symmetric use of `H(a+b)` is one more instance of the same bound. -/
theorem dual_even {a b : ℕ} {t : ℚ} (h0 : 0 ≤ t) (hb : t ≤ b) (ha : t ≤ a) (hF : 0 ≤ Fe s h t a b) (c d : ℕ) :
    w (2*s+1) h ≤ a*c + b*d + P^[s] (fun r => R s r - (a+b)) h + P^[s] (fun r => R s r - (c+d)) h
      + P^[s] (fun r => R s r - (a+d)) h + P^[s] (fun r => R s r - (b+c)) h := by
  have hMe : (0:ℚ) ≤ R s h := Nat.cast_nonneg _
  have h1 := Heven_ge s h hMe (a+b) 0
  have h2 := Heven_ge s h h0 0 (c+d)
  have h3 := Heven_ge s h (sub_nonneg.2 ha) b c
  have h4 := Heven_ge s h (sub_nonneg.2 hb) a d
  have h5 : Ze s h t (0:ℕ) = 0 := by simp [Ze]
  -- symmetry `Z(M,x) = Z(x,M) = U(x)`
  have h6 : Ze s h (R s h) (a+b:ℕ) = Ue s h (a+b:ℕ) := Ze_symm s h _ _
  rw [Ue_top, h6] at h1
  unfold Fe at hF
  push_cast at *
  simp only [zero_add, add_zero, mul_zero, sub_zero] at *
  have : (w (2*s+1) h : ℚ) ≤ a*c + b*d + (P^[s] (fun r => R s r - (a+b)) h : ℕ) + (P^[s] (fun r => R s r - (c+d)) h : ℕ)
      + (P^[s] (fun r => R s r - (a+d)) h : ℕ) + (P^[s] (fun r => R s r - (b+c)) h : ℕ) := by linarith
  exact_mod_cast this
end Myers
