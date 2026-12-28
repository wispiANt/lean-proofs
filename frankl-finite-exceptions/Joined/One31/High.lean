module

public import Mathlib.Analysis.Real.Sqrt
public import Joined.One31.Num

@[expose] public section

open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {V U P W : Finset ℕ} {F : Finset ℕ → ℝ} {u l a b v w : ℕ} {q : ℝ}

/-- the remainder, with the norm of the part orthogonal to the linear functions (`LastStretch.rest_small` without the
last step) -/
theorem rest_small' (hu : 0 < u) (hl : 3 ≤ l) (hV : V.card = l * u) (f : Finset ℕ → ℝ) :
    ((l:ℝ) - 1) ^ 4 * avg V u (fun B => avg (V \ B) u (rest V u f) ^ 2) ≤ avg V u (fun A => rest V u f A ^ 2) := by
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast hl
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hlt : u < V.card := by rw [hV]; nlinarith
  have h1 := var_disj2 (V := V) (a := u) (b := u) hu (by rw [hV]; nlinarith) (by rw [hV]; nlinarith)
    _ (rest_null hu hlt f)
  have h4 : 0 ≤ avg V u (fun A => rest V u f A ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h5 : 0 ≤ avg V u (fun B => avg (V \ B) u (rest V u f) ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  rw [hV] at h1
  push_cast at h1
  set X := avg V u (fun B => avg (V \ B) u (rest V u f) ^ 2)
  set Y := avg V u (fun A => rest V u f A ^ 2)
  obtain hu1 | hu1 := hu'.eq_or_lt
  · rw [← hu1] at h1
    have e : ((l:ℝ) * 1 - 1) * (l*1-1-1) * ((l*1-1) * (l*1-1-1)) * X ≤ 0 := by linarith
    have p : 0 < ((l:ℝ) * 1 - 1) * (l*1-1-1) * ((l*1-1) * (l*1-1-1)) := by
      have : (0:ℝ) < l * 1 - 1 := by linarith
      have : (0:ℝ) < l * 1 - 1 - 1 := by linarith
      positivity
    have : X ≤ 0 := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos p hn]
    have : X = 0 := le_antisymm this h5
    rw [this, mul_zero]; exact h4
  · have q1 : 0 ≤ ((l:ℝ)-1) * (u - 1) := by apply mul_nonneg <;> linarith
    have q2 : ((l:ℝ)-1) * (u-1) ≤ l * u - u - 1 := by nlinarith
    have q3 : (0:ℝ) < u * (u-1) := by apply mul_pos <;> linarith
    have q4 : ((l:ℝ)-1)^4 * (u * (u-1))^2 ≤ (l*u-u) * (l*u-u-1) * ((l*u-u) * (l*u-u-1)) := by
      have e1 : ((l:ℝ)-1)^4 * (u * (u-1))^2 = (((l:ℝ)-1) * u)^2 * (((l:ℝ)-1) * (u - 1))^2 := by ring
      have e2 : ((l:ℝ)*u-u) * (l*u-u-1) * ((l*u-u) * (l*u-u-1)) = (((l:ℝ)-1) * u)^2 * (l*u-u-1)^2 := by ring
      rw [e1, e2]; gcongr
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((u:ℝ) * (u-1))^2)
    calc ((u:ℝ) * (u-1))^2 * (((l:ℝ)-1)^4 * X) = ((l:ℝ)-1)^4 * (u * (u-1))^2 * X := by ring
      _ ≤ (l*u-u) * (l*u-u-1) * ((l*u-u) * (l*u-u-1)) * X := by gcongr
      _ ≤ u * (u - 1) * (u * (u - 1)) * Y := h1
      _ = _ := by ring

section
variable (r : Rate l q) (g : Gr V (l+1) u v w)
include r g

/-- second moments of the linear part and of the remainder -/
theorem moments (hF01 : ∀ A, F A = 0 ∨ F A = 1) :
    avg V u (fun P => part V u F P ^ 2) ≤ avg V u F ∧
      avg V u (fun P => rem V u F P ^ 2) ≤ q^4 * (avg V u F - avg V u (fun P => part V u F P ^ 2)) := by
  have h1 := pythagoras g.hu (uV' r g) F
  have e : avg V u (fun P => F P ^ 2) = avg V u F := avg_congr fun A _ _ => by
    rcases hF01 A with h | h <;> rw [h] <;> norm_num
  rw [e] at h1
  change _ = _ + avg V u (fun P => part V u F P ^ 2) + _ at h1
  have h2 : 0 ≤ avg V u (fun A => rest V u F A ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h3 := sq_nonneg (avg V u F)
  refine ⟨by linarith, ?_⟩
  have h4 := rest_small' g.hu g.hl g.hV F
  have e : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  rw [e] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (by have := r.q0; positivity : 0 ≤ q ^ 4)
  have e2 : q ^ 4 * ((l:ℝ) ^ 4 * avg V u (fun B => avg (V \ B) u (rest V u F) ^ 2)) =
      ((l:ℝ) * q) ^ 4 * avg V u (fun P => rem V u F P ^ 2) := by unfold rem; ring
  rw [e2, r.lq, one_pow, one_mul] at h5
  exact h5.trans (mul_le_mul_of_nonneg_left (by linarith) (by have := r.q0; positivity))

/-- size of the coefficients -/
theorem coef_le (hF0 : ∀ A, 0 ≤ F A) (hF : Inc V F) (hH : avg V u F ≤ 0.076) (hβ : ld V u F ≤ 0.225) :
    ∀ i ∈ V, |coef V u F i| ≤ (1 + q) * (0.225 - avg V u F) := by
  intro i hi
  have h0 : 0 ≤ avg V u F := avg_nonneg fun A _ _ => hF0 A
  have a1 : 0 ≤ deg V u F i := avg_nonneg fun _ _ _ => hF0 _
  have a2 : deg V u F i ≤ 0.225 := by
    refine le_trans ?_ hβ
    rcases eq_or_ne i v with rfl | hne
    · rw [g.ld_eq]; rfl
    · have : i < v := g.v_top ▸ lt_top (V := V) (mem_erase.mpr ⟨g.v_top ▸ hne, hi⟩)
      rw [g.ld_eq]
      exact deg_mono hF hi g.v_mem this (by have := uV r g; have := g.hu; omega)
  have a3 : |deg V u F i - avg V u F| ≤ 0.225 - avg V u F := abs_le.mpr ⟨by norm_num at *; linarith, by linarith⟩
  have hu := g.uR; have hl := r.lR; have hq := r.q0
  have hc := g.cR
  push_cast at hc
  have a4 : (0:ℝ) < V.card - u := by rw [hc]; nlinarith
  have a5 : 0 ≤ ((V.card:ℝ) - 1) / (V.card - u) := div_nonneg (by linarith) a4.le
  have a6 : ((V.card:ℝ) - 1) / (V.card - u) ≤ 1 + q := by
    rw [div_le_iff₀ a4, hc]
    have : (1 + q) * (((l:ℝ)+1) * u - u) = l * u + (l * q) * u := by ring
    rw [this, r.lq]; linarith
  unfold coef
  rw [abs_mul, abs_of_nonneg a5]
  exact mul_le_mul a6 a3 (abs_nonneg _) (by linarith)

/-- the fourth moment of the linear part -/
theorem fourth' (hF0 : ∀ A, 0 ≤ F A) (hF : Inc V F) (hH : avg V u F ≤ 0.076) (hβ : ld V u F ≤ 0.225) :
    avg V u (fun P => part V u F P ^ 4) ≤ ((14/13)^3 * (0.225 - avg V u F)^2 +
      3 * (14/13)^2 * avg V u (fun P => part V u F P ^ 2)) * avg V u (fun P => part V u F P ^ 2) := by
  have hbig := g.big
  have h1 := fourth (V := V) (a := u) (by omega) g.hu (coef_sum g.hu (uV r g) F) (coef_le r g hF0 hF hH hβ)
  change _ * avg V u (fun P => part V u F P ^ 4) ≤ (_ + 3 * avg V u (fun P => part V u F P ^ 2)) *
    avg V u (fun P => part V u F P ^ 2) at h1
  have hu := g.uR; have hq := r.q0; have hq1 := r.q_small; have hl := r.lR
  have hc := g.cR
  push_cast at hc
  have e : (1 + q) * (1 - pi1 u V.card) = 1 := by
    unfold pi1; rw [hc, r.hq]; field_simp; ring
  have hs : 0 ≤ avg V u (fun P => part V u F P ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  set p := 1 - pi1 u V.card
  set L4 := avg V u (fun P => part V u F P ^ 4)
  set s2 := avg V u (fun P => part V u F P ^ 2)
  set y := 0.225 - avg V u F
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1+q))
  have e1 : (1+q)^2 * (p^2 * L4) = ((1+q)*p)^2 * L4 := by ring
  have e2 : (1+q)^2 * ((p * ((1+q) * y)^2 + 3 * s2) * s2) = (((1+q) * p) * (1+q)^3 * y^2 + 3 * (1+q)^2 * s2) * s2 := by ring
  rw [e1, e2, e, one_pow, one_mul, one_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hs)
  have h3 : 1 + q ≤ 14/13 := by linarith
  have h4 : 0 ≤ 1 + q := by linarith
  gcongr
end

/-- the linear part of an indicator: `Fine` holds -/
theorem fine_part (r : Rate l q) (g : Gr V (l+1) u v w) (hF01 : ∀ A, F A = 0 ∨ F A = 1) (hF : Inc V F)
    (hH : avg V u F ≤ 0.076) (hβ : ld V u F ≤ 0.225) :
    Fine (avg V u F) (avg V u (fun P => part V u F P ^ 2)) (avg V u (fun P => max (part V u F P) 0)) := by
  have hF0 : ∀ A, 0 ≤ F A := fun A => by rcases hF01 A with h | h <;> rw [h]; norm_num
  have hs : 0 ≤ avg V u (fun P => part V u F P ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h0 : 0 ≤ avg V u F := avg_nonneg fun A _ _ => hF0 A
  refine fine h0 hH hs (moments r g hF01).1 ?_ (fourth' r g hF0 hF hH hβ)
  intro y hy
  have e1 : 2 * avg V u (fun P => max (part V u F P) 0) = avg V u (fun P => |part V u F P|) := by
    have := avg_part r g (F := F)
    have e : avg V u (fun P => |part V u F P|) = avg V u (fun P => 2 * max (part V u F P) 0 - part V u F P) := by
      refine avg_congr fun A _ _ => ?_
      rcases le_total 0 (part V u F A) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    rw [e, avg_sub, avg_mul_left]
    change _ = _ - avg V u (part V u F)
    rw [this]; ring
  have e2 : avg V u (fun P => F P * part V u F P) = avg V u (fun P => part V u F P ^ 2) := by
    rw [avg_mul_part r g F F]; exact avg_congr fun _ _ _ => (pow_two _).symm
  have e3 : avg V u (fun P => 4.5 * part V u F P ^ 2 - 13.5 * part V u F P ^ 4 +
      F P * ((1 - 9*y + 54*y^3) * part V u F P - (-4.5*y^2 + 40.5*y^4))) =
      4.5 * avg V u (fun P => part V u F P ^ 2) - 13.5 * avg V u (fun P => part V u F P ^ 4) +
        ((1 - 9*y + 54*y^3) * avg V u (fun P => part V u F P ^ 2) - (-4.5*y^2 + 40.5*y^4) * avg V u F) := by
    rw [← e2, avg_congr (g := fun P => 4.5 * part V u F P ^ 2 - 13.5 * part V u F P ^ 4 +
      ((1 - 9*y + 54*y^3) * (F P * part V u F P) - (-4.5*y^2 + 40.5*y^4) * F P)) fun _ _ _ => by ring,
      avg_add, avg_sub, avg_sub, avg_mul_left, avg_mul_left, avg_mul_left, avg_mul_left, e2]
  rw [e1, ← e3]
  exact avg_mono fun P _ _ => tangent hy (hF01 P) (x := part V u F P)

/-- the bad event: after the removal the acceptance through the last point is below `0.456` -/
noncomputable def bad (V : Finset ℕ) (u : ℕ) (F : Finset ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ind (P.card = u ∧ 0.544 < ld (V \ P) u F)

theorem bad01 (P : Finset ℕ) : bad V u F P = 0 ∨ bad V u F P = 1 := by
  unfold bad
  by_cases e : P.card = u ∧ 0.544 < ld (V \ P) u F
  · exact .inr (ind_of e)
  · exact .inl (ind_not e)

theorem bad_anti (h : 2 * u ≤ V.card) (hF : Inc V F) : Inc V (fun P => -bad V u F P) := by
  intro P hP x hx y hy hyP hxy
  refine neg_le_neg ?_
  have hc : (insert y (P.erase x)).card = P.card := by
    rw [card_insert_of_notMem fun e => hyP (mem_of_mem_erase e), card_erase_add_one hx]
  unfold bad
  by_cases e : (insert y (P.erase x)).card = u ∧ 0.544 < ld (V \ insert y (P.erase x)) u F
  · have e1 : P.card = u := hc ▸ e.1
    rw [ind_of e, ind_of ⟨e1, e.2.trans_le (anti hF hP hx hy hyP hxy (by omega)).2⟩]
  · rw [ind_not e]; exact ind_nonneg _

theorem bad_le (r : Rate l q) (g : Gr V (l+1) u v w) (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) (hF : Inc V F)
    (hβ : ld V u F ≤ 0.225) : avg V u (bad V u F) ≤ 0.015 := by
  have hq := r.q0; have hq1 := r.q_small
  have h1 : avg V u (bad V u F) ≤ avg V u (fun P => ind (0.544 < ld (V \ P) u F)) := by
    refine avg_mono fun P _ _ => ?_
    unfold bad
    by_cases e : P.card = u ∧ 0.544 < ld (V \ P) u F
    · rw [ind_of e, ind_of e.2]
    · rw [ind_not e]; exact ind_nonneg _
  refine h1.trans (last_quad r g.hu hF0 hF1 (φ := fun y => ind (0.544 < y)) (x := 0.225) (fun m hm hm1 _ => ?_)
    u le_rfl V (by rw [g.hV]; ring) hF hβ)
  have a1 : 0 < 0.544 - m := by norm_num at *; linarith
  refine ⟨1 / (0.544 - m)^2, by positivity, fun y _ _ => ?_, ?_⟩
  · by_cases e : 0.544 < y
    · simp only [ind_of e]
      rw [div_mul_eq_mul_div, one_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ a1.le (by linarith) 2
    · simp only [ind_not e]; positivity
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have a2 : m - m^2 ≤ 1/4 := by nlinarith [sq_nonneg (m - 1/2)]
    have a3 : q^2 ≤ (1/13)^2 := pow_le_pow_left₀ hq.le hq1 2
    have a4 : (0.319:ℝ)^2 ≤ (0.544 - m)^2 := pow_le_pow_left₀ (by norm_num) (by norm_num at *; linarith) 2
    have a5 : 0 ≤ m - m^2 := by norm_num at *; nlinarith
    calc q^2 * (m - m^2) ≤ (1/13)^2 * (1/4) := mul_le_mul a3 a2 a5 (by norm_num)
      _ ≤ 0.015 * 0.319^2 := by norm_num
      _ ≤ _ := by linarith

end One31
