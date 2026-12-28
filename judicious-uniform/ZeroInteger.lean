module

public import SixZero

@[expose] public section

/-! Integer implementation of the conditional zero-index scan. All entries
have denominator Q. Costs and masses have denominators Q^4 and Q^2. -/
namespace TwoColours.Zero

structure ZRow where
  a : ℤ
  b : ℤ
  d : ℤ
  D : ℤ
  M : ℤ
  T : ℤ
  U : ℤ

namespace ZRow
variable {Q : ℕ} {u U₀ e : ℤ} {rows : List ZRow}

noncomputable def val (Q : ℕ) (w : ZRow) : Row :=
  ⟨w.a/Q,w.b/Q,w.d/Q,w.D/Q,w.M/Q,w.T/Q,w.U/Q⟩

def inc (w : ZRow) (Q : ℕ) (e u t : ℤ) :=
  let g := (w.M-u)*Q - max 0 (e-w.b)*w.T
  (max (g*w.d) (g*w.D) - (t-u)*w.d*Q)*(w.b-w.a)

def mass (w : ZRow) := w.d*(w.b-w.a)

def run (Q : ℕ) (u U₀ e : ℤ) (last : ℤ → ℤ) (x y : ℤ) : List ZRow → Bool
  | [] => decide (last U₀ + x - (U₀-u)*y*Q ≤ 0)
  | w::ws => decide (max 0 (w.inc Q e u w.U) + (last w.U+x-(w.U-u)*y*Q) ≤ 0) &&
      run Q u U₀ e last (x+w.inc Q e u u) (y+w.mass) ws

def check (Q : ℕ) (u U₀ : ℤ) : List ZRow → Bool
  | [] => true
  | w::ws => decide (w.M ≤ w.U) &&
      run Q u U₀ w.a (fun t => max 0 (w.inc Q w.a u t)) 0 0 ws && check Q u U₀ ws

lemma mass_val (w : ZRow) :
    (w.val Q).mass = (w.mass:ℝ)/(Q:ℝ)^2 := by
  simp only [Row.mass,val,mass,Int.cast_mul,Int.cast_sub]
  ring

lemma inc_val (hq : 0 < (Q:ℝ)) (w : ZRow) (e u t : ℤ) :
    (w.val Q).increment (e/Q) (u/Q) (t/Q) = (w.inc Q e u t:ℝ)/(Q:ℝ)^4 := by
  let g : ℝ := (w.M-u:ℝ)*Q - max 0 (e-w.b:ℝ)*w.T
  have he : (w.M:ℝ)/Q-u/Q-max (0:ℝ) (e/Q-w.b/Q)*(w.T/Q) = g / (Q:ℝ)^2 := by
    unfold g
    rw [← sub_div (e:ℝ),← zero_div (Q:ℝ),max_div_div_right hq.le,zero_div]
    field_simp
  simp only [Row.increment,Row.slope,val,inc,Int.cast_mul,Int.cast_sub,
    Int.cast_max,Int.cast_zero,Int.cast_natCast]
  rw [he,div_mul_div_comm,div_mul_div_comm (g:ℝ),
    max_div_div_right (by positivity : (0:ℝ) ≤ (Q:ℝ)^2*Q)]
  unfold g
  field_simp

lemma run_ok (hq : 0 < (Q:ℝ)) {x y : ℤ} {z : ℤ → ℤ} {last : ℝ → ℝ}
    (hz : ∀ t : ℤ, last (t/Q) = (z t:ℝ)/(Q:ℝ)^4)
    (ok : run Q u U₀ e z x y rows = true) :
    sweep (u/Q) (U₀/Q) (e/Q) last (x/(Q:ℝ)^4) (y/(Q:ℝ)^2) (rows.map (val Q)) := by
  induction rows generalizing x y with
  | nil =>
    simp only [run,decide_eq_true_eq] at ok
    rw [List.map_nil,sweep,hz]
    have h := Int.cast_le (R := ℝ) |>.mpr ok
    push_cast at h
    field_simp
    linarith
  | cons w ws ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.map_cons,sweep]
    constructor
    · change max 0 ((w.val Q).increment (e/Q) (u/Q) (w.U/Q)) +
        (last (w.U/Q) + x/(Q:ℝ)^4 - (w.U/(Q:ℝ)-u/Q)*(y/(Q:ℝ)^2)) ≤ 0
      rw [inc_val hq,hz,← zero_div ((Q:ℝ)^4),max_div_div_right (by positivity),zero_div]
      have h := Int.cast_le (R := ℝ) |>.mpr ok.1
      push_cast at h
      field_simp
      linarith
    · have h := ih ok.2
      rw [Int.cast_add,Int.cast_add,add_div,add_div] at h
      rw [inc_val hq,mass_val]
      exact h

theorem check_ok (hq : 0 < (Q:ℝ)) (ok : check Q u U₀ rows = true) :
    ready (u/Q) (U₀/Q) (rows.map (val Q)) := by
  induction rows with
  | nil => exact trivial
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.map_cons,ready]
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast ok.1.1 : (w.M:ℝ) ≤ w.U) hq.le,
      ?_,ih ok.2⟩
    have h := run_ok hq (last := fun t => max 0 ((w.val Q).increment (w.a/Q) (u/Q) t))
      (fun t => by
        rw [inc_val hq,Int.cast_max,Int.cast_zero,← zero_div ((Q:ℝ)^4),
          max_div_div_right (by positivity),zero_div]) ok.1.2
    simpa only [Int.cast_zero,zero_div,val] using h

def accept (Q : ℕ) (u U₀ b : ℤ) (rows : List ZRow) :=
  check Q u U₀ rows && run Q u U₀ b (fun _ => 0) 0 0 rows

open Set
theorem sound {r : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}
    {a B : ℝ} {b : ℤ} (hq : 0 < Q)
    (h : Context C R z dh dy m)
    (start : Start C R z m B (u/Q) (U₀/Q) a)
    (grid : Grid C R dh m z B (u/Q) a (b/Q) (rows.map (val Q)))
    (right : ∀ v ∈ Ioo ((b:ℝ)/Q) (1:ℝ), singleM C m 0 v ≤ u/(Q:ℝ))
    (ok : accept Q u U₀ b rows = true) :
    ∀ l p q : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ q → q < 1 →
      zeroCost C dh m l p + singleLate C R z 0 q ≤ B := by
  rw [accept,Bool.and_eq_true] at ok
  have hp : 0 < (Q:ℝ) := by exact_mod_cast hq
  refine checked h start grid right (check_ok hp ok.1) ?_
  simpa only [Int.cast_zero,zero_div] using
    run_ok hp (last := fun _ => 0) (by intros; simp) ok.2

end ZRow
end TwoColours.Zero
