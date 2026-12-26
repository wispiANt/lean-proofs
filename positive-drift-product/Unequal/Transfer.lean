module

public import Many.WeightedGeometric
public import Mathlib.Tactic

@[expose] public section

/-! The scalar transfer step for one row with its own odds ratio `w` and reflection length `a`.
`EF.Weighted.geometric` from the common-bias package is reused unchanged at exponent three. -/

open Finset
namespace Unequal

/-- The breakpoint sum, with numerical margins as hypotheses. -/
theorem envelope_core {w Q A D L R c : ℝ} {a : ℕ} (ha : 1 ≤ a) (hw : 0 < w) (hQ : 0 < Q)
    (hA : 0 < A) (hD : 0 ≤ D) (wL : w ≤ L) (QR : Q ≤ R) (Qc : Q ≤ c*A)
    (n1 : L*R^a ≤ 31/100) (n2 : L^4*R^(3*a-1) ≤ 7/100)
    (n3 : L^4*R^(3*a-2)*c^4 ≤ 3/20*(11/5)^4*(1-L*R^a)^4)
    (e : ℕ → ℝ) (h1 : ∀ i, e i ≤ Q*(w*Q^a)^(i+1))
    (h2 : ∀ i, e i ≤ D^4/(3/20)*(w/Q)^(i+1)) (m : ℕ) :
    ∑ i ∈ range m, e i ≤ 11/5*A*D := by
  have L0 := hw.trans_le wL
  have R0 := hQ.trans_le QR
  let x := w*Q^a
  have x0 : 0 < x := by unfold x; positivity
  have xL : x ≤ L*R^a := mul_le_mul wL (pow_le_pow_left₀ hQ.le QR _) (by positivity) L0.le
  have x1 : x ≤ 31/100 := xL.trans n1
  let y := min x (Q/w)
  have y0 : 0 < y := lt_min x0 (div_pos hQ hw)
  have yx : y ≤ x := min_le_left _ _
  have k : w^4*Q^(3*a-1) ≤ 7/100 := (mul_le_mul (pow_le_pow_left₀ hw.le wL 4)
    (pow_le_pow_left₀ hQ.le QR _) (by positivity) (by positivity)).trans n2
  have ek : x^3 = (w^4*Q^(3*a-1))*(Q/w) := by
    unfold x
    rw [mul_pow, ← pow_mul, show a*3 = (3*a-1)+1 by omega, pow_succ]
    field_simp
    exact pow_succ _ _
  -- `x^3` is a small multiple of `y`
  have xy : x^3 ≤ 1/5*y := by
    unfold y
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left x1 x0.le, mul_pos x0 x0]
    · rw [ek]; exact mul_le_mul_of_nonneg_right (k.trans (by norm_num)) (by positivity)
  let B := D^4/(3/20)*(w/Q)
  have B0 : 0 ≤ B := by unfold B; positivity
  let C := (1-x)*(11/5*A*D)
  have C0 : 0 ≤ C := mul_nonneg (by linarith) (by positivity)
  have big : (Q*x)^3*B ≤ C^4 := by
    have s1 : w^4*Q^(3*a+2) ≤ 3/20*(11/5*A*(1-x))^4 := by
      have q4 : Q^4 ≤ c^4*A^4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hQ.le Qc 4
      have u : w^4*Q^(3*a-2) ≤ L^4*R^(3*a-2) := mul_le_mul (pow_le_pow_left₀ hw.le wL 4)
        (pow_le_pow_left₀ hQ.le QR _) (by positivity) (by positivity)
      calc w^4*Q^(3*a+2) = (w^4*Q^(3*a-2))*Q^4 := by
            rw [mul_assoc, ← pow_add, show 3*a-2+4 = 3*a+2 by omega]
        _ ≤ (L^4*R^(3*a-2))*(c^4*A^4) := mul_le_mul u q4 (by positivity) (by positivity)
        _ = (L^4*R^(3*a-2)*c^4)*A^4 := by ring
        _ ≤ (3/20*(11/5)^4*(1-L*R^a)^4)*A^4 := mul_le_mul_of_nonneg_right n3 (by positivity)
        _ ≤ (3/20*(11/5)^4*(1-x)^4)*A^4 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = _ := by ring
    have e1 : (Q*x)^3*B = (w^4*Q^(3*a+2))*(D^4/(3/20)) := by
      unfold B x
      rw [mul_pow, mul_pow, ← pow_mul, show 3*a+2 = a*3+2 by omega, pow_add]
      field_simp
    rw [e1]
    apply (mul_le_mul_of_nonneg_right s1 (by positivity)).trans_eq
    unfold C; ring
  have g := EF.Weighted.geometric (h := 3) (A := Q*x) (B := B) (C := C) x0 (by linarith) y0 yx
    (by linarith) (mul_pos hQ x0) B0 C0 big (by
      apply le_trans _ big
      have t : (1+y)^4*(x^3/y) ≤ 1 := by
        have a1 : x^3/y ≤ 1/5 := (div_le_iff₀ y0).mpr xy
        have a2 : (1+y)^4 ≤ (131/100)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        exact (mul_le_mul a2 a1 (by positivity) (by positivity)).trans (by norm_num)
      calc _ = ((1+y)^4*(x^3/y))*((Q*x)^3*B) := by ring
        _ ≤ 1*((Q*x)^3*B) := mul_le_mul_of_nonneg_right t (by positivity)
        _ = _ := one_mul _) e
    (fun i => (h1 i).trans_eq (by change Q*x^(i+1) = _; rw [pow_succ]; ring))
    (fun i => by
      apply (h2 i).trans
      have : w/Q ≤ 1/y := by
        rw [div_le_div_iff₀ hQ y0, one_mul]
        have := mul_le_mul_of_nonneg_left (min_le_right x (Q/w)) hw.le
        rwa [mul_div_cancel₀ _ hw.ne'] at this
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this i) B0
      calc _ = B*(w/Q)^i := by unfold B; rw [pow_succ]; ring
        _ ≤ _ := this
        _ = _ := by rw [div_pow, one_pow]; ring) m
  exact le_of_mul_le_mul_left g (by linarith)

theorem long_tail (a : ℕ) (ha : 6 ≤ a) :
    3*((a:ℝ)+2)*(201/500)^a ≤ 51/500 ∧
    (3*((a:ℝ)+2))^4*(201/500)^(3*a-2) ≤ 4/25 := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    obtain ⟨u,v⟩ := ih
    have a6 : (6:ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    constructor
    · rw [pow_succ]
      have : 3*((a:ℝ)+1+2)*(201/500) ≤ 3*((a:ℝ)+2) := by linarith
      have := mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ (201/500)^a by positivity)
      linarith
    · rw [show 3*(a+1)-2 = (3*a-2)+3 by omega, pow_add]
      have s : 3*((a:ℝ)+1+2) ≤ 9/8*(3*((a:ℝ)+2)) := by linarith
      have t := pow_le_pow_left₀ (by positivity) s 4
      have p : (0:ℝ) ≤ (201/500)^(3*a-2)*(201/500)^3 := by positivity
      calc _ ≤ (9/8*(3*((a:ℝ)+2)))^4*((201/500)^(3*a-2)*(201/500)^3) :=
            mul_le_mul_of_nonneg_right t p
        _ = ((9/8)^4*(201/500)^3)*((3*((a:ℝ)+2))^4*(201/500)^(3*a-2)) := by ring
        _ ≤ ((9/8)^4*(201/500)^3)*(4/25) := mul_le_mul_of_nonneg_left v (by norm_num)
        _ ≤ _ := by norm_num

/-- All normalized excess of a row is at most `11/5 * A` times the missing fraction elsewhere,
for every odds ratio and reflection length allowed by `section_estimates`. -/
theorem envelope {w Q A D : ℝ} {a : ℕ} (ha : 1 ≤ a) (hw : 0 < w) (hQ : 0 < Q)
    (hA : 0 < A) (A1 : A ≤ 28/125) (A2 : A ≤ 27/100*a/(a+2)) (hD : 0 ≤ D)
    (small : a ≤ 5 → w ≤ 13/10*a) (large : w ≤ 3*((a:ℝ)+2))
    (Qb : Q ≤ 32/25*A/(1-32/25*A))
    (e : ℕ → ℝ) (h1 : ∀ i, e i ≤ Q*(w*Q^a)^(i+1))
    (h2 : ∀ i, e i ≤ D^4/(3/20)*(w/Q)^(i+1)) (m : ℕ) :
    ∑ i ∈ range m, e i ≤ 11/5*A*D := by
  -- uniform linear bound for `Q` once `A ≤ T`
  have key {T : ℝ} (hT : A ≤ T) (T1 : T ≤ 28/125) :
      Q ≤ 32/25/(1-32/25*T)*A ∧ Q ≤ 32/25/(1-32/25*T)*T := by
    have t : 0 < 1-32/25*T := by linarith
    have z : Q ≤ 32/25/(1-32/25*T)*A := by
      apply Qb.trans
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) t (by linarith)) hA.le
    exact ⟨z, z.trans (mul_le_mul_of_nonneg_left hT (div_nonneg (by norm_num) t.le))⟩
  by_cases a5 : a ≤ 5
  · have s := small a5
    interval_cases a
    all_goals norm_num at A2 s
    · obtain ⟨q1,q2⟩ := key (T := 9/100) (by linarith) (by norm_num)
      exact envelope_core ha hw hQ hA hD s q2 q1 (by norm_num) (by norm_num) (by norm_num) e h1 h2 m
    · obtain ⟨q1,q2⟩ := key (T := 27/200) (by linarith) (by norm_num)
      exact envelope_core ha hw hQ hA hD s q2 q1 (by norm_num) (by norm_num) (by norm_num) e h1 h2 m
    · obtain ⟨q1,q2⟩ := key (T := 81/500) (by linarith) (by norm_num)
      exact envelope_core ha hw hQ hA hD s q2 q1 (by norm_num) (by norm_num) (by norm_num) e h1 h2 m
    · obtain ⟨q1,q2⟩ := key (T := 9/50) (by linarith) (by norm_num)
      exact envelope_core ha hw hQ hA hD s q2 q1 (by norm_num) (by norm_num) (by norm_num) e h1 h2 m
    · obtain ⟨q1,q2⟩ := key (T := 27/140) (by linarith) (by norm_num)
      exact envelope_core ha hw hQ hA hD s q2 q1 (by norm_num) (by norm_num) (by norm_num) e h1 h2 m
  · obtain ⟨u,v⟩ := long_tail a (by omega)
    obtain ⟨q1,q2⟩ := key A1 le_rfl
    refine envelope_core (R := 201/500) (c := 9/5) ha hw hQ hA hD large (q2.trans (by norm_num))
      (q1.trans (mul_le_mul_of_nonneg_right (by norm_num) hA.le)) (by linarith) ?_ ?_ e h1 h2 m
    · rw [show 3*a-1 = 3*a-2+1 by omega, pow_succ (201/500:ℝ) (3*a-2), ← mul_assoc]; linarith
    · have : (1-(51/500:ℝ))^4 ≤ (1-3*((a:ℝ)+2)*(201/500)^a)^4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      norm_num at this ⊢ v
      linarith

end Unequal
