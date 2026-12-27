module
public import OneSixteenth.SmallGap.Parity

@[expose] public section


/-! Inequality (4), completed in `ineq4`: testing `P(x) - P(x')` against `sgn D`,
`D = Σ_{i ∈ J} a_i (x_i - x_i')`. Even levels vanish by negation; the odd levels above one are
orthogonal to `D`, and are bounded after subtracting the projection onto `D`. The square root of
(4) is replaced by the weighted AM–GM inequality with a free parameter. -/
namespace FangHuang
namespace SG
open Finset LC
variable {n : ℕ}

noncomputable def c0 (k : ℕ) : ℝ := if k = 0 then 1 else 0
noncomputable def c1 (k : ℕ) : ℝ := if k = 1 then 1 else 0
noncomputable def ce (k : ℕ) : ℝ := if 2 ≤ k ∧ Even k then 1 else 0
noncomputable def co (k : ℕ) : ℝ := if 3 ≤ k ∧ ¬ Even k then 1 else 0

theorem w_split (k : ℕ) : (1:ℝ) = ((c0 k + c1 k) + ce k) + co k := by
  unfold c0 c1 ce co
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · by_cases he : Even (k+1+1+1) <;> simp [he]

theorem c1_anti (k : ℕ) : (-1:ℝ)^k * c1 k = -c1 k := by
  unfold c1; split_ifs with h
  · subst h; norm_num
  · simp

theorem ce_anti (k : ℕ) : (-1:ℝ)^k * ce k = ce k := by
  unfold ce; split_ifs with h
  · rw [h.2.neg_one_pow]; ring
  · simp

theorem co_c1 (k : ℕ) : co k * c1 k = 0 := by
  by_cases h : k = 1
  · subst h; simp [co]
  · simp [c1, h]

theorem co_sq (k : ℕ) : co k * co k = co k := by unfold co; split_ifs <;> norm_num
theorem c1_sq (k : ℕ) : c1 k * c1 k = c1 k := by unfold c1; split_ifs <;> norm_num

theorem co_eq (k : ℕ) : co k = (1 - (-1:ℝ)^k)/2 - c1 k := by
  unfold co c1
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · by_cases he : Even (k+1+1)
    · simp [he, he.neg_one_pow]
    · have ho : Odd (k+1+1) := Nat.not_even_iff_odd.mp he
      simp [he, ho.neg_one_pow, show 3 ≤ k + 1 + 1 by obtain ⟨r, hr⟩ := ho; omega]

theorem co_pow (k : ℕ) : co k * (3/25:ℝ)^k ≤ co k * (3/25)^3 := by
  unfold co; split_ifs with h
  · simp only [one_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.1
  · simp

theorem c1_pow (k : ℕ) : c1 k * (3/25:ℝ)^k = c1 k * (3/25) := by
  unfold c1; split_ifs with h
  · subst h; ring
  · simp

theorem co_zero : co 0 = 0 := by simp [co]
theorem c1_zero : c1 0 = 0 := by simp [c1]

/-- Sign, with sign zero at zero. -/
noncomputable def sgr (r : ℝ) : ℝ := if 0 < r then 1 else if r < 0 then -1 else 0

theorem sgr_mul (r : ℝ) : sgr r * r = |r| := by
  unfold sgr; split_ifs with h1 h2
  · rw [abs_of_pos h1]; ring
  · rw [abs_of_neg h2]; ring
  · have : r = 0 := by linarith
    subst this; simp

theorem sgr_neg (r : ℝ) : sgr (-r) = -sgr r := by
  unfold sgr; split_ifs <;> (try norm_num) <;> linarith

theorem sgr_sq (r : ℝ) : sgr r ^ 2 ≤ 1 := by unfold sgr; split_ifs <;> norm_num

theorem sgr_abs (r : ℝ) : |sgr r| ≤ 1 := by unfold sgr; split_ifs <;> norm_num

/-! ### One `J` -/

section
variable (f : Vertex n → ℝ) (J : Finset (Fin n))

theorem part_c0_const (φ : Vertex n → ℝ) (x x' : Vertex n) : part c0 φ x = part c0 φ x' := by
  unfold part
  refine sum_congr rfl fun S _ => ?_
  unfold c0; split_ifs with h
  · rw [card_eq_zero.mp h]; simp [chi]
  · simp

theorem part_neg (c : ℕ → ℝ) (φ : Vertex n → ℝ) (x : Vertex n) :
    part (fun k => -c k) φ x = -part c φ x := by
  unfold part; rw [← sum_neg_distrib]; exact sum_congr rfl fun S _ => by ring

theorem diff_split (φ : Vertex n → ℝ) (x x' : Vertex n) :
    φ x - φ x' = (part c1 φ x - part c1 φ x') + (part ce φ x - part ce φ x') +
      (part co φ x - part co φ x') := by
  have h (y : Vertex n) : φ y = part c0 φ y + part c1 φ y + part ce φ y + part co φ y := by
    rw [← part_one φ y, show (fun _ : ℕ => (1:ℝ)) = fun k => ((c0 k + c1 k) + ce k) + co k from
      funext w_split, part_add, part_add, part_add]
  rw [h x, h x', part_c0_const φ x x']; ring

theorem even_vanish (φ : Vertex n → ℝ) :
    ex2 (fun x x' => (part ce φ x - part ce φ x') * sgr (part c1 φ x - part c1 φ x')) = 0 := by
  have la (y : Vertex n) : part c1 φ (anti y) = -part c1 φ y := by
    rw [part_anti, show (fun k => (-1:ℝ)^k * c1 k) = fun k => -c1 k from funext c1_anti, part_neg]
  have ea (y : Vertex n) : part ce φ (anti y) = part ce φ y := by
    rw [part_anti, show (fun k => (-1:ℝ)^k * ce k) = ce from funext ce_anti]
  have h := ex2_anti (fun x x' => (part ce φ x - part ce φ x') * sgr (part c1 φ x - part c1 φ x'))
  have e : ex2 (fun x x' => (part ce φ (anti x) - part ce φ (anti x')) *
      sgr (part c1 φ (anti x) - part c1 φ (anti x'))) =
      ex2 (fun x x' => (-1) * ((part ce φ x - part ce φ x') * sgr (part c1 φ x - part c1 φ x')) +
        0 * ((part ce φ x - part ce φ x') * sgr (part c1 φ x - part c1 φ x'))) := by
    refine ex2_congr fun x x' => ?_
    rw [la, la, ea, ea, show -part c1 φ x - -part c1 φ x' = -(part c1 φ x - part c1 φ x') by ring, sgr_neg]
    ring
  rw [e, ex2_lin] at h
  linarith

theorem odd_orth (φ : Vertex n → ℝ) :
    ex2 (fun x x' => (part co φ x - part co φ x') * (part c1 φ x - part c1 φ x')) = 0 := by
  rw [ex2_cross, ex_part_mul, ex_part co, co_zero]
  simp [co_c1]

theorem odd_sq (φ : Vertex n → ℝ) :
    ex2 (fun x x' => (part co φ x - part co φ x') * (part co φ x - part co φ x')) =
      2 * ∑ S : Finset (Fin n), co S.card * ft φ S ^ 2 := by
  rw [ex2_cross, ex_part_mul, ex_part co, co_zero]
  simp [co_sq]

theorem lin_sq (φ : Vertex n → ℝ) :
    ex2 (fun x x' => (part c1 φ x - part c1 φ x') * (part c1 φ x - part c1 φ x')) =
      2 * ∑ S : Finset (Fin n), c1 S.card * ft φ S ^ 2 := by
  rw [ex2_cross, ex_part_mul, ex_part c1, c1_zero]
  simp [c1_sq]

theorem ftPP_sq (S : Finset (Fin n)) : ft (PP f J) S ^ 2 = ft f S ^ 2 * (if S ⊆ J then 1 else 0) := by
  rw [ft_PP]; split_ifs <;> ring

theorem sum_card_one (g : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), c1 S.card * g S = ∑ i, g {i} := by
  have : (univ.filter fun s : Finset (Fin n) => s.card = 1) = univ.image (fun i => {i}) := by
    ext s; simp [card_eq_one, eq_comm]
  rw [← sum_image (s := univ) (g := fun i : Fin n => ({i} : Finset (Fin n))) (f := g)
    (by intro a _ b _ h; simpa using h), ← this, sum_filter]
  exact sum_congr rfl fun S _ => by unfold c1; split_ifs <;> simp

theorem lin_part (x : Vertex n) : part c1 (PP f J) x = ∑ i ∈ J, ft f {i} * chi {i} x := by
  unfold part
  rw [show (∑ S : Finset (Fin n), c1 S.card * ft (PP f J) S * chi S x) =
    ∑ S : Finset (Fin n), c1 S.card * (ft (PP f J) S * chi S x) from sum_congr rfl fun S _ => by ring,
    sum_card_one]
  simp_rw [ft_PP, singleton_subset_iff, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

end

/-! ### Averaging over `J` -/

section
variable (f : Vertex n → ℝ)

theorem avg_subset2 (h : Finset (Fin n) → ℝ) :
    ∑ J, wtJ (3/25) J * (2 * ∑ S, h S * (if S ⊆ J then 1 else 0)) = 2 * ∑ S, h S * (3/25)^S.card := by
  rw [← avg_subset, mul_sum]; exact sum_congr rfl fun J _ => by ring

noncomputable def DD (J : Finset (Fin n)) (x x' : Vertex n) : ℝ :=
  part c1 (PP f J) x - part c1 (PP f J) x'
noncomputable def DO (J : Finset (Fin n)) (x x' : Vertex n) : ℝ :=
  part co (PP f J) x - part co (PP f J) x'

theorem test_lower : EE (fun J x x' => |DD f J x x'|) + EE (fun J x x' => DO f J x x' * sgr (DD f J x x')) ≤
    ∑ J, wtJ (3/25) J * ex2 (fun x x' => |PP f J x - PP f J x'|) := by
  rw [← one_mul (EE fun J x x' => |DD f J x x'|), ← one_mul (EE fun J x x' => DO f J x x' * _), ← EE_lin]
  unfold EE
  refine sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ?_ (wt0 J)
  have p1 : ∀ x x', 1 * (1 * |DD f J x x'| + 1 * (DO f J x x' * sgr (DD f J x x'))) +
      1 * ((part ce (PP f J) x - part ce (PP f J) x') * sgr (DD f J x x')) ≤ |PP f J x - PP f J x'| := by
    intro x x'
    have hsp := diff_split (PP f J) x x'
    have hb : (PP f J x - PP f J x') * sgr (DD f J x x') ≤ |PP f J x - PP f J x'| := by
      calc _ ≤ |(PP f J x - PP f J x') * sgr (DD f J x x')| := le_abs_self _
        _ = |PP f J x - PP f J x'| * |sgr (DD f J x x')| := abs_mul _ _
        _ ≤ |PP f J x - PP f J x'| * 1 := mul_le_mul_of_nonneg_left (sgr_abs _) (abs_nonneg _)
        _ = _ := mul_one _
    have e : (PP f J x - PP f J x') * sgr (DD f J x x') =
        |DD f J x x'| + DO f J x x' * sgr (DD f J x x') +
          (part ce (PP f J) x - part ce (PP f J) x') * sgr (DD f J x x') := by
      rw [hsp, ← sgr_mul (DD f J x x')]; unfold DD DO; ring
    linarith
  have := ex2_mono p1
  have ev : ex2 (fun x x' => (part ce (PP f J) x - part ce (PP f J) x') * sgr (DD f J x x')) = 0 :=
    even_vanish (PP f J)
  rw [ex2_lin, ev] at this
  show ex2 (fun x x' => 1 * |DD f J x x'| + 1 * (DO f J x x' * sgr (DD f J x x'))) ≤ _
  linarith

theorem EE_orth : EE (fun J x x' => DO f J x x' * DD f J x x') = 0 := by
  unfold EE DO DD
  exact sum_eq_zero fun J _ => by rw [odd_orth, mul_zero]

theorem EE_odd : EE (fun J x x' => DO f J x x' * DO f J x x') =
    2 * ∑ S : Finset (Fin n), (co S.card * ft f S ^ 2) * (3/25)^S.card := by
  unfold EE DO
  simp_rw [odd_sq, ftPP_sq, ← mul_assoc (co _)]
  exact avg_subset2 _

theorem EE_lin2 : EE (fun J x x' => DD f J x x' * DD f J x x') =
    2 * ∑ S : Finset (Fin n), (c1 S.card * ft f S ^ 2) * (3/25)^S.card := by
  unfold EE DD
  simp_rw [lin_sq, ftPP_sq, ← mul_assoc (c1 _)]
  exact avg_subset2 _

/-- AM–GM against `Y = sgn D - c D`. -/
theorem amgm (c t : ℝ) (ht : 0 < t) :
    -(t/2) * EE (fun J x x' => DO f J x x' * DO f J x x') -
      1/(2*t) * (1 - 2 * c * EE (fun J x x' => |DD f J x x'|) +
        c^2 * EE (fun J x x' => DD f J x x' * DD f J x x')) ≤
    EE (fun J x x' => DO f J x x' * sgr (DD f J x x')) := by
  have split : EE (fun J x x' => DO f J x x' * sgr (DD f J x x')) =
      1 * EE (fun J x x' => DO f J x x' * (sgr (DD f J x x') - c * DD f J x x')) +
        c * EE (fun J x x' => DO f J x x' * DD f J x x') := by
    rw [← EE_lin]; exact EE_congr fun J x x' => by ring
  rw [split, EE_orth, mul_zero, add_zero, one_mul]
  have pw : ∀ J x x', -(t/2) * (DO f J x x' * DO f J x x') +
      -(1/(2*t)) * ((sgr (DD f J x x') - c * DD f J x x') * (sgr (DD f J x x') - c * DD f J x x')) ≤
      DO f J x x' * (sgr (DD f J x x') - c * DD f J x x') := by
    intro J x x'
    have h0 : 0 ≤ (t * DO f J x x' + (sgr (DD f J x x') - c * DD f J x x'))^2 / (2*t) := by positivity
    have e : (t * DO f J x x' + (sgr (DD f J x x') - c * DD f J x x'))^2 / (2*t) =
        DO f J x x' * (sgr (DD f J x x') - c * DD f J x x') -
        (-(t/2) * (DO f J x x' * DO f J x x') +
          -(1/(2*t)) * ((sgr (DD f J x x') - c * DD f J x x') * (sgr (DD f J x x') - c * DD f J x x'))) := by
      field_simp; ring
    linarith
  have m := EE_mono pw
  rw [EE_lin] at m
  have yy : EE (fun J x x' => (sgr (DD f J x x') - c * DD f J x x') * (sgr (DD f J x x') - c * DD f J x x')) ≤
      1 - 2 * c * EE (fun J x x' => |DD f J x x'|) + c^2 * EE (fun J x x' => DD f J x x' * DD f J x x') := by
    have e : EE (fun J x x' => (sgr (DD f J x x') - c * DD f J x x') * (sgr (DD f J x x') - c * DD f J x x')) =
        1 * EE (fun J x x' => sgr (DD f J x x') ^ 2) +
          1 * EE (fun J x x' => (-2 * c) * |DD f J x x'| + c^2 * (DD f J x x' * DD f J x x')) := by
      rw [← EE_lin]; refine EE_congr fun J x x' => ?_
      rw [← sgr_mul]; ring
    rw [e, EE_lin]
    have : EE (fun J x x' => sgr (DD f J x x') ^ 2) ≤ 1 := by
      rw [← EE_const (n := n) 1]; exact EE_mono fun J x x' => sgr_sq _
    nlinarith
  have := mul_le_mul_of_nonneg_left yy (show 0 ≤ 1/(2*t) by positivity)
  linarith

end

end SG
end FangHuang
