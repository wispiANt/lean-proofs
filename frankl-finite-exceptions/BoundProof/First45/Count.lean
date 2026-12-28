module

public import BoundProof.First45.Rates
public import BoundProof.First45.Cells

@[expose] public section

open Finset
namespace First45

/-- the Poisson parameter of a cell: `η E` in the exterior, `η A` in the block -/
noncomputable def mu (Q : ℕ) (η A E : ℝ) (c : ℕ) : ℝ := if c < Q then η*E else η*A

theorem geom_top {L : ℝ} (hL : 0 < L) (J ζ : ℝ) (m : ℕ) :
    ∑ i ∈ (range m).filter (fun i : ℕ => (i:ℝ) - J ≤ ζ), Real.exp (L*(i-J)) ≤ Real.exp (L*ζ)/(1-Real.exp (-L)) := by
  have hρ : 0 < 1 - Real.exp (-L) := by have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
                                        linarith
  have full : ∀ k : ℕ, ∑ i ∈ range k, Real.exp (L*(i-J)) ≤ Real.exp (L*((k:ℝ)-1-J))/(1-Real.exp (-L)) := by
    intro k
    induction k with
    | zero => simp only [range_zero, sum_empty]; positivity
    | succ k ih =>
      rw [sum_range_succ]
      refine (add_le_add_left ih _).trans (le_of_eq ?_)
      have e : Real.exp (L*((k:ℝ)-1-J)) = Real.exp (L*(k-J)) * Real.exp (-L) := by rw [← Real.exp_add]; congr 1; ring
      push_cast
      rw [show L*((k:ℝ)+1-1-J) = L*(k-J) by ring, e]
      field_simp; ring
  induction m with
  | zero => simp only [range_zero, filter_empty, sum_empty]; positivity
  | succ m ih =>
    by_cases h : (m:ℝ) - J ≤ ζ
    · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le).trans ((full _).trans ?_)
      push_cast
      gcongr
      linarith
    · rw [range_add_one, filter_insert, if_neg h]; exact ih

variable {a B Y δ : ℝ} {I r t n N d J s Q : ℕ}

/-- the number of sets of one type -/
theorem type_bound (H : Rt0 a B Y δ I r t N d J) (hn : N + t = n) (hs : Q*s ≤ N - r*J) (hs' : N - r*J + Q*s ≤ n) (hY : (Q:ℝ)*s ≤ Y*r)
    (x : Fin (2*Q) → ℕ) (i : ℕ) (h1 : i + (∑ c : Fin (2*Q), if c.val < Q then x c else 0) ≤ d)
    (h2 : (∑ c : Fin (2*Q), if Q ≤ c.val then x c else 0) ≤ i)
    (h3 : |((i:ℝ) - J) - ((∑ c : Fin (2*Q), if Q ≤ c.val then x c else 0 : ℕ):ℝ)| ≤ I)
    (h4 : |((i:ℝ) - J) + ((∑ c : Fin (2*Q), if c.val < Q then x c else 0 : ℕ):ℝ)| ≤ I) :
    (((rk n d (N-r*J) i).filter fun X => ∀ c : Fin (2*Q), (X ∩ cell (N-r*J) s Q c).card = x c).card : ℝ) ≤
      Wt r t N d J * Real.exp (2*δ) * Real.exp (Real.log (rE r N d J / rA r t J) * (i-J)) *
        ∏ c : Fin (2*Q), (mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c)^(x c)/((x c).factorial:ℝ) *
          Real.exp (-(mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c)) := by
  obtain ⟨r0, J0, e1, m0, e2, p0, e3, g0⟩ := H.facts
  have hI0 : (0:ℝ) ≤ I := Nat.cast_nonneg _
  set P := N - r*J with hP
  set sm := ∑ c : Fin (2*Q), (if c.val < Q then x c else 0) with hsm
  set sp := ∑ c : Fin (2*Q), (if Q ≤ c.val then x c else 0) with hsp
  have hnP : n - P - Q*s = t + r*J - Q*s := by have := H.JN; have h5 : r*(J+I+1) = r*J + r*(I+1) := by ring
                                               omega
  have hQs : Q*s ≤ t + r*J := by have := H.JN; have h5 : r*(J+I+1) = r*J + r*(I+1) := by ring
                                 omega
  have b0 := type_count (d := d) hs hs' x i
  rw [← hsm, ← hsp, hnP] at b0
  have b0 := (Nat.cast_le (α := ℝ)).mpr b0
  refine b0.trans ?_
  push_cast
  have hY' : |(Q:ℝ)*s| ≤ Y*r := by rw [abs_of_nonneg (by positivity)]; exact hY
  obtain ⟨c1, c2, c3⟩ := H.inn (t+r*J-Q*s) (i-sp) (by
    rw [Nat.cast_sub hQs, sub_sub_cancel_left, abs_neg]; push_cast; exact hY') (by
    rw [Nat.cast_sub h2]; rwa [show (i:ℝ)-sp-J = i-J-sp by ring])
  have e4 : ((d-i-sm:ℕ):ℝ) = d-i-sm := by rw [Nat.sub_sub, Nat.cast_sub h1]; push_cast; ring
  obtain ⟨d1, d2, d3⟩ := H.out (P-Q*s) (d-i-sm) (by
    rw [Nat.cast_sub hs, sub_sub_cancel_left, abs_neg]; push_cast; exact hY') (by
    rw [e4, e3, show (d:ℝ)-i-sm-(d-J) = -((i:ℝ)-J+sm) by ring, abs_neg]; exact h4)
  have x3 : (0:ℝ) < (d-J:ℕ) := by rw [e3]; linarith
  have x2 : (0:ℝ) < P := by rw [e2]; exact lt_of_lt_of_le (by positivity) p0
  have x1 : (0:ℝ) < (t+r*J:ℕ) := by rw [e1]; exact m0
  rw [Nat.cast_sub hQs, Nat.cast_sub h2, sub_sub_cancel_left] at c3
  rw [Nat.cast_sub hs, e4, sub_sub_cancel_left] at d3
  have c4 := (abs_le.mp c3).2
  have d4 := (abs_le.mp d3).2
  set lA := Real.log ((t+r*J:ℕ)/J) with hlA
  set lE := Real.log ((P:ℝ)/(d-J:ℕ)) with hlE
  have hL : Real.log (rE r N d J / rA r t J) = lA - lE := H.log_eq
  -- the two factors
  have f1 : ((t+r*J-Q*s).choose (i-sp):ℝ) ≤ (t+r*J).choose J * Real.exp (((i:ℝ)-J-sp)*lA - (Q:ℝ)*s*(J/(t+r*J:ℕ)) + δ) := by
    rw [← exp_lc c2, ← exp_lc c1, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast at c4 ⊢; linarith
  have f2 : ((P-Q*s).choose (d-i-sm):ℝ) ≤ P.choose (d-J) * Real.exp ((-((i:ℝ)-J)-sm)*lE - (Q:ℝ)*s*((d-J:ℕ)/P) + δ) := by
    rw [← exp_lc d2, ← exp_lc d1, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [e3] at d4 ⊢; push_cast at d4 ⊢; linarith
  have f3 : (∏ c, (s.choose (x c):ℝ)) ≤ ∏ c, (s:ℝ)^(x c)/((x c).factorial:ℝ) :=
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun c _ => Nat.choose_le_pow_div _ _
  have hA := H.A_eq
  have hE : rE r N d J = r*(((d-J:ℕ):ℝ)/P) := H.E_eq
  have hAp : 0 < rA r t J := H.pos.1
  have hEp : 0 < rE r N d J := H.pos.2
  -- the product of the Poisson weights
  have f4 : ∏ c : Fin (2*Q), (mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c)^(x c)/((x c).factorial:ℝ) *
          Real.exp (-(mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c)) =
      (∏ c, (s:ℝ)^(x c)/((x c).factorial:ℝ)) * Real.exp (-(sp*lA) - (Q:ℝ)*s*(J/(t+r*J:ℕ)) + (-(sm*lE) - (Q:ℝ)*s*((d-J:ℕ)/P))) := by
    have g1 : ∀ c : Fin (2*Q), mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c = s * Real.exp (if c.val < Q then -lE else -lA) := by
      intro c
      unfold mu
      split_ifs
      · rw [hE, hlE, ← Real.log_inv, Real.exp_log (by positivity), inv_div]; field_simp
      · rw [hA, hlA, ← Real.log_inv, Real.exp_log (by positivity), inv_div]; field_simp
    have g2 : ∀ c : Fin (2*Q), (mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c)^(x c)/((x c).factorial:ℝ) *
          Real.exp (-(mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c)) = (s:ℝ)^(x c)/((x c).factorial:ℝ) *
          Real.exp ((x c)*(if c.val < Q then -lE else -lA) + if c.val < Q then -((s:ℝ)*((d-J:ℕ)/P)) else -((s:ℝ)*(J/(t+r*J:ℕ)))) := by
      intro c
      have g3 : mu Q ((s:ℝ)/r) (rA r t J) (rE r N d J) c = if c.val < Q then ((s:ℝ)*((d-J:ℕ)/P)) else ((s:ℝ)*(J/(t+r*J:ℕ))) := by
        unfold mu
        split_ifs
        · rw [hE]; field_simp
        · rw [hA]; field_simp
      nth_rewrite 1 [g1 c]
      rw [g3, mul_pow, ← Real.exp_nat_mul, Real.exp_add]
      split_ifs <;> ring
    rw [prod_congr rfl fun c _ => g2 c, prod_mul_distrib, ← Real.exp_sum, sum_add_distrib]
    congr 2
    have g5 : ∑ c : Fin (2*Q), ((x c:ℝ))*(if c.val < Q then -lE else -lA) = -(sm*lE) - sp*lA := by
      rw [hsm, hsp]
      push_cast
      rw [sum_mul, sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c.val < Q
      · simp [hc, not_le.mpr hc]
      · simp [hc, not_lt.mp hc]
    have g6 : ∑ c : Fin (2*Q), (if c.val < Q then -((s:ℝ)*((d-J:ℕ)/P)) else -((s:ℝ)*(J/(t+r*J:ℕ)))) =
        -((Q:ℝ)*s*((d-J:ℕ)/P)) - (Q:ℝ)*s*(J/(t+r*J:ℕ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun c => if c < Q then -((s:ℝ)*((d-J:ℕ)/P)) else -((s:ℝ)*(J/(t+r*J:ℕ)))), two_mul, sum_range_add,
        sum_congr rfl fun c hc => if_pos (mem_range.mp hc), sum_congr (s₁ := range Q) (g := fun _ => -((s:ℝ)*(J/(t+r*J:ℕ)))) rfl fun c _ => if_neg (by omega)]
      rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [g5, g6]; ring
  rw [f4, hL]
  calc _ ≤ (∏ c, (s:ℝ)^(x c)/((x c).factorial:ℝ)) * ((P.choose (d-J) * Real.exp ((-((i:ℝ)-J)-sm)*lE - (Q:ℝ)*s*((d-J:ℕ)/P) + δ)) *
        ((t+r*J).choose J * Real.exp (((i:ℝ)-J-sp)*lA - (Q:ℝ)*s*(J/(t+r*J:ℕ)) + δ))) := by gcongr
    _ = ((t+r*J).choose J * P.choose (d-J)) * (∏ c, (s:ℝ)^(x c)/((x c).factorial:ℝ)) *
        (Real.exp ((-((i:ℝ)-J)-sm)*lE - (Q:ℝ)*s*((d-J:ℕ)/P) + δ) * Real.exp (((i:ℝ)-J-sp)*lA - (Q:ℝ)*s*(J/(t+r*J:ℕ)) + δ)) := by ring
    _ = ((t+r*J).choose J * P.choose (d-J)) * (∏ c, (s:ℝ)^(x c)/((x c).factorial:ℝ)) *
        (Real.exp (2*δ) * Real.exp ((lA-lE)*(i-J)) * Real.exp (-(sp*lA) - (Q:ℝ)*s*(J/(t+r*J:ℕ)) + (-(sm*lE) - (Q:ℝ)*s*((d-J:ℕ)/P)))) := by
        congr 1
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = _ := by unfold Wt; rw [hP]; ring

end First45
