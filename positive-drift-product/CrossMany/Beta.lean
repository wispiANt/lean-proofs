module
public import CrossMany.Parameter
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p

structure Deep (r : ℕ) (ε : ℝ) (p : Fin r → ℝ) (θ : ℝ) (t n : ℕ)
    (G : Fin r → Family (n+1)) (a : Fin r → ℕ) (s : ℝ) : Prop
    extends Large r ε p θ t n G a where
  full : H r ε^100 ≤ n+1
  param : Parameter p θ ε (n+1) a s

namespace Deep
variable (h : Deep r ε p θ t n G a s)
include h
theorem one : 1 ≤ K := by linarith [h.big]
theorem pow {i j : ℕ} (hij : i ≤ j) : K^i ≤ K^j := pow_le_pow_right₀ h.one hij
theorem huge {i : ℕ} (hi : i ≤ 99) : 3200*K^i ≤ M := by
  have q : K^100 ≤ M := by exact_mod_cast h.full
  apply le_trans _ ((h.pow (show i+1 ≤ 100 by omega)).trans q)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h.big (by positivity)
theorem dim26 : H r ε^26 ≤ n+1 := by
  apply le_trans _ h.full
  exact Nat.pow_le_pow_right (by exact_mod_cast h.one) (by decide)

theorem s1 : s < 1 := h.param.root.trans_lt h.root.2.1
theorem log_gap : 1/(2*K) ≤ -log s := by linarith [h.param.gap,log_le_sub_one_of_pos h.param.pos]
theorem beta_pos (i : Fin r) : 0 < rate (p i) s :=
  (rate_range (h.valid i) ⟨h.param.pos,h.s1⟩).1

theorem space (i : Fin r) : 1/K ≤ 1-(a i:ℝ)/M := by
  have u := (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.caps.budget
  have g : (a i:ℝ)+t ≤ M := by exact_mod_cast (show a i+t ≤ n+1 by have := h.obs.size; omega)
  have mp : 0 < M := by positivity
  rw [le_sub_comm,div_le_iff₀ mp,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith [h.t_lower]

theorem close (i : Fin r) :
    |rate (p i) s-a i/M| ≤ K^9/M ∧
    |rate (p i) (back (p i) (n+1) (a i))-a i/M| ≤ K^9/M := by
  have k0 := h.pos
  have m0 : 0 < M := by positivity
  obtain ⟨l,u,y⟩ := back_error (h.valid i) (h.cap_lt_dim i)
  obtain ⟨f,g⟩ := (h.obs.crude h.rows h.valid h.root h.eps h.drift_le h.caps h.dim5).2 i
  rw [Nat.cast_pow] at f g
  have a1 := h.obs.last_le h.rows h.valid h.root i
  have e : 2*K^3+1 ≤ K^9 := by
    linarith [h.pow (by decide : 4 ≤ 9),one_le_pow₀ h.one (n := 3),
      mul_le_mul_of_nonneg_right h.big (pow_pos k0 3).le]
  have v : (a i:ℝ)/M-K^9/M ≤ rate (p i) (back (p i) (n+1) (a i)) := by
    rw [← sub_div]
    exact le_trans (div_le_div_of_nonneg_right (by unfold oddsVec at f; linarith) m0.le) l
  have b : (a i:ℝ)/M-K^9/M ≤ rate (p i) s := by
    rcases min_le_iff.mp (h.param.lower i) with q|q
    · apply le_trans _ (rate_mono (h.valid i) h.root.1.le q)
      rw [← sub_div,div_le_iff₀ m0]
      change alpha p G i ≤ rate (p i) θ at a1
      linarith [mul_le_mul_of_nonneg_left a1 m0.le]
    exact v.trans (rate_mono (h.valid i) (back_nn (h.valid i) _ _) q)
  have q := rate_approx (h.valid i) h.param.pos.le (back_nn (h.valid i) _ _)
    (by positivity : 0 ≤ 2*K^7/M) (h.param.upper i)
  have d : (1:ℝ)/M+2*K^7/M ≤ K^9/M := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ m0.le
    linarith [h.pow (by decide : 8 ≤ 9),one_le_pow₀ h.one (n := 7),
      mul_le_mul_of_nonneg_right h.big (pow_pos k0 7).le]
  rw [add_div] at y
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr
    ⟨by linarith,by linarith [div_pos (pow_pos k0 9) m0]⟩⟩

theorem beta_range (i : Fin r) (hi : ActiveRow (H r ε) (n+1) (a i)) :
    1/(2*K^40) ≤ rate (p i) s ∧ 1/(2*K) ≤ 1-rate (p i) s := by
  have k0 := h.pos
  have u : K^9/M ≤ 1/(2*K^40) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [h.huge (by decide : 49 ≤ 99),pow_pos k0 49]
  have v : K^9/M ≤ 1/(2*K) := u.trans (one_div_le_one_div_of_le (by positivity)
    (by linarith [h.pow (by decide : 1 ≤ 40)]))
  obtain ⟨x,y⟩ := abs_le.mp (h.close i).1
  unfold ActiveRow at hi
  constructor
  · linarith [show 1/K^40 = 2*(1/(2*K^40)) by ring]
  linarith [h.space i,show 1/K = 2*(1/(2*K)) by ring]

omit h in
theorem odds_difference {q u v : ℝ} (hq : 0 < q ∧ q < 1) (u0 : 0 ≤ u) (v0 : 0 ≤ v) :
    |u-v| *(1-rate q u)*rate q v = |rate q u-rate q v| *v := by
  have w0 := odds_pos hq
  have eq : (u-v)*(1-rate q u)*rate q v = (rate q u-rate q v)*v := by
    rw [rate_odds hq u0,rate_odds hq v0]
    field_simp
    ring
  have r : 0 ≤ rate q v := by rw [rate_odds hq v0]; positivity
  have f : 0 ≤ 1-rate q u := by
    rw [rate_odds hq u0]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  simpa only [abs_mul,abs_of_nonneg f,abs_of_nonneg r,abs_of_nonneg v0] using congrArg abs eq

theorem atom_close (i : Fin r) (hi : ActiveRow (H r ε) (n+1) (a i)) :
    |topAtom (w i) (n+1) (a i)/S (w i) (n+1) (a i)/(1-s)-1| ≤ K^55/M := by
  have k0 := h.pos
  have m0 : 0 < M := by positivity
  let u := back (p i) (n+1) (a i)
  have v : 1/K ≤ 1-rate (p i) u :=
    (h.space i).trans (sub_le_sub_left (back_error (h.valid i) (h.cap_lt_dim i)).2.1 _)
  have y := (h.beta_range i hi).1
  have e := odds_difference (h.valid i) (back_nn (h.valid i) (n+1) (a i)) h.param.pos.le
  have d : |rate (p i) u-rate (p i) s| ≤ 2*K^9/M := by
    apply (abs_sub_le _ ((a i:ℝ)/M) _).trans
    rw [abs_sub_comm _ (rate (p i) s)]
    exact (add_le_add (h.close i).2 (h.close i).1).trans_eq (by ring)
  have g : |u-s| *(1/K)*(1/(2*K^40)) ≤ 2*K^9/M := by
    apply le_trans _ ((mul_le_of_le_one_right (abs_nonneg _) h.s1.le).trans d)
    rw [← e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left v (abs_nonneg _)) y
      (by positivity) (mul_nonneg (abs_nonneg _) ((by positivity : 0 ≤ 1/K).trans v))
  have b : |u-s| ≤ K^55/M*(1/(2*K)) := by
    field_simp at g ⊢
    linarith only [g,h.pow (by decide : 51 ≤ 54),
      mul_le_mul_of_nonneg_right h.big (pow_pos k0 50).le,pow_pos k0 50]
  have eq : topAtom (w i) (n+1) (a i)/S (w i) (n+1) (a i) = 1-u := by
    unfold u back oddsVec; ring
  rw [eq,div_sub_one (sub_pos.mpr h.s1).ne',sub_sub_sub_cancel_left,abs_div,
    abs_of_pos (sub_pos.mpr h.s1),abs_sub_comm,div_le_iff₀ (sub_pos.mpr h.s1)]
  exact b.trans (mul_le_mul_of_nonneg_left h.param.gap (by positivity))
end Deep
end CrossMany
