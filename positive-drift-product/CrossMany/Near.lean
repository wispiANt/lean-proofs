module
public import CrossMany.Close
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ}

def topAtom (w : ℝ) (m k : ℕ) := ThreeWise.bin m k * w^k
def holeFraction {m : ℕ} (E : Family m) (k : ℕ) :=
  (ThreeWise.bin m k - ThreeWise.count E k) / ThreeWise.bin m k

structure Large (r : ℕ) (ε : ℝ) (p : Fin r → ℝ) (θ : ℝ) (t n : ℕ)
    (G : Fin r → Family (n+1)) (a : Fin r → ℕ) : Prop where
  obs : Obstruction p t n G
  rows : 2 ≤ r
  valid : Valid p
  root : Root p θ
  eps : 0 < ε
  drift_le : ε ≤ drift p
  caps : Caps p θ ε t G a
  dim : H r ε ^ 20 ≤ n+1

namespace Large
variable (h : Large r ε p θ t n G a)
include h
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p

theorem big : 3200 ≤ K := by exact_mod_cast (H_large h.rows h.eps).1
theorem pos : 0 < K := by linarith [h.big]
theorem power {j : ℕ} (hj : j ≤ 19) : 3200*K^j ≤ M :=
  small_power h.big (by exact_mod_cast h.dim) hj
theorem dim5 : H r ε^5 ≤ n+1 :=
  (Nat.pow_le_pow_right (by have := (H_large h.rows h.eps).1; omega) (by decide : 5 ≤ 20)).trans h.dim

theorem ratio_bounds :
    (∏ i, R p G a i) ≤ 1+1/(2*K) ∧ ∀ i, 1/2 ≤ R p G a i := by
  have k0 := h.pos
  have y : 2*K^7/M ≤ 1/(2*K) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [h.power (by decide : 8 ≤ 19),pow_pos k0 8]
  obtain ⟨u,l⟩ := h.obs.close h.rows h.valid h.root h.eps h.drift_le h.caps h.dim
  have z : 1/(2*K) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [h.big]
  exact ⟨by linarith,fun i => by linarith [(l i).1]⟩

theorem exhaust :
    ∑ i, a i = n+1-t ∧
    ∀ i, S (w i) (n+1) (a i) ≤ 2*K*topAtom (w i) (n+1) (a i) := by
  obtain ⟨b,g⟩ := fast_row h.rows h.valid h.root h.eps h.drift_le h.caps h.dim5
  have k0 := h.pos
  have k1 : 1 ≤ K := by linarith [h.big]
  have u0 := sub_nonneg.mpr ((div_le_one k0).mpr k1)
  have l : 1 ≤ H r ε^3 := one_le_pow₀ (by exact_mod_cast k1)
  obtain ⟨e,f⟩ := h.obs.cost h.rows h.valid h.caps (b := b) (L := 1) u0
    (fun j hj => by simpa using g j 1 (Nat.add_le_add hj l))
  have y : (1-1/K)*(∏ i, R p G a i) ≤ 1-1/(2*K) := by
    apply (mul_le_mul_of_nonneg_left h.ratio_bounds.1 u0).trans
    field_simp
    linarith
  have z := e (y.trans_lt (sub_lt_self _ (by positivity)))
  refine ⟨by have := h.caps.budget; omega,fun i => ?_⟩
  have hw : 0 < w i := odds_pos (h.valid i)
  by_cases u : a i = 0
  · simp [u,S,topAtom,ThreeWise.bin]; linarith
  have d := (f i (by omega)).trans (mul_le_mul_of_nonneg_right y (S_pos hw _ _).le)
  have eq : S (w i) (n+1) (a i-1) + topAtom (w i) (n+1) (a i) = S (w i) (n+1) (a i) := by
    generalize a i = j at *
    cases j with
    | zero => contradiction
    | succ j => exact (S_succ _ _).symm
  rw [← div_le_iff₀' (by positivity : 0 < 2*K)]
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at d
  linarith

theorem line_gap (i : Fin r) : 1/(2*K) ≤ line p θ ε i - a i/M := by
  have m0 : 0 < M := by positivity
  have k0 := h.pos
  have u := ((h.obs.crude h.rows h.valid h.root h.eps h.drift_le h.caps h.dim5).2 i).2
  rw [Nat.cast_pow] at u
  have v : M* (1/(2*K)) ≥ 2*K^3 := by
    rw [mul_one_div,ge_iff_le,le_div_iff₀ (by positivity)]
    linarith [h.power (by decide : 4 ≤ 19),pow_pos k0 4]
  have b : 1/K = 2*(1/(2*K)) := by field_simp
  have e : a i/M ≤ rates p θ i + 1/(2*K) := by
    rw [div_le_iff₀ m0]
    linarith only [v,u,mul_le_mul_of_nonneg_left (h.obs.last_le h.rows h.valid h.root i) m0.le]
  unfold line
  linarith


theorem line_sum : ∑ i, line p θ ε i ≤ 1-9*r/K := by
  unfold line
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change B p θ+_ ≤ _
  have e := (root_gaps h.rows h.eps h.valid h.drift_le h.root).1
  simp only [div_eq_mul_inv] at *
  linarith

theorem line_pos (i : Fin r) : 0 < line p θ ε i :=
  add_pos (rate_range (h.valid i) ⟨h.root.1,h.root.2.1⟩).1 (one_div_pos.mpr h.pos)

theorem slack : ∑ i, line p θ ε i ≤ 1-1/K := by
  have hr : (2:ℝ) ≤ r := by exact_mod_cast h.rows
  have g : (1:ℝ) ≤ 9*r := by linarith
  exact h.line_sum.trans (sub_le_sub_left (div_le_div_of_nonneg_right g h.pos.le) 1)

theorem t_lower : M/K ≤ t := by
  have u := sum_le_sum (s := univ) fun i _ => (h.caps.rank i).le
  have tm := h.obs.size
  rw [← Nat.cast_sum,h.exhaust.1,Nat.cast_sub (by omega : t ≤ n+1),← sum_mul] at u
  have v := u.trans (mul_le_mul_of_nonneg_right h.slack (by positivity))
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at v
  linarith

theorem holes (i : Fin r) : holeFraction (G i) (a i) ≤ K^11/M := by
  have m0 : 0 < M := by positivity
  have k0 := h.pos
  have hw : 0 < w i := odds_pos (h.valid i)
  have sp := S_pos hw (n+1) (a i)
  have ai : a i ≤ n+1 := (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (h.caps.budget.trans (Nat.sub_le _ _))
  have ep := ThreeWise.bin_pos ai
  let f := holeFraction (G i) (a i)
  have f0 : 0 ≤ f := div_nonneg (sub_nonneg.mpr (ThreeWise.count_le _ _)) ep.le
  have d : f * topAtom (w i) (n+1) (a i) = missing (G i) (w i) (a i) := by
    unfold f holeFraction topAtom missing
    rw [← mul_assoc,div_mul_cancel₀ _ ep.ne']
  let y := missing (G i) (w i) (a i)/S (w i) (n+1) (a i)
  have y0 : 0 ≤ y := div_nonneg (missing_nonneg _ hw _) sp.le
  have yf : f ≤ 2*K*y := by
    unfold y
    rw [← mul_div_assoc,le_div_iff₀ sp,← d]
    linarith only [mul_le_mul_of_nonneg_left (h.exhaust.2 i) f0]
  have u := h.caps.mass i
  have approx := h.obs.approx h.rows h.valid h.root h.eps h.drift_le h.caps h.dim5 i
  have diff : alpha p G i - freq p (n+1) a i ≤ K^5/M := (le_div_iff₀' m0).mpr approx
  have l := ((h.obs.close h.rows h.valid h.root h.eps h.drift_le h.caps h.dim).2 i).1
  have al := h.obs.last_le h.rows h.valid h.root i
  have g : 0 ≤ line p θ ε i-alpha p G i := by unfold line; linarith [one_div_pos.mpr k0]
  have g1 : line p θ ε i-alpha p G i ≤ 1 := by
    have x := (single_le_sum (fun j _ => (h.line_pos j).le) (mem_univ i)).trans h.slack
    have a0 : 0 ≤ alpha p G i := div_nonneg (nonneg hw _) (h.obs.pos h.valid i).le
    linarith [one_div_pos.mpr k0]
  have yl : y*(1/(2*K)) ≤ K^5/M + 2*K^7/M := by
    change R p G a i * _ + y*_ ≤ _ at u
    linarith only [u,diff,mul_le_mul_of_nonneg_right l g,
      mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 2*K^7/M),
      mul_le_mul_of_nonneg_left (h.line_gap i) y0]
  rw [mul_one_div, div_le_iff₀ (by positivity),← add_div] at yl
  apply yf.trans
  apply le_trans (mul_le_mul_of_nonneg_left yl (by positivity : 0 ≤ 2*K))
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ m0.le
  have k1 : 1 ≤ K := by linarith [h.big]
  linarith only [pow_le_pow_right₀ k1 (by decide : 7 ≤ 9),
    pow_le_pow_right₀ k1 (by decide : 10 ≤ 11),
    mul_le_mul_of_nonneg_right h.big (pow_pos k0 9).le, pow_pos k0 9]
end Large
end CrossMany
