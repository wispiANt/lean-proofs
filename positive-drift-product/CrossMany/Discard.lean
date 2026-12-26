module
public import CrossMany.Suffix
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ}
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p
local notation "ℓ" => H r ε ^ 3

theorem polynomial_exp {k : ℕ} (h : 3200 ≤ k) : k^26 ≤ 2^(k^3) := by
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 26).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have g : 26 ≤ k^2 := by nlinarith
  exact (Nat.mul_le_mul_left k g).trans_eq (pow_succ' _ _).symm

namespace Large
variable (h : Large r ε p θ t n G a)
include h
local notation "energy" => scale p G a

theorem erased (i : Fin r) :
    Suffix.failure (n+1) (a i+t) = ∑ j ∈ univ.erase i, (a j:ℝ)/M := by
  have g := h.exhaust.1
  rw [← add_sum_erase _ _ (mem_univ i)] at g
  have u : a i+t + ∑ j ∈ univ.erase i, a j = n+1 := by have := h.obs.size; omega
  rw [Suffix.failure,← sum_div,sub_eq_iff_eq_add,← add_div,← Nat.cast_sum,← Nat.cast_add,
    add_comm,u,div_self (by positivity)]

theorem discard (hm : H r ε^26 ≤ n+1) (i : Fin r) {F : Family (n+1)}
    (hf : ∀ X ∈ F, X ∈ G i ∧ a i < X.card ∧
      (a i+ℓ < X.card ∨ delta (G i) (a i) (a i+t) ≤ 1/(2:ℝ)^(2*ℓ) ∨
       (a i:ℝ)/M ≤ 1/K^40 ∨ Suffix.failure (n+1) (a i+t) ≤ 1/K^4)) :
    weight (w i) F / S (w i) (n+1) (a i) ≤ 1/K^20*(2*K*energy) := by
  have k0 := h.pos
  have hw : 0 < w i := odds_pos (h.valid i)
  have u : a i+t ≤ n+1 := by
    have := (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.caps.budget
    have := h.obs.size
    omega
  have m : K^8 ≤ M := by
    exact_mod_cast (Nat.pow_le_pow_right (by have := (H_large h.rows h.eps).1; omega)
      (by decide : 8 ≤ 20)).trans h.dim
  have g : (a i:ℝ)+M/K ≤ (a i+t:ℕ) := by rw [Nat.cast_add (a i) t]; linarith [h.t_lower]
  have rel := h.relative i
  rw [← h.erased] at rel
  have v := Suffix.suffix_estimate h.big m u g (h.obs.right i) (h.obs.down i)
    (h.bad_small hm i) (h.valid i).1 (h.valid i).2 rel hf
  rw [div_le_iff₀ (S_pos hw _ _)]
  apply v.trans
  have e : topAtom (w i) (n+1) (a i) ≤ S (w i) (n+1) (a i) :=
    single_le_sum (f := fun j => ((n+1).choose j:ℝ)*(w i)^j) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self _))
  have := h.scale_pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.bad_scale i) (by positivity))
    e (mul_nonneg (by unfold ThreeWise.bin; positivity) (pow_pos hw _).le) (by positivity)

theorem total_discard {f : Fin r → ℝ} (u : ∀ i, f i ≤ 1/K^20*(2*K*energy)) :
    ∑ i, f i ≤ energy/K^17 := by
  have k0 := h.pos
  have e := h.scale_pos
  have g := (cutoff_gaps h.rows h.valid h.root h.eps h.drift_le).1
  apply (sum_le_sum (s := univ) (fun i _ => u i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  nlinarith [h.big]

theorem energy_lower (hm : H r ε^26 ≤ n+1) : 1/(2:ℝ)^(3*ℓ) < energy := by
  by_contra! small
  have k0 := h.pos
  have k1 : 1 ≤ K := by linarith [h.big]
  have e : 2*K ≤ (2:ℝ)^ℓ := by
    apply le_trans _ (show K^26 ≤ (2:ℝ)^ℓ by exact_mod_cast polynomial_exp (H_large h.rows h.eps).1)
    nlinarith [pow_le_pow_right₀ k1 (by decide : 2 ≤ 26),h.big]
  have v : gains p G a ≤ energy/K^17 := by
    apply h.total_discard
    intro i
    apply h.discard hm i
    intro X hx
    obtain ⟨x,y⟩ := mem_filter.mp hx
    refine ⟨x,y,.inr (.inl ((h.bad_scale i).trans ?_))⟩
    apply (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2*K)).trans
    rw [show 3*ℓ = ℓ+2*ℓ by omega,pow_add]
    field_simp
    exact e
  have x := h.losses_le
  have y := h.scale_pos
  have z : 3 ≤ K^17 := by linarith [h.big,pow_le_pow_right₀ k1 (by decide : 1 ≤ 17)]
  have q := v.trans (div_le_div_of_nonneg_left y.le (by norm_num) z)
  unfold scale at *
  linarith
end Large
end CrossMany
