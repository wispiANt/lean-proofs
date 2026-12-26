module
public import CrossMany.Checkpoint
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

def ActiveRow (H m a : ℕ) := 1/(H:ℝ)^40 < (a:ℝ)/m

namespace Large
variable (h : Large r ε p θ t n G a)
include h
theorem active (hm : H r ε^26 ≤ n+1) :
    ∃ i, ActiveRow (H r ε) (n+1) (a i) ∧ 1/K^4 < Suffix.failure (n+1) (a i+t) := by
  by_contra! bad
  have v : gains p G a ≤ scale p G a/K^17 := by
    apply h.total_discard
    intro i
    apply h.discard hm i
    intro X hx
    obtain ⟨x,y⟩ := mem_filter.mp hx
    refine ⟨x,y,.inr (.inr ?_)⟩
    exact or_iff_not_imp_left.mpr fun u => bad i (lt_of_not_ge u)
  have x := h.losses_le
  have y := h.scale_pos
  have z : 3 ≤ K^17 := by
    linarith [h.big,pow_le_pow_right₀ (by linarith [h.big] : 1 ≤ K) (by decide : 1 ≤ 17)]
  have q := v.trans (div_le_div_of_nonneg_left y.le (by norm_num) z)
  unfold scale at *
  linarith

theorem p_floor (hm : H r ε^26 ≤ n+1) (i : Fin r) : 1/(2*K^40) ≤ p i := by
  obtain ⟨j,hj,u⟩ := h.active hm
  have k0 := h.pos
  have k1 : 1 ≤ K := by linarith [h.big]
  have g : 1/K^40 ≤ ∑ j ∈ univ.erase i, (a j:ℝ)/M := by
    by_cases e : j = i
    · subst j
      rw [h.erased] at u
      exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ k1
        (by decide : 4 ≤ 40))).trans u.le
    exact (show 1/K^40 < (a j:ℝ)/M from hj).le.trans
      (single_le_sum (f := fun x => (a x:ℝ)/M) (fun _ _ => by positivity) (mem_erase.mpr ⟨e,mem_univ _⟩))
  have v : K^6/M ≤ 1 := (div_le_one (by positivity)).mpr
    ((pow_le_pow_right₀ k1 (by decide : 6 ≤ 20)).trans (by exact_mod_cast h.dim))
  have t := (g.trans (h.relative i)).trans (mul_le_mul_of_nonneg_left
    (by linarith : 1+K^6/M ≤ 2) (h.valid i).1.le)
  rw [div_le_iff₀ (by positivity)] at t ⊢
  linarith

theorem retained (hm : H r ε^26 ≤ n+1)
    {U : Fin r → Family (n+1)}
    (e : ∀ i X, X ∈ U i ↔ X ∈ G i ∧ a i < X.card ∧
      ActiveRow (H r ε) (n+1) (a i) ∧ X.card ≤ a i+ℓ) :
    gains p G a ≤ (∑ i, weight (w i) (U i)/S (w i) (n+1) (a i)) + scale p G a/K^17 := by
  rw [← sub_le_iff_le_add',gains,← sum_sub_distrib]
  apply h.total_discard
  intro i
  let F := (G i).filter fun X => a i < X.card
  have sub : U i ⊆ F := fun X hx => mem_filter.mpr ⟨((e i X).mp hx).1,((e i X).mp hx).2.1⟩
  rw [gain,← sub_div,weight,weight,← sum_sdiff_eq_sub sub]
  apply h.discard hm i
  intro X hx
  obtain ⟨x,y⟩ := mem_sdiff.mp hx
  obtain ⟨g,l⟩ := mem_filter.mp x
  refine ⟨g,l,?_⟩
  by_cases hi : a i+ℓ < X.card
  · exact .inl hi
  exact .inr (.inr (.inl (le_of_not_gt fun u => y ((e i X).mpr ⟨g,l,u,not_lt.mp hi⟩))))
end Large
end CrossMany
