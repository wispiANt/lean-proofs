module

public import Lee.Perfect
public import Lee.LogError
public import Lee.VacancySum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lee
open Finset Real

variable {α : Type} [DecidableEq α] {V W : Finset α} {H M : Finset (Finset α)} {d k : ℕ}

noncomputable def fiber (V : Finset α) (H : Finset (Finset α)) (W : Finset α) :=
  (matchings H).filter fun M => V \ M.biUnion id = W

lemma fiber_perfect (g : Regular V H k d) (hm : M ∈ fiber V H W) :
    M ∈ matchings (remove H W) ∧ M.biUnion id = V \ W ∧
    (V.card : ℝ) = W.card + (k : ℝ) * M.card := by
  obtain ⟨hp, rfl⟩ := mem_filter.mp hm
  obtain ⟨hs, hd⟩ := mem_matchings.mp hp
  have sub : M.biUnion id ⊆ V := biUnion_subset.mpr fun e he => g.edges e (hs he)
  refine ⟨mem_matchings.mpr ⟨fun e he => mem_filter.mpr ⟨hs he,
    disjoint_left.mpr fun v hv h => (mem_sdiff.mp hv).2
      (mem_biUnion.mpr ⟨e, he, h⟩)⟩, hd⟩, ?_, ?_⟩
  · ext v
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨sub h, fun hn => hn.2 h⟩, fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩⟩
  · linarith [uncovered g hp]

noncomputable def upperError (k d n : ℕ) : ℝ :=
  ((k : ℝ)-1) * (1 + log n) + 10 * (k-1 : ℝ) * (n * (d : ℝ)^(-1 / (k-1 : ℝ)))

lemma fiber_log (hk : 3 ≤ k) (hd : 0 < d) (g : Regular V H k d)
    (hm : M ∈ fiber V H W) :
    log (fiber V H W).card ≤
      M.card * (log d - (k : ℝ)) + (remove H W).card / (d : ℝ) + upperError k d V.card := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by positivity
  have gl : LinearOn V H k := ⟨g.edges, g.uniform, g.linear⟩
  have hh : ∀ P ∈ fiber V H W, P ∈ matchings (remove H W) ∧
      P.biUnion id = V \ W ∧ P.card = M.card := by
    intro P hp
    obtain ⟨ha, hb, hc⟩ := fiber_perfect g hp
    refine ⟨ha, hb, ?_⟩
    have he := (fiber_perfect g hm).2.2
    exact_mod_cast (mul_left_cancel₀ (by linarith : (k : ℝ) ≠ 0)
      (show (k : ℝ) * P.card = k * (M.card : ℝ) by linarith))
  have h := log_perfect (by omega) (gl.remove_edge W) _ ⟨_,hm⟩ hh
  have hle : (M.card : ℝ) ≤ (remove H W).card := by
    exact_mod_cast card_le_card (mem_matchings.mp (hh M hm).1).1
  have hu : 0 ≤ upperError k d V.card := by
    have hl : 0 ≤ log V.card := by
      by_cases hz : V.card = 0
      · simp [hz]
      · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
    unfold upperError
    have : (0 : ℝ) ≤ k - 1 := by linarith
    positivity
  by_cases ht : M.card = 0
  · simp [ht, cost] at h
    rw [ht, Nat.cast_zero, zero_mul]
    exact h.trans (by positivity)
  have ht' : 0 < (M.card : ℝ) := by positivity
  have hn : (M.card : ℝ) ≤ V.card := by
    nlinarith [(fiber_perfect g hm).2.2, Nat.cast_nonneg (α := ℝ) W.card]
  have hb := cost_bound (show 2 ≤ k-1 by omega) (Nat.pos_of_ne_zero ht) hd' hle
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hb
  refine h.trans (hb.trans ?_)
  unfold upperError
  have hq : 0 ≤ (k : ℝ)-1 := by linarith
  have ha := mul_le_mul_of_nonneg_left (log_le_log ht' hn) hq
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn
    (Real.rpow_nonneg hd'.le (-1 / (k-1 : ℝ)))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hq)
  linarith only [ha, hc]

lemma remove_count (H : Finset (Finset α)) (W : Finset α) :
    ((remove H W).card : ℝ) + (hits H W).card = H.card := by
  have eq : hits H W = H.filter (fun e => ¬ Disjoint W e) := by
    simp [hits, disjoint_iff_inter_eq_empty]
  rw [eq]
  exact_mod_cast card_filter_add_card_filter_not (s := H) (fun e => Disjoint W e)


lemma fiber_weight (hk : 3 ≤ k) (hd : 0 < d) (g : Regular V H k d) (W : Finset α)
    {z : ℝ} (hz : 0 < z) :
    ∑ M ∈ fiber V H W, z^M.card ≤
      exp (V.card * ((log (z*d) - k + 1) / k) + upperError k d V.card) *
      exp (W.card * (1 + log ((z*d)^(-1/(k : ℝ)))) - (hits H W).card / (d : ℝ)) := by
  by_cases h : (fiber V H W).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    positivity
  obtain ⟨M, hm⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd' : (0 : ℝ) < d := by positivity
  have he := (fiber_perfect g hm).2.2
  have heq : ∀ P ∈ fiber V H W, z^P.card = z^M.card := by
    intro P hp
    have hp' := (fiber_perfect g hp).2.2
    have hc : P.card = M.card := by
      exact_mod_cast (mul_left_cancel₀ hk'.ne'
        (show (k : ℝ) * P.card = k * (M.card : ℝ) by linarith))
    rw [hc]
  have hc : 0 < ((fiber V H W).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_,hm⟩
  rw [sum_congr rfl heq, sum_const, nsmul_eq_mul, ← exp_add, ← log_le_iff_le_exp (by positivity),
    log_mul hc.ne' (by positivity), log_pow, log_rpow (mul_pos hz hd'), log_mul hz.ne' hd'.ne']
  refine (add_le_add_left (fiber_log hk hd g hm) _).trans (le_of_eq ?_)
  have hb := balance g
  have hr := remove_count H W
  field_simp
  ring_nf
  linear_combination (d * ((k : ℝ) - log z - log d)) * he + k * hr + hb

theorem weighted_upper (hk : 3 ≤ k) (hd : 0 < d) (g : Regular V H k d) {z : ℝ}
    (hz : 0 < z) (hsmall : k * (exp 1 * (z*d)^(-1/(k : ℝ))) ≤ 1) :
    log (Z H z) ≤ V.card * pressure k d z + upperError k d V.card +
      V.card * (exp 1 * k * ((z*d)^(-1/(k : ℝ)))^2) := by
  let a := (z*d)^(-1/(k : ℝ))
  have ha : 0 < a := by unfold a; positivity
  let b := V.card * ((log (z*d) - k + 1) / k) + upperError k d V.card
  have he : Z H z = ∑ W ∈ V.powerset, ∑ M ∈ fiber V H W, z^M.card := by
    simp only [fiber, sum_filter]
    rw [sum_comm]
    unfold Z
    apply sum_congr rfl
    intro M _
    rw [sum_ite_eq, ite_eq_left_iff.mpr (fun h => (h (mem_powerset.mpr sdiff_subset)).elim)]
  rw [log_le_iff_le_exp (Z_pos hz), he]
  refine (sum_le_sum (fun W _ => fiber_weight hk hd g W hz)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (vacancy_sum g hd ha hsmall) (exp_pos b).le).trans ?_
  rw [← exp_add]
  unfold b a pressure
  exact le_of_eq (congrArg exp (by ring))

end Lee
