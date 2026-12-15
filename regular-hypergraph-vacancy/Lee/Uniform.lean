module

public import Lee.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lee
open Real Finset Filter
open scoped Topology
variable {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)} {d k : ℕ}

lemma order_ge (hk : 2 ≤ k) (g : Regular V H k d) (hv : V.Nonempty) : d ≤ V.card := by
  obtain ⟨v, hv⟩ := hv
  let S := H.filter fun e => v ∈ e
  have hd : (S : Set (Finset α)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e he f hf h
    obtain ⟨he, hve⟩ := mem_filter.mp he
    obtain ⟨hf, hvf⟩ := mem_filter.mp hf
    apply disjoint_left.mpr
    intro x hx hy
    have hle := g.linear e he f hf h
    exact (mem_erase.mp hx).1 (card_le_one.mp hle x
      (mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2⟩) v (mem_inter.mpr ⟨hve,hvf⟩))
  have hs : S.biUnion (fun e => e.erase v) ⊆ V :=
    biUnion_subset.mpr fun e he => (erase_subset _ _).trans (g.edges e (mem_filter.mp he).1)
  have h := card_le_card hs
  rw [card_biUnion hd] at h
  refine le_trans ?_ h
  calc
    d = ∑ _e ∈ S, 1 := by simp [S, g.degree v hv]
    _ ≤ _ := sum_le_sum fun e he => by
      rw [card_erase_of_mem (mem_filter.mp he).2, g.uniform e (mem_filter.mp he).1]; omega

noncomputable def upperRate (k d : ℕ) := (d : ℝ)^(-1 / (k-1 : ℝ))

lemma boundary (hk : 3 ≤ k) (hd : 0 < d) (g : Regular V H k d) (hv : V.Nonempty) :
    upperError k d V.card ≤ 13 * (k-1 : ℝ) * V.card * upperRate k d := by
  have hdn : (d : ℝ) ≤ V.card := by exact_mod_cast order_ge (by omega) g hv
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn := hd'.trans hdn
  have hp : (0 : ℝ) < V.card := by linarith
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (V.card : ℝ)^(1/2 : ℝ) ≤ V.card * upperRate k d := by
    calc
      _ = V.card * (V.card : ℝ)^(-1/2 : ℝ) := by
        rw [show (1/2 : ℝ) = 1 + (-1/2) by norm_num, Real.rpow_add hp, Real.rpow_one]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        exact (Real.rpow_le_rpow_of_exponent_le hn
          (show (-1/2 : ℝ) ≤ -1/(k-1 : ℝ) by rw [le_div_iff₀ (by linarith)]; linarith)).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) hdn (by
            exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)))
  have ha := Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 1/2)
  have hb := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/2)
  have hc : 1 + log V.card ≤ 3 * V.card * upperRate k d := by linarith
  unfold upperError
  unfold upperRate at *
  linarith only [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ k-1)]

lemma scale_square (hk : 3 ≤ k) (hd : 0 < d) : scale k d ^ 2 ≤ upperRate k d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold scale upperRate
  rw [← Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ d)]
  apply Real.rpow_le_rpow_of_exponent_le hd'
  push_cast
  have : (0 : ℝ) < k-1 := by linarith
  field_simp
  linarith

theorem uniform_upper (hk : 3 ≤ k) {lo : ℝ} (hlo : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
      (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
      ∀ z : ℝ, lo ≤ z → log (Z H z) - V.card * pressure k d z ≤
        C * V.card * upperRate k d := by
  let b := lo^(-1/(k : ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have ht : Tendsto (fun d => k * (exp 1 * (b * scale k d))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (div_pos one_pos hp)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, scale, neg_div] using
      (((h.const_mul b).const_mul (exp 1)).const_mul (k : ℝ))
  refine ⟨13 * (k-1 : ℝ) + exp 1 * k * b^2, by
    have : (0 : ℝ) < k-1 := by linarith
    positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds zero_lt_one)] with d hd h
  intro α inst V H g z hz
  have hz' := hlo.trans_le hz
  by_cases hv : V.Nonempty
  swap
  · have he : H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hc := card_le_card (g.edges e he)
      rw [g.uniform e he, not_nonempty_iff_eq_empty.mp hv, card_empty] at hc
      omega
    have hm : matchings H = {∅} := by ext; simp [mem_matchings, he]; aesop
    simp [Z, hm, not_nonempty_iff_eq_empty.mp hv]
  have he : (z*d)^(-1/(k : ℝ)) ≤ b * scale k d := by
    rw [Real.mul_rpow hz'.le (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hlo hz
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)) (scale_pos k hd).le
  have hs := weighted_upper hk hd g hz' (le_trans (by gcongr) (le_of_lt h))
  have hs' := (pow_le_pow_left₀ (by positivity) he 2).trans (by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (scale_square hk hd) (sq_nonneg b) :
    (b * scale k d)^2 ≤ b^2 * upperRate k d)
  linarith only [hs, boundary hk hd g hv, mul_le_mul_of_nonneg_left hs'
    (by positivity : (0 : ℝ) ≤ V.card * (exp 1 * k))]

end Lee
