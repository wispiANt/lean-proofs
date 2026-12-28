module

public import Mathlib.Tactic
public import Joined.TreeMeanAccounting

@[expose] public section

open Finset
namespace Window.Pairs
set_option maxHeartbeats 1600000

private noncomputable def potential (q b g : ℕ) : ℝ :=
  if 2 ≤ g then 4 / ((g : ℝ) - 1) else 8 * 2^(q+2-b)

private theorem bounds (q b g : ℕ) :
    0 ≤ potential q b g ∧ potential q b g ≤ 8 * 2^(q+2) := by
  unfold potential
  split
  · rename_i h
    have hg : (2 : ℝ) ≤ g := by exact_mod_cast h
    have ht : 1 ≤ (2 : ℝ)^(q+2) := one_le_pow₀ (by norm_num)
    constructor
    · exact div_nonneg (by norm_num) (by linarith)
    · exact le_trans (show 4 / ((g : ℝ)-1) ≤ 4 from
        (div_le_iff₀ (by linarith)).mpr (by linarith)) (by linarith)
  · constructor
    · positivity
    · gcongr
      · norm_num
      · omega

private theorem edge (q b g a h : ℕ)
    (hb : 0 < b) (ha : a < b) (hg : g ≤ b)
    (hsmall : g ≤ 1 → b ≤ q+2) (hd : 2*h ≤ g+1) :
    1 / (b : ℝ) + 3/2 * potential q b g ≤ potential q a h := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h₁ := (div_le_one (by linarith : 0 < (b : ℝ))).mpr hb'
  unfold potential
  by_cases h2 : 2 ≤ g
  · rw [ite_eq_left h2]
    have hgr : (2 : ℝ) ≤ g := by exact_mod_cast h2
    have hg' : 0 < (g : ℝ)-1 := by linarith
    split
    · rename_i hh
      have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
      have hhr : 0 < (h : ℝ)-1 := by linarith
      have hgb : (g : ℝ) ≤ b := by exact_mod_cast hg
      have hd' : 2*(h : ℝ) ≤ g+1 := by exact_mod_cast hd
      calc
        _ ≤ 1 / ((g : ℝ)-1) + 3/2 * (4 / ((g : ℝ)-1)) :=
          add_le_add (one_div_le_one_div_of_le hg' (by linarith)) le_rfl
        _ = 7 / ((g : ℝ)-1) := by ring
        _ ≤ _ := (div_le_div_iff₀ hg' hhr).mpr (by linarith)
    · have ht : 1 ≤ (2 : ℝ)^(q+2-a) := one_le_pow₀ (by norm_num)
      have hu : 4 / ((g : ℝ)-1) ≤ 4 := (div_le_iff₀ hg').mpr (by linarith)
      linarith
  · rw [ite_eq_right h2, ite_eq_right (show ¬2 ≤ h by omega)]
    have hs := hsmall (by omega)
    have ht : 1 ≤ (2 : ℝ)^(q+2-b) := one_le_pow₀ (by norm_num)
    have hu : (2 : ℝ)^(q+2-b+1) ≤ 2^(q+2-a) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hu
    linarith

theorem artificial_energy_tree {ι : Type*} [DecidableEq ι]
    (nodes internal leaves : Finset ι) (root : ι) (left right : ι → ι)
    (rows groups : ι → ℕ) (q : ℕ)
    (mean risk loss extra : ι → ℝ) (r K C cap : ℝ)
    (hr : 0 < r) (hK : 0 < K) (hC : 0 ≤ C)
    (hroot : root ∈ nodes) (hcap : mean root ≤ r*cap)
    (hpart : internal ∪ leaves = nodes) (hdisj : Disjoint internal leaves)
    (hchildren : ∀ f : ι → ℝ, (∑ i ∈ internal, (f (left i) + f (right i))) =
      ∑ i ∈ nodes.erase root, f i)
    (hedge : ∀ i ∈ internal, ∀ j, j = left i ∨ j = right i →
      0 < rows i ∧ rows j < rows i ∧ groups i ≤ rows i ∧
      (groups i ≤ 1 → rows i ≤ q+2) ∧ 2*groups j ≤ groups i + 1)
    (hrisk : ∀ i, 0 ≤ risk i) (he : ∀ i ∈ internal, 0 ≤ extra i)
    (hrec : ∀ i ∈ internal, risk i ≤ (3/2 : ℝ)*(risk (left i)+risk (right i)) + extra i)
    (hlocal : ∀ i ∈ internal, mean (left i) + mean (right i) ≤
      mean i + loss i + C/K * ((risk (left i) + risk (right i)) / rows i)) :
    (∑ i ∈ leaves, mean i) / r ≤ cap + (∑ i ∈ internal, loss i) / r +
      C/K * (8 * 2^(q+2)) * ((∑ i ∈ internal, extra i) + ∑ i ∈ leaves, risk i) / r := by
  let w (i : ι) := potential q (rows i) (groups i)
  let W : ℝ := 8 * 2^(q+2)
  let adj (i : ι) := mean i - C/K * w i * risk i
  let cost (i : ι) := loss i + C/K * W * extra i
  have hck : 0 ≤ C/K := by positivity
  have wb (i : ι) : 0 ≤ w i ∧ w i ≤ W := bounds _ _ _
  have hstep (i : ι) (hi : i ∈ internal) :
      adj (left i) + adj (right i) ≤ adj i + cost i := by
    have hchild (j : ι) (hj : j = left i ∨ j = right i) :
        (1 / (rows i : ℝ) + 3/2 * w i) * risk j ≤ w j * risk j := by
      obtain ⟨hb,ha,hg,hs,hd⟩ := hedge i hi j hj
      exact mul_le_mul_of_nonneg_right (edge _ _ _ _ _ hb ha hg hs hd) (hrisk j)
    have hcon : (risk (left i) + risk (right i)) / rows i + w i * risk i ≤
        w (left i) * risk (left i) + w (right i) * risk (right i) + W * extra i := by
      rw [div_eq_mul_one_div]
      linarith only [hchild _ (.inl rfl), hchild _ (.inr rfl),
        mul_le_mul_of_nonneg_left (hrec i hi) (wb i).1,
        mul_le_mul_of_nonneg_right (wb i).2 (he i hi)]
    unfold adj cost
    linarith only [hlocal i hi, mul_le_mul_of_nonneg_left hcon hck]
  have hroot' : adj root ≤ r*cap :=
    (sub_le_self _ (mul_nonneg (mul_nonneg hck (wb root).1) (hrisk root))).trans hcap
  have ht := artificial_tree_mean_accounting nodes internal leaves root adj cost left right
    hroot hpart hdisj (hchildren adj) hstep r cap ((∑ i ∈ internal, cost i)/r)
    hr hroot' (by rw [mul_div_cancel₀ _ hr.ne'])
  have hl : (∑ i ∈ leaves, mean i) ≤ (∑ i ∈ leaves, adj i) +
      C/K*W*(∑ i ∈ leaves, risk i) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold adj
    exact sub_add_cancel (mean i) (C/K*w i*risk i) |>.symm.le.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (wb i).2 hck) (hrisk i)))
  unfold cost at ht
  rw [sum_add_distrib, ← mul_sum] at ht
  refine (div_le_div_of_nonneg_right hl hr.le).trans ?_
  rw [add_div]
  refine (add_le_add ht le_rfl).trans_eq ?_
  unfold W
  ring

end Window.Pairs
