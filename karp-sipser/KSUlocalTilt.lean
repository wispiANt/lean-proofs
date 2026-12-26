module
public import KSUlocalCollision
public import KSUlocalPair
@[expose] public section
namespace ULocal
open KS KSRandom Finset KSAttachment
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {p X g : ℝ}

def wt (X g : ℝ) (H s : Finset I) :=
  X^s.card * Real.exp ((s ∩ H).card * g)

theorem wt_bound (hp : 0 ≤ p) (hq : p ≤ 1) (hx : 0 ≤ X)
    (D H : Finset I) (g : ℝ) :
    avg p (fun s => wt X g H (D ∩ s)) ≤
      Real.exp (p*X * (D.card + H.card * Real.exp g)) := by
  let f (i : I) := if i ∈ H then p*X*Real.exp g else p*X
  have nn (s : Finset I) : 0 ≤ wt X g H s := by unfold wt; positivity
  refine le_trans (b := avg p (fun s => ∑ J ∈ D.powerset, ind (cylinder J ∅ s) * wt X g H J)) ?_ ?_
  · apply avg_mono hp hq
    intro s
    have a := single_le_sum (s := D.powerset)
      (f := fun J => ind (cylinder J ∅ s) * wt X g H J)
      (fun J _ => mul_nonneg (ind_bounds _).1 (nn J)) (mem_powerset.mpr (inter_subset_left (s₂:=s)))
    rwa [ind_yes (show cylinder (D ∩ s) ∅ s from ⟨inter_subset_right,disjoint_empty_left _⟩),one_mul] at a
  rw [avg_sum]
  refine le_trans (b := ∏ i ∈ D, (f i + 1)) ?_ ?_
  · rw [prod_add_one]
    apply sum_le_sum
    intro J _
    have eq (i : I) : f i = (p*X) * (if i ∈ H then Real.exp g else 1) := by
      unfold f
      split <;> simp
    have int : J.filter (· ∈ H) = J ∩ H := by ext; simp
    exact le_of_eq (by
      simp_rw [eq]
      rw [avg_mul_right,avg_cyl _ _ _ (disjoint_empty_right _),card_empty,pow_zero,mul_one,
        prod_mul_distrib,← prod_filter,prod_const,prod_const,int,mul_pow,wt,
        Real.exp_natCast_mul,mul_assoc])
  refine le_trans (b := ∏ i ∈ D, Real.exp (f i)) ?_ ?_
  · exact prod_le_prod₀ (fun i _ => by unfold f; split <;> positivity)
      (fun i _ => Real.add_one_le_exp _)
  rw [← Real.exp_sum, Real.exp_le_exp]
  have h (i : I) : f i ≤ p*X + if i ∈ H then p*X*Real.exp g else 0 := by
    unfold f
    split <;> simp [mul_nonneg hp hx]
  refine (sum_le_sum (s:=D) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have sub : D.filter (· ∈ H) ⊆ H := fun _ a => (mem_filter.mp a).2
  linarith only [mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sub)) (show 0 ≤ p*X*Real.exp g by positivity)]

variable {n : ℕ} {c δ η ρ : ℝ}
def incident (W H : Finset (Fin n)) := (H ×ˢ W) ∪ (W ×ˢ H)

theorem inner_eq (W : Finset (Fin n)) (s : Board n) :
    inside W (U.net s) = internal W ∩ s := by
  classical
  ext ⟨i,j⟩
  simp only [inside,internal,mem_inter,mem_filter]
  by_cases h : i < j
  · simp [h,U.net,U.key,h.ne,min_eq_left h.le,max_eq_right h.le]
  simp [h]

theorem incident_eq (W H : Finset (Fin n)) (s : Board n) :
    (inside W (U.net s)).filter (fun e => e.1 ∈ H ∨ e.2 ∈ H) =
    (internal W ∩ s) ∩ incident W H := by
  rw [inner_eq]
  ext e
  simp only [incident,mem_filter,mem_inter,mem_internal,mem_union,mem_product]
  tauto

theorem tilted (W H : Finset (Fin n)) (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n < 1)
    (h : (H.card:ℝ) ≤ η*W.card) (small : η * Real.exp g ≤ 1) (hw : 0 < (W.card:ℝ)) :
    avg (c/n) (fun s => wt (n/W.card) g (incident W H) (internal W ∩ s)) ≤
      Real.exp (3*c*W.card) := by
  refine (wt_bound (div_nonneg hc.le hn.le) hp.le (by positivity) _ _ _).trans ?_
  rw [Real.exp_le_exp]
  have d : ((internal W).card:ℝ) ≤ (W.card:ℝ)^2 := by
    have b := card_filter_le (W ×ˢ W) (fun e => e.1 < e.2)
    rw [card_product] at b
    rw [sq]
    exact_mod_cast b
  have a : ((incident W H).card:ℝ) ≤ H.card*(W.card:ℝ)+W.card*(H.card:ℝ) := by
    have b := card_union_le (H ×ˢ W) (W ×ˢ H)
    rw [card_product,card_product] at b
    exact_mod_cast b
  have l : (internal W).card + (incident W H).card * Real.exp g ≤ 3*(W.card:ℝ)^2 := by
    linarith only [d,mul_le_mul_of_nonneg_right a (Real.exp_pos g).le,
      mul_le_mul_of_nonneg_right h (show 0 ≤ W.card * Real.exp g by positivity),
      mul_le_mul_of_nonneg_right small (sq_nonneg (W.card:ℝ))]
  exact (mul_le_mul_of_nonneg_left l (by positivity)).trans (le_of_eq (by field_simp))

end
end ULocal
