module

public import Joined.WindowHomogeneous.PathMean
public import Joined.WindowMerge.BackwardReferenceBound
public import Joined.WindowMerge.BernoulliProductWeights

@[expose] public section

/-! Lemma 12.4(b) on the row path: tested on functions of the count and the row at time `s`,
the score at time `0` is `V_s+s`, up to `O(τ|s|)` in `L²`. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

theorem marks_first {ι : Type*} [Fintype ι] [DecidableEq ι] (a b h : ι → ℝ)
    (hab : ∀ i, a i+b i ≠ 0) :
    ∑ x : ι → Bool, (∏ i, if x i = true then a i else b i)*
        (∑ j, if x j = true then h j else 0) =
      (∏ i, (a i+b i))*∑ j, h j*(a j/(a j+b j)) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h₁ (x : ι → Bool) : (∏ i, if x i = true then a i else b i)*
      (if x j = true then h j else 0) =
      h j*∏ i, if x i = true then a i else Function.update b j 0 i := by
    by_cases hx : x j = true
    · rw [ite_eq_left hx,mul_comm]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hx]
      · rw [Function.update_of_ne hij]
    · rw [ite_eq_right hx,mul_zero]
      symm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) ?_)
      simp [hx]
  simp_rw [h₁]
  rw [← mul_sum,sum_marks,← mul_prod_erase univ _ (mem_univ j),
    ← mul_prod_erase univ (fun i => a i+b i) (mem_univ j)]
  have h₂ : ∏ i ∈ univ.erase j, (a i+Function.update b j 0 i) =
      ∏ i ∈ univ.erase j, (a i+b i) := prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [h₂,Function.update_self,add_zero]
  have := hab j
  field_simp

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ s : ℝ}

/-- The conditional mean of `V₀-V_s` given the count and the final arrangement. -/
noncomputable def backDrift (d m : ℕ) (v : Fin N → ℝ) (s : ℝ) (n : ℕ)
    (p : RowPos d m ≃ Fin N) : ℝ :=
  ∑ i : ↥(slotSet d (range n)), -poolSlot v i.val.val p*
    (swapProb (-pathRate d s) v i.val.val p/(1-pathRate d s*poolSlot v i.val.val p))

def arrScore (g : Fin N → ℝ) (p : RowPos d m ≃ Fin N) : ℝ := ∑ x ∈ referencePool p, g x

theorem score_back {n : ℕ} (b : Marks d n) (p : RowPos d m ≃ Fin N) (g : Fin N → ℝ) :
    arrScore g (swapped b p)-arrScore g p =
      ∑ i, if b i = true then -poolSlot g i.val.val p else 0 := by
  unfold arrScore
  rw [swapped_score,sub_sub_cancel_left,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem pathMean_back (h : PathOk d N v τ s) (F : ℕ → (RowPos d m ≃ Fin N) → ℝ) :
    pathMean d m v s (fun n p p' => F n p'*(arrScore v p-arrScore v p')) =
      finalMean d m v s (fun n p => F n p*backDrift d m v s n p) := by
  rw [pathMean_reverse]
  unfold finalMean
  refine sum_congr rfl fun n _ => ?_
  congr 2; funext p
  have h₁ := marks_first (fun i : ↥(slotSet d (range n.val)) => swapProb (-pathRate d s) v i.val.val p)
    (fun i => 1-swapProb (pathRate d s) v i.val.val p) (fun i => -poolSlot v i.val.val p)
    fun i => by
      rw [prob_add]
      have := abs_le.mp (h.gap i.val p)
      linarith
  simp_rw [prob_add] at h₁
  rw [← pairWeight_slots s v (count_le n) p] at h₁
  calc _ = F n p*∑ b : Marks d n.val, backWeight (pathRate d s) v p b*
        (∑ j, if b j = true then -poolSlot v j.val.val p else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [score_back]; ring
    _ = F n p*(pairWeight v (slotL d m) (slotR d m) (-s*d/rowRate d) n p*
        backDrift d m v s n p) := congrArg (fun x => F n p*x) h₁
    _ = _ := by ring

theorem referenceMean_eq (F : (RowPos d m ≃ Fin N) → ℝ) : referenceMean F = arrMean F := by
  change (∑ p, (1:ℝ)*F p)/_ = _
  simp only [one_mul]; rfl


theorem drift_energy [Nonempty (RowPos d m ≃ Fin N)] (h : PathOk d N v τ s) (hs : 0 ≤ s)
    (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) :
    (arrMean fun p : RowPos d m ≃ Fin N => pairWeight v (slotL d m) (slotR d m)
        (-s*d/rowRate d) n p*(backDrift d m v s n p-s)^2) =
      backwardReferenceEnergy (I := Fin 0) (O := Fin m) (slotSet d (range n.val)) v
        (pathRate d s) s := by
  have hc : 0 ≤ pathRate d s := by unfold pathRate rowRate; positivity
  rw [← referenceMean_eq,← reference_initial_orientation_uniform (slotSet d (range n.val)) v]
  unfold backwardReferenceEnergy
  congr 1; funext p
  rw [bernoulli_product_integral,sum_div]
  refine sum_congr rfl fun b _ => ?_
  set c := pathRate d s with hcdef
  set b' : Marks d n.val := fun j => decide (b j ≠ decide (poolSlot v j.val.val p ≤ 0)) with hb
  change pairWeight v (slotL d m) (slotR d m) (-s*d/rowRate d) n (swapped b' p)*
    (backDrift d m v s n (swapped b' p)-s)^2/_ = _
  have hg (i : ↥(slotSet d (range n.val))) : poolSlot v i.val.val (swapped b' p) =
      if b i = true then -|poolSlot v i.val.val p| else |poolSlot v i.val.val p| := by
    rw [slot_swapped]
    by_cases h₀ : poolSlot v i.val.val p ≤ 0
    · rw [abs_of_nonpos h₀]
      by_cases h₁ : b i = true <;> simp [hb,h₀,h₁]
    · rw [abs_of_pos (not_le.mp h₀)]
      by_cases h₁ : b i = true <;> simp [hb,h₀,h₁]
  have hcg (i : ↥(slotSet d (range n.val))) : 0 ≤ c*|poolSlot v i.val.val p| ∧
      c*|poolSlot v i.val.val p| ≤ 1/4 := by
    refine ⟨by positivity,?_⟩
    have := h.gap i.val p
    rwa [abs_mul,abs_of_nonneg hc] at this
  have hQ : backDrift d m v s n (swapped b' p) = ∑ j : ↥(slotSet d (range n.val)),
      if b j = true then c*|poolSlot v j.val.val p|^2/(1+c*|poolSlot v j.val.val p|) else 0 := by
    unfold backDrift
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨h₁,h₂⟩ := hcg i
    rw [hg i,← hcdef]
    unfold swapProb
    rw [hg i]
    by_cases hbi : b i = true
    · simp only [hbi,if_true]
      rw [neg_mul_neg,max_eq_left h₁,mul_neg,sub_neg_eq_add]; ring
    · rw [ite_eq_right hbi,ite_eq_right hbi,neg_mul c,max_eq_right (by linarith)]; simp
  have hW : pairWeight v (slotL d m) (slotR d m) (-s*d/rowRate d) n (swapped b' p)/
      (Fintype.card (↥(slotSet d (range n.val)) → Bool) : ℝ) =
      ∏ i : ↥(slotSet d (range n.val)), if b i = true then
        ((Set.projIcc 0 1 pool_mark_unit_interval
          ((1+c*|poolSlot v i.val.val p|)/(1+1)) : Set.Icc (0:ℝ) 1) : ℝ)
        else 1-(Set.projIcc 0 1 pool_mark_unit_interval
          ((1+c*|poolSlot v i.val.val p|)/(1+1)) : Set.Icc (0:ℝ) 1) := by
    rw [pairWeight_slots s v (count_le n),Fintype.card_fun,Fintype.card_bool]
    push_cast
    rw [← Finset.card_univ,← prod_const,← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨h₁,h₂⟩ := hcg i
    rw [hg i,← hcdef,min_eq_right (by linarith),max_eq_right (by linarith)]
    by_cases hbi : b i = true
    · simp only [hbi,if_true]; ring
    · rw [ite_eq_right hbi,ite_eq_right hbi]; ring
  rw [hQ,mul_div_right_comm,hW]

end WindowHomogeneous
