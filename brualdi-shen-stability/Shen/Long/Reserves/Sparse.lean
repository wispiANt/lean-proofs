module
public import Shen.Long.Reserves.Loss
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset
variable {I E : Type} [Fintype E]

private theorem dependency (S : Finset I) (V : I → E → ℝ)
    (h : Fintype.card E < S.card) :
    ∃ g : I → ℝ, (∀ e, ∑ i ∈ S, g i * V i e = 0) ∧ ∃ i ∈ S, 0 < g i := by
  classical
  have hd : ¬ LinearIndependent ℝ (fun i : S => V i) := by
    intro hl
    have hc := hl.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at hc
    omega
  obtain ⟨f,hf,z,hz⟩ := Fintype.not_linearIndependent_iff.mp hd
  let g (i : I) := if hi : i ∈ S then f ⟨i,hi⟩ else 0
  have hg (e) : ∑ i ∈ S, g i * V i e = 0 := by
    rw [sum_subtype S (F := inferInstanceAs (Fintype ↥S)) (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
    have ht := congrFun hf e
    simpa [sum_apply,g] using ht
  have hn : g z ≠ 0 := by simpa [g,z.property] using hz
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · exact ⟨fun i => -g i,fun e => by simp [neg_mul,hg],z,z.property,neg_pos.mpr hneg⟩
  exact ⟨g,hg,z,z.property,hpos⟩

/-- Remove at least one positive coordinate along a linear dependence,
stopping when the remaining support fits in the constraint dimension. -/
theorem sparsify [Fintype I] (V : I → E → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ e, ∑ i, u i * V i e = ∑ i, w i * V i e) ∧
      (univ.filter fun i => 0 < u i).card ≤ Fintype.card E := by
  classical
  let S := univ.filter fun i => 0 < w i
  have eq (e) : ∑ i, w i * V i e = ∑ i ∈ S, w i * V i e := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    have h : w i ≤ 0 := le_of_not_gt fun ht => hi (mem_filter.mpr ⟨mem_univ _,ht⟩)
    rw [h.antisymm (hw i),zero_mul]
  simp_rw [eq]
  have hp : ∀ i ∈ S, 0 < w i := fun i hi => (mem_filter.mp hi).2
  clear eq hw
  generalize S = T at *
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    by_cases h : T.card ≤ Fintype.card E
    · refine ⟨fun i => if i ∈ T then w i else 0,?_,?_,?_⟩
      · intro i; dsimp only; split; exact (hp i (by assumption)).le; exact le_rfl
      · intro e
        simp only [ite_mul,zero_mul,← sum_filter]
        simp
      · refine le_trans (card_le_card ?_) h
        intro i hi
        by_contra hn
        simp [hn] at hi
    obtain ⟨g,hg,hpos⟩ := dependency T V (by omega)
    obtain ⟨j,hj,hmin⟩ := exists_min_image (T.filter fun i => 0 < g i)
      (fun i => w i / g i) (by obtain ⟨z,hz,hg⟩ := hpos; exact ⟨z,mem_filter.mpr ⟨hz,hg⟩⟩)
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    let r := w j / g j
    have hr : 0 < r := div_pos (hp j hj) hj'
    let b i := w i - r * g i
    have hb (i) (hi : i ∈ T) : 0 ≤ b i := by
      apply sub_nonneg.mpr
      by_cases hgi : 0 < g i
      · exact (le_div_iff₀ hgi).mp (hmin i (mem_filter.mpr ⟨hi,hgi⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hgi)).trans (hp i hi).le
    let U := T.filter fun i => 0 < b i
    have hs : U ⊂ T := by
      refine ⟨filter_subset _ _,fun hn => ?_⟩
      have ht := (mem_filter.mp (hn hj)).2
      simp [b,r,div_mul_cancel₀ _ hj'.ne'] at ht
    obtain ⟨u,hu,heu,hcu⟩ := ih U hs b (fun i hi => (mem_filter.mp hi).2)
    refine ⟨u,hu,fun e => ?_,hcu⟩
    rw [heu]
    calc
      _ = ∑ i ∈ T, b i * V i e := by
        apply sum_subset (filter_subset _ _)
        intro i hi hn
        have he : b i ≤ 0 := le_of_not_gt fun ht => hn (mem_filter.mpr ⟨hi,ht⟩)
        rw [he.antisymm (hb i hi), zero_mul]
      _ = _ := by simp only [b,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hg,mul_zero,sub_zero]

end BrualdiShen.Long.Reserves
