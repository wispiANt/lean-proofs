module

public import FranklWangUniform.ModelRatio

@[expose] public section

namespace FranklWangUniform
open Finset
variable {n a k : ℕ} {U V E : Finset (Fin n)}

def threshold (k a : ℕ) (U : Finset (Fin n)) :=
  (layer n k).filter fun A => a ≤ (A ∩ U).card

theorem two_block (hd : Disjoint U V) (he : E ⊆ V) (hk : a + E.card ≤ k) :
    ((layer n k).filter fun A => (A ∩ U).card = a ∧ A ∩ V = E).card =
      U.card.choose a * (n-(U.card+V.card)).choose (k-(a+E.card)) := by
  rw [card_eq_sum_card_fiberwise (t := U.powersetCard a) (f := fun A => A ∩ U)
    (fun A ha => mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp ha).2.1⟩),
    ← card_powersetCard,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  have hdis := hd.mono hs he
  have eq : (((layer n k).filter fun A => (A ∩ U).card = a ∧ A ∩ V = E).filter
      fun A => A ∩ U = S) = (layer n k).filter fun A => A ∩ (U ∪ V) = S ∪ E := by
    ext A
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨ha,_,h₁⟩,h₂⟩
      exact ⟨ha,by rw [inter_union_distrib_left,h₁,h₂]⟩
    · rintro ⟨ha,heq⟩
      have x : A ∩ U = S := by
        ext v
        have := Finset.ext_iff.mp heq v
        have := @hs v
        have := @he v
        have := @disjoint_left.mp hd v
        simp only [mem_inter,mem_union] at *
        grind
      have y : A ∩ V = E := by
        ext v
        have := Finset.ext_iff.mp heq v
        have := @hs v
        have := @he v
        have := @disjoint_left.mp hd v
        simp only [mem_inter,mem_union] at *
        grind
      exact ⟨⟨ha,by rw [x,hc],y⟩,x⟩
  have ce := (card_union_eq_card_add_card.mpr hdis).trans (congrArg (· + E.card) hc)
  rw [eq,card_exact_trace _ (union_subset_union hs he) (ce.trans_le hk),
    card_union_eq_card_add_card.mpr hd,ce]

theorem threshold_change (hd : Disjoint U V) (hv : V.card = 2)
    (ha : 1 ≤ a) (hk : a+1 ≤ k) :
    (threshold k (a+1) (U ∪ V)).card + U.card.choose a * (n-(U.card+2)).choose (k-a) =
      (threshold k a U).card + U.card.choose (a-1) * (n-(U.card+2)).choose (k-(a+1)) := by
  let X := threshold k a U
  let Y := threshold k (a+1) (U ∪ V)
  have h (A : Finset (Fin n)) : (A ∩ (U ∪ V)).card = (A ∩ U).card + (A ∩ V).card := by
    rw [inter_union_distrib_left]
    exact card_union_eq_card_add_card.mpr (hd.mono inter_subset_right inter_subset_right)
  have loss : X \ Y = (layer n k).filter fun A => (A ∩ U).card = a ∧ A ∩ V = ∅ := by
    ext A
    simp only [X,Y,threshold,mem_sdiff,mem_filter,h,← card_eq_zero]
    grind
  have gain : Y \ X = (layer n k).filter fun A => (A ∩ U).card = a-1 ∧ A ∩ V = V := by
    ext A
    have e : A ∩ V = V ↔ (A ∩ V).card = 2 := by
      exact ⟨fun eq => by rw [eq,hv],fun eq =>
        eq_of_subset_of_card_le inter_subset_right (hv.trans_le eq.ge)⟩
    have l : (A ∩ V).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hv
    simp only [X,Y,threshold,mem_sdiff,mem_filter,h,e]
    grind
  have a₁ := two_block (a := a) (k := k) hd (empty_subset _) (by simp; omega)
  have a₂ := two_block (a := a-1) (k := k) hd (Subset.refl V) (by omega)
  rw [← loss,card_empty,hv,Nat.add_zero a] at a₁
  rw [← gain,hv,show a-1+2 = a+1 by omega] at a₂
  change Y.card + _ = X.card + _
  rw [← a₁,← a₂]
  have := card_sdiff_add_card X Y
  have h' := card_sdiff_add_card Y X
  rw [union_comm] at h'
  omega

theorem compare_products {m b z w : ℕ}
    (h : (b+1)*(w+1) ≤ (m-b)*(z-w)) :
    m.choose b * z.choose w ≤ m.choose (b+1) * z.choose (w+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos w))
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  rw [mul_mul_mul_comm,← Nat.choose_succ_right_eq,← Nat.choose_succ_right_eq]
  exact mul_mul_mul_comm _ _ _ _

theorem model_step_down {d l t i : ℕ} (hl : l < d) (ht : 1 ≤ t) (hi : i+1 < l)
    (hb : (t-1)*l ≤ (i+1)*(d-l+t-1)) :
    pairwiseModelDensity d l t (i+1) ≤ pairwiseModelDensity d l t i := by
  let n := d+l+t-1
  let k := l+t-1
  let U := (univ : Finset (Fin n)).filter fun v => v.val < t+2*i
  let W := (univ : Finset (Fin n)).filter fun v => v.val < t+2*(i+1)
  have hw : W.card = t+2*(i+1) := initial_size _ _ (by unfold n; omega)
  have hu : U.card = t+2*i := initial_size _ _ (by unfold n; omega)
  have hsub : U ⊆ W := fun v hv => mem_filter.mpr ⟨mem_univ _,by
    have := (mem_filter.mp hv).2
    omega⟩
  have hd : Disjoint U (W \ U) := disjoint_sdiff_self_right
  have hv : (W \ U).card = 2 := by rw [card_sdiff_of_subset hsub,hu,hw]; omega
  have e := threshold_change (k := k) (a := t+i) hd hv (by omega) (by unfold k; omega)
  rw [union_sdiff_of_subset hsub,hu] at e
  let b := t+i-1
  let z := n-(t+2*i+2)
  let w := k-(t+i+1)
  have he : b+1 = t+i := by unfold b; omega
  have hf : w+1 = k-(t+i) := by unfold w k; omega
  have le : (b+1)*(w+1) ≤ (t+2*i-b)*(z-w) := by
    rw [he,hf,show t+2*i-b = i+1 by unfold b; omega,
      show z-w = d-(i+1) by unfold z w k n; omega,
      show k-(t+i) = l-(i+1) by unfold k; omega]
    zify [show i+1 ≤ l by omega,show i+1 ≤ d by omega,show l ≤ d by omega,
      ht,show 1 ≤ d-l+t by omega] at hb ⊢
    nlinarith
  have h := compare_products le
  rw [he,hf] at h
  have hc : (threshold k (t+(i+1)) W).card ≤ (threshold k (t+i) U).card := by
    change (threshold k (t+i+1) W).card ≤ _
    exact Nat.le_of_add_le_add_right (e.trans_le (Nat.add_le_add_left h _))
  change density univ k (threshold k (t+(i+1)) W) ≤ density univ k (threshold k (t+i) U)
  have hs (a) (X : Finset (Fin n)) : threshold k a X ⊆ univ.powersetCard k := filter_subset _ _
  rw [density,density,inter_eq_left.mpr (hs _ _),inter_eq_left.mpr (hs _ _)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem all_model_ratios (p : EndpointParameters) {t i : ℕ}
    (ht : t = 2 ∨ t = 3) (hi : i < p.l) :
    pairwiseModelDensity p.d p.l t i ≤
        ((p.l + t - 1).descFactorial t : ℚ) / ((p.q + t - 1).descFactorial t : ℚ) *
          (1 + (if t = 2 then 1 / 4 else 9 / 10) * p.l / (p.l + 2 : ℚ)) := by
  induction i with
  | zero => exact eligible_ratio p ht hi (by simp)
  | succ i ih =>
    rcases le_total ((i+1)*(p.d-p.l+t-1)) ((t-1)*p.l) with h|h
    · exact eligible_ratio p ht hi h
    · exact (model_step_down p.l_lt_d (by omega) hi h).trans (ih (by omega))

theorem ratios_of_model_bound (b : PairwiseModelBound) : PairwiseRatioBound := by
  intro p t ht F hu hi
  obtain ⟨i,hle,h⟩ := b (d := p.d) (L := p.l) (t := t) (by omega) p.one_le_l p.l_lt_d.le hu hi
  exact h.trans (all_model_ratios p ht hle)

end FranklWangUniform
