module

public import Shen.Long.Reserves.Plan

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {k n : ℕ} {A : Board (2*k) n} {G : Groups A} {C : ∀ i, Column G i}

private def pos (A : Board (2*k) n) (i : Fin n) := univ.filter fun a => A a i = 1

private theorem pos_card (h : Balanced A) (i : Fin n) : (pos A i).card = k := by
  have he : (2 : ℤ) * (pos A i).card - (2*k : ℕ) = ∑ a, A a i := by
    have hu : ((pos A i).card : ℤ) = ∑ a, if A a i = 1 then (1 : ℤ) else 0 := by
      rw [← sum_filter]; simp [pos]
    rw [hu, mul_sum, show ((2*k : ℕ) : ℤ) = ∑ _a : Fin (2*k), (1 : ℤ) by simp,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rcases h.signs a i with ha|ha <;> simp [ha]
  rw [h.cols] at he
  omega

variable {i : Fin n}

private theorem pos_iff (a) : a ∈ pos A i ↔ A a i = 1 := by simp [pos]

private theorem neg_iff (h : Balanced A) (a) : a ∈ (pos A i)ᶜ ↔ A a i = -1 := by
  rw [mem_compl,pos_iff]
  rcases h.signs a i with ha|ha <;> omega

private def encode (h : Balanced A) (M : Matching A) (i : Fin n) :
    ↥(pos A i) ≃ ↥((pos A i)ᶜ) where
  toFun a := ⟨M.mate i a, (neg_iff h _).mpr (by rw [M.flip,(pos_iff _).mp a.property])⟩
  invFun b := ⟨M.mate i b, (pos_iff _).mpr (by rw [M.flip,(neg_iff h _).mp b.property]; simp)⟩
  left_inv _ := Subtype.ext (M.inv i _)
  right_inv _ := Subtype.ext (M.inv i _)

private theorem decode_flip (h : Balanced A) (e : ↥(pos A i) ≃ ↥((pos A i)ᶜ)) (a) :
    A (mate _ e a) i = -A a i := by
  by_cases ha : a ∈ pos A i
  · rw [(pos_iff _).mp ha,← neg_iff h,mem_compl,mate_mem]
    exact not_not.mpr ha
  · rw [(neg_iff h _).mp (mem_compl.mpr ha),neg_neg,← pos_iff,mate_mem]
    exact ha

private theorem count_arc (M : Matching A) (L : Fin k ≃ ↥(pos A i)) (a b : Fin (2*k)) :
    ∑ x, (if (L x).val = a ∧ M.mate i (L x) = b then (1 : ℝ) else 0) =
      if A a i = 1 ∧ M.mate i a = b then 1 else 0 := by
  by_cases ha : a ∈ pos A i
  · let z := L.symm ⟨a,ha⟩
    have hz : (L z).val = a := by simp [z]
    rw [sum_eq_single_of_mem z (mem_univ _), hz]
    · simp [(pos_iff _).mp ha]
    · intro x _ hx
      have hn : (L x).val ≠ a := fun he => hx (L.injective (Subtype.ext (he.trans hz.symm)))
      simp [hn]
  have hn (x) : (L x).val ≠ a := fun he => ha (he ▸ (L x).property)
  simp [hn,mt (pos_iff _).mpr ha]

private theorem weight_eq (h : Balanced A) (M : Matching A) (L : Fin k ≃ ↥(pos A i))
    (a b : Fin (2*k)) :
    ∑ x, ((if (L x).val = a ∧ M.mate i (L x) = b then (1 : ℝ) else 0) -
      (if (L x).val = b ∧ M.mate i (L x) = a then (1 : ℝ) else 0)) =
      (M.weight a b i : ℝ) := by
  simp only [sum_sub_distrib,count_arc,← M.reverse i a b,Matching.weight]
  by_cases he : M.mate i a = b
  · have hf := M.flip i a
    rw [he] at hf
    rcases h.signs a i with ha|ha <;> simp [he,hf,ha]
  simp [he]

theorem Plan.split_error (plan : Plan G C) (P : Matching A)
    (hf : ∀ i ∉ plan.split, P.mate i = (C i).run (plan.choice i)) (a b : Fin (2*k)) :
    (∑ i : ↥plan.split, (P.weight a b i : ℝ)) -
      ∑ i : ↥plan.split, ∑ t, plan.w i.val t * ((matching C t).weight a b i : ℝ) =
    (P.skew a b : ℝ) := by
  rw [← sum_sub_distrib]
  let D i := (P.weight a b i : ℝ) - ∑ t, plan.w i t * ((matching C t).weight a b i : ℝ)
  have he (i) (_ : i ∈ univ) (hi : i ∉ plan.split) : D i = 0 := by
    have hw : P.weight a b i = (matching C (plan.choice i)).weight a b i := by
      unfold Matching.weight
      rw [hf i hi]
      rfl
    simp [D,plan.fixed i hi,ite_mul,hw]
  change ∑ i : ↥plan.split, D i.val = _
  rw [← sum_subtype plan.split (p := fun i => i ∈ plan.split)
    (F := inferInstanceAs (Fintype ↥plan.split)) (fun _ => Iff.rfl) D,
    sum_subset (subset_univ _) he]
  simp only [D,sum_sub_distrib,plan.skew,sub_zero,Matching.skew,Int.cast_sum]

/-- Only split columns enter the permutation rounding problem. Restore
the fixed choices elsewhere and use integrality after the strict bound. -/
theorem bridge (h : Balanced A) (plan : Plan G C) (d : ℕ) (u v : Fin d → Fin (2*k))
    (hunit : ∀ a b : Fin (2*k), ∑ j, |(if a = u j ∧ b = v j then (1:ℝ) else 0) -
      (if a = v j ∧ b = u j then (1:ℝ) else 0)| ≤ 1)
    (round : ∀ (w : ↥plan.split → Fin k → Fin k → Fin d → ℝ),
      (∀ i x y, ∑ j, |w i x y j| ≤ 1) →
      ∀ F : ↥plan.split → Fin (factors k) → Equiv.Perm (Fin k),
      ∃ H : ↥plan.split → Equiv.Perm (Fin k),
        ∑ j, |(∑ i, ∑ x, w i x (H i x) j) -
          ∑ i, ∑ t, plan.w i.val t * ∑ x, w i x (F i t x) j| < 4*(d:ℝ)+1) :
    ∃ P : Matching A, (∀ i ∉ plan.split, P.mate i = (C i).run (plan.choice i)) ∧
      (∑ j, |P.skew (u j) (v j)| ≤ (↑(4*d) : ℤ)) := by
  let L (i : ↥plan.split) : Fin k ≃ ↥(pos A i.val) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,pos_card h])
  let R (i : ↥plan.split) : Fin k ≃ ↥((pos A i.val)ᶜ) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin,pos_card h]; omega)
  let F (i : ↥plan.split) (t : Fin (factors k)) : Equiv.Perm (Fin k) :=
    ((L i).trans (encode h (matching C t) i)).trans (R i).symm
  let w (i : ↥plan.split) (x y : Fin k) (j : Fin d) :=
    (if (L i x).val = u j ∧ (R i y).val = v j then (1:ℝ) else 0) -
    (if (L i x).val = v j ∧ (R i y).val = u j then (1:ℝ) else 0)
  obtain ⟨H,hH⟩ := round w (fun i x y => hunit _ _) F
  let E (i : ↥plan.split) := ((L i).symm.trans (H i)).trans (R i)
  let P : Matching A := {
    mate := fun i => if hi : i ∈ plan.split then mate (pos A i) (E ⟨i,hi⟩)
      else (C i).run (plan.choice i)
    inv := by
      intro i
      split
      · exact mate_inv _ _
      · exact (C i).inv _
    flip := by
      intro i a
      split
      · exact decode_flip h _ _
      · exact (C i).flip _ _ }
  have hf (i) (hi : i ∉ plan.split) : P.mate i = (C i).run (plan.choice i) := by
    simp [P,hi]
  refine ⟨P,hf,?_⟩
  have convertWeight (M : Matching A) (i : ↥plan.split) (g : Equiv.Perm (Fin k))
      (hg : ∀ x, (R i (g x)).val = M.mate i (L i x)) (j) :
      ∑ x, w i x (g x) j = (M.weight (u j) (v j) i : ℝ) := by
    simp only [w,hg]
    exact weight_eq h M (L i) _ _
  have hwF (i t j) : ∑ x, w i x (F i t x) j =
      ((matching C t).weight (u j) (v j) i : ℝ) := by
    apply convertWeight
    intro x
    simp [F,encode]
  have hwH (i j) : ∑ x, w i x (H i x) j = (P.weight (u j) (v j) i : ℝ) := by
    apply convertWeight
    intro x
    have he : P.mate i = mate _ (E i) := by simp [P,i.property]
    rw [he,mate_left]
    simp [E]
  simp only [hwF,hwH,plan.split_error P hf] at hH
  have ht : ∑ j, |P.skew (u j) (v j)| < (↑(4*d) : ℤ) + 1 := by
    exact_mod_cast hH
  omega

end BrualdiShen.Long.Reserves
