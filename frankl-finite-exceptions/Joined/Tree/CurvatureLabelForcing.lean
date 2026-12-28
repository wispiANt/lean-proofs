module

public import Joined.MergerPoolSampling
public import Joined.Tree.CurvatureTruncatedScore

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Swapping two positions of a uniform order changes the sum on a
fixed positional set by at most four coefficient suprema. -/
theorem curvature_label_swap_score {n : ℕ} (A : Row n)
    (p : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ x, |c x| ≤ M) (s t : Fin n) :
    |(∑ x ∈ (Equiv.swap s t).trans p • A, c x)-(∑ x ∈ p • A, c x)| ≤ 4*M := by
  have he (q : Equiv.Perm (Fin n)) : (∑ x ∈ q • A, c x) = ∑ x ∈ A, c (q x) := by
    rw [← image_smul]
    exact sum_image q.injective.injOn
  rw [he,he,← sum_sub_distrib]
  let F (x : Fin n) := c (p (Equiv.swap s t x))-c (p x)
  change |∑ x ∈ A, F x| ≤ _
  have hz (x : Fin n) (hx : x ∈ A) (hx' : x ∉ A ∩ {s,t}) : F x = 0 := by
    have hst : x ∉ ({s,t} : Row n) := fun h => hx' (mem_inter.mpr ⟨hx,h⟩)
    simp only [mem_insert,mem_singleton,not_or] at hst
    simp only [F,Equiv.swap_apply_of_ne_of_ne hst.1 hst.2,sub_self]
  rw [← sum_subset inter_subset_left hz]
  have hF (x : Fin n) : |F x| ≤ 2*M := (abs_sub _ _).trans ((add_le_add (hc _) (hc _)).trans_eq (by ring))
  have hcard : (A ∩ {s,t}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (card_insert_le _ _ |>.trans (by simp))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hF x).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hcard' : ((A ∩ {s,t}).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ 2*M)).trans_eq ?_
  ring

/-- Two prescribed label positions can be imposed by two positional
transpositions. This maps any position fiber bijectively to the
target fiber. -/
theorem curvature_force_label_positions {n : ℕ} (A : Row n)
    (c : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ x, |c x| ≤ M)
    (x y : Fin n) (hxy : x ≠ y) (s t : Fin n) (hst : s ≠ t) :
    let hist (p : Equiv.Perm (Fin n)) := (p.symm x,p.symm y)
    ∀ uv ∈ (univ : Finset (Equiv.Perm (Fin n))).image hist,
      ∃ e : Equiv.Perm (Equiv.Perm (Fin n)),
      (∀ p, hist p = uv ↔ hist (e p) = (s,t)) ∧
      (∀ p, hist p = uv →
        |(∑ j ∈ (e p) • A, c j)-(∑ j ∈ p • A, c j)| ≤ 8*M) := by
  intro hist uv huv
  obtain ⟨p,_,hp⟩ := mem_image.mp huv
  let a := Equiv.swap s uv.1
  let b := Equiv.swap (a t) uv.2
  let d := a.trans b
  have huv' : uv.1 ≠ uv.2 := by
    rw [← hp]
    exact fun he => hxy (p.symm.injective he)
  have hds : d s = uv.1 := by
    change b (a s) = uv.1
    rw [show a s = uv.1 from Equiv.swap_apply_left _ _]
    have hA : uv.1 ≠ a t := by
      rw [← show a s = uv.1 from Equiv.swap_apply_left _ _]
      exact fun h => hst (a.injective h)
    exact Equiv.swap_apply_of_ne_of_ne hA huv'
  have hdt : d t = uv.2 := Equiv.swap_apply_left _ _
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun p => d.trans p
      invFun := fun p => d.symm.trans p
      left_inv := fun p => by ext k; simp
      right_inv := fun p => by ext k; simp }
  refine ⟨e,?_,?_⟩
  · intro q
    have hEq (u v : Fin n) : d.symm u = v ↔ u = d v := by
      constructor
      · intro h
        exact (congrArg d h).symm.trans (by simp) |>.symm
      · rintro rfl
        simp
    change (q.symm x,q.symm y) = uv ↔ (d.symm (q.symm x),d.symm (q.symm y)) = (s,t)
    rw [Prod.mk.injEq,Prod.mk.injEq,hEq,hEq,hds,hdt]
  · intro q _
    have ha := curvature_label_swap_score A (b.trans q) c M hM hc s uv.1
    have hb := curvature_label_swap_score A q c M hM hc (a t) uv.2
    change |(∑ j ∈ (d.trans q) • A,c j)-(∑ j ∈ q • A,c j)| ≤ _
    rw [show d.trans q = a.trans (b.trans q) by rfl]
    refine (abs_sub_le _ (∑ j ∈ (b.trans q) • A,c j) _).trans ?_
    exact (add_le_add ha hb).trans_eq (by ring)

end WindowTree
