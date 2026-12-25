module

public import Shen.Structure.Circulation.Augment
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section
namespace BrualdiShen.Circulation
open Finset
variable {V : Type*} [Fintype V] {F : V → V → ℤ}

omit [Fintype V] in
theorem floor_ceiling {m z y : ℤ} (hm : 0 < m) :
    (-m < z - m * y ∧ z - m * y < m) ↔ z / m ≤ y ∧ y ≤ -((-z) / m) := by
  rw [le_neg,Int.ediv_le_iff_le_mul hm,Int.ediv_le_iff_le_mul hm,neg_mul,mul_comm y m]
  omega

/-- One-sided capacities pass to the remaining m−1 layers. -/
theorem lower_capacity {m z y l : ℤ} (hm : 0 < m)
    (h : -m < z - m * y ∧ z - m * y < m) (hl : m * l ≤ z) :
    l ≤ y ∧ (m - 1) * l ≤ z - y := by
  have hy := (Int.le_ediv_of_mul_le hm (by rw [mul_comm]; exact hl)).trans
    ((floor_ceiling hm).mp h).1
  refine ⟨hy,?_⟩
  rcases hy.eq_or_lt with rfl|hly
  · rw [sub_mul,one_mul]
    omega
  have he := mul_le_mul_of_nonneg_left (show l ≤ y-1 by omega) (show 0 ≤ m-1 by omega)
  rw [sub_mul (m : ℤ) 1 (y-1),mul_sub,one_mul,mul_one] at he
  omega

theorem capacities {m z y l u : ℤ} (hm : 0 < m)
    (h : -m < z - m * y ∧ z - m * y < m) (hl : m * l ≤ z) (hu : z ≤ m * u) :
    (l ≤ y ∧ y ≤ u) ∧ (m - 1) * l ≤ z - y ∧ z - y ≤ (m - 1) * u := by
  obtain ⟨a,b⟩ := lower_capacity hm h hl
  have hc := lower_capacity (l := -u) (y := -y) (z := -z) hm
    (by rw [mul_neg]; omega) (by rw [mul_neg]; omega)
  rw [mul_neg] at hc
  omega

/-- Edge-dependent bounds allow us to keep the floor and ceiling of the
original average, even after some layers have already been chosen. -/
theorem split_box (m : ℕ) (h : Flow F) (L U : V → V → ℤ)
    (hb : ∀ i j, (m : ℤ) * L i j ≤ F i j ∧ F i j ≤ (m : ℤ) * U i j) :
    ∃ g : Fin m → V → V → ℤ, (∀ t, Flow (g t)) ∧
      (∀ i j, ∑ t, g t i j = F i j) ∧ ∀ t i j, L i j ≤ g t i j ∧ g t i j ≤ U i j := by
  induction m generalizing F with
  | zero =>
    refine ⟨Fin.elim0,fun t => t.elim0,fun i j => ?_,fun t => t.elim0⟩
    have ht := hb i j
    simp at ht
    simp [show F i j = 0 by omega]
  | succ m ih =>
    have hm : 0 < ((m+1 : ℕ) : ℤ) := by omega
    obtain ⟨f,hf,hflow⟩ := round_mean hm h
    let R := fun i j => F i j - f i j
    have hr : Flow R := by
      constructor
      · intro i j
        unfold R
        rw [h.anti i j,hf.anti i j]
        omega
      intro i
      change (∑ j, (F i j - f i j)) = 0
      rw [sum_sub_distrib,show ∑ j, F i j = 0 from h.zero i,
        show ∑ j, f i j = 0 from hflow.zero i,sub_zero]
    have hc (i j) := capacities hm (hf.small i j) (hb i j).1 (hb i j).2
    obtain ⟨g,hg,hs,hl⟩ := ih hr (fun i j => by simpa [R] using (hc i j).2)
    refine ⟨Fin.cons f g,?_,?_,?_⟩
    · intro t
      cases t using Fin.cases
      · exact hflow
      · exact hg _
    · intro i j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hs]
      unfold R
      omega
    · intro t
      cases t using Fin.cases
      · exact fun i j => (hc i j).1
      · exact hl _

/-- Every integer layer has zero divergence and stays between the floor
and ceiling of the signed average at each ordered edge. -/
theorem split_rounded (m : ℕ) (hm : 0 < m) (h : Flow F) :
    ∃ g : Fin m → V → V → ℤ, (∀ t, Flow (g t)) ∧ (∀ i j, ∑ t, g t i j = F i j) ∧
      ∀ t i j, F i j / (m : ℤ) ≤ g t i j ∧ g t i j ≤ -((-F i j) / (m : ℤ)) := by
  apply split_box m h (fun i j => F i j / (m : ℤ)) (fun i j => -((-F i j) / (m : ℤ)))
  intro i j
  have hn : (m : ℤ) ≠ 0 := by omega
  rw [mul_neg,mul_comm (m : ℤ),mul_comm (m : ℤ)]
  have h₁ := Int.ediv_mul_le (F i j) hn
  have h₂ := Int.ediv_mul_le (-F i j) hn
  omega

/-- Integer version of the layer-splitting step of the cell lemma.
Support may be any relation; the split in fact vanishes wherever F does. -/
theorem split_bounded (m : ℕ) (h : Flow F) (W : ℤ)
    (hw : ∀ i j, |F i j| ≤ (m : ℤ) * W) :
    ∃ g : Fin m → V → V → ℤ, (∀ t, Flow (g t)) ∧ (∀ i j, ∑ t, g t i j = F i j) ∧
      ∀ t i j, |g t i j| ≤ W ∧ (F i j = 0 → g t i j = 0) ∧
        F i j / (m : ℤ) ≤ g t i j ∧ g t i j ≤ -((-F i j) / (m : ℤ)) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨Fin.elim0,fun t => t.elim0,fun i j => ?_,fun t => t.elim0⟩
    have ht := hw i j
    simp at ht
    simp [ht]
  have hp : 0 < (m : ℤ) := by omega
  obtain ⟨g,hg,hs,hb⟩ := split_rounded m (by omega) h
  refine ⟨g,hg,hs,fun t i j => ⟨?_,?_,hb t i j⟩⟩
  · obtain ⟨hl,hu⟩ := abs_le.mp (hw i j)
    have hcap := capacities (l := -W) (u := W) hp ((floor_ceiling hp).mpr (hb t i j))
      (by rw [mul_neg]; exact hl) hu
    exact abs_le.mpr hcap.1
  · intro hzero
    have ht := hb t i j
    simp [hzero] at ht
    omega

/-- Project the horizontal layers X, whose individual divergences need
not vanish. At each vertex the vertical flow Y cancels those divergences.
Split the resulting circulation back onto the original layer index type.
Each new horizontal entry lies between the floor and ceiling of its
original mean. Forbidden horizontal edges stay forbidden. -/
theorem project_split {I : Type*} [Fintype I] (X : I → V → V → ℤ) (Y : V → I → I → ℤ)
    (ha : ∀ t, Anti (X t)) (hv : ∀ i, Anti (Y i))
    (hd : ∀ t i, div (X t) i + div (Y i) t = 0)
    (W : ℤ) (hw : ∀ t i j, |X t i j| ≤ W) (E : V → V → Prop)
    (he : ∀ t i j, ¬ E i j → X t i j = 0) :
    ∃ g : I → V → V → ℤ, (∀ t, Flow (g t)) ∧
      (∀ i j, ∑ t, g t i j = ∑ t, X t i j) ∧
      ∀ t i j, |g t i j| ≤ W ∧ (¬ E i j → g t i j = 0) ∧
        (∑ t, X t i j) / (Fintype.card I : ℤ) ≤ g t i j ∧
        g t i j ≤ -((-(∑ t, X t i j)) / (Fintype.card I : ℤ)) := by
  let P := fun i j => ∑ t, X t i j
  have flow : Flow P := by
    constructor
    · intro i j
      simp only [P,fun t => ha t i j,sum_neg_distrib]
    intro i
    unfold div P
    rw [sum_comm]
    have eq (t) : (∑ j, X t i j) = -div (Y i) t := eq_neg_of_add_eq_zero_left (hd t i)
    simp only [eq,sum_neg_distrib,div,sum_anti (hv i),neg_zero]
  have hb (i j) : |P i j| ≤ (Fintype.card I : ℤ) * W := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _t : I, W := sum_le_sum (fun t _ => hw t i j)
      _ = _ := by simp
  obtain ⟨f,hf,hs,hl⟩ := split_bounded _ flow W hb
  let e := Fintype.equivFin I
  refine ⟨fun t => f (e t),fun t => hf _,fun i j =>
    (Equiv.sum_comp e (fun t => f t i j)).trans (hs i j),fun t i j => ?_⟩
  obtain ⟨a,b,c⟩ := hl (e t) i j
  exact ⟨a,fun hn => b (sum_eq_zero (fun t _ => he t i j hn)),c⟩

end BrualdiShen.Circulation
