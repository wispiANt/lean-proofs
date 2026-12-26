module
public import CrossMany.Practical
public import Mathlib.Data.Finset.Sort
@[expose] public section
noncomputable section
open Finset EF
namespace CrossMany
variable {r s n t : ℕ}

def pull (e : Fin s ↪ Fin n) (X : PointSet n) : PointSet s :=
  univ.filter fun i => e i ∈ X

@[simp] theorem pull_mem {e : Fin s ↪ Fin n} {X : PointSet n} {i : Fin s} :
    i ∈ pull e X ↔ e i ∈ X := by simp [pull]

@[simp] theorem pull_map (e : Fin s ↪ Fin n) (Y : PointSet s) : pull e (Y.map e) = Y := by
  ext; simp

theorem map_pull (e : Fin s ↪ Fin n) (X : PointSet n) :
    (pull e X).map e = X ∩ univ.map e := by
  ext x
  simp only [mem_map, pull_mem,mem_inter,mem_univ,true_and]
  constructor
  · rintro ⟨i,h,rfl⟩; exact ⟨h,i,rfl⟩
  · rintro ⟨h,i,rfl⟩; exact ⟨i,h,rfl⟩

def expand (e : Fin s ↪ Fin n) (A : Family s) : Family n :=
  univ.filter fun X => pull e Xᶜ ∈ A

@[simp] theorem expand_mem {e : Fin s ↪ Fin n} {A : Family s} {X : PointSet n} :
    X ∈ expand e A ↔ pull e Xᶜ ∈ A := by simp [expand]

theorem expand_weight (e : Fin s ↪ Fin n) (A : Family s) (w : ℝ) :
    weight w (dual (expand e A)) = (1+w)^(n-s) * weight w A := by
  let C := univ.map e
  have free : weight w Cᶜ.powerset = (1+w)^(n-s) := by
    simpa [weight,card_compl,C,add_comm] using sum_pow_mul_eq_add_pow w 1 Cᶜ
  rw [← free]
  unfold weight
  rw [sum_mul_sum,← sum_product']
  have dec (X : PointSet n) : X ∩ Cᶜ ∪ (pull e X).map e = X := by
    rw [map_pull]; change X ∩ Cᶜ ∪ X ∩ C = X
    ext; simp; tauto
  have back (Y : PointSet n) (hy : Y ⊆ Cᶜ) (Z : PointSet s) :
      pull e (Y ∪ Z.map e) = Z := by
    ext i
    have out : e i ∉ Y := fun h => mem_compl.mp (hy h) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    simp [out]
  refine sum_bij' (fun X _ => (X ∩ Cᶜ, pull e X)) (fun p _ => p.1 ∪ p.2.map e)
    ?_ ?_ ?_ ?_ ?_
  · intro X hx
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, by simpa using hx⟩
  · rintro ⟨Y,Z⟩ h
    obtain ⟨hy,hz⟩ := mem_product.mp h
    simp only [mem_dual, expand_mem,compl_compl,back Y (mem_powerset.mp hy),hz]
  · exact fun X _ => dec X
  · rintro ⟨Y,Z⟩ h
    have hy := mem_powerset.mp (mem_product.mp h).1
    refine Prod.ext ?_ (back Y hy Z)
    change (Y ∪ Z.map e) ∩ Cᶜ = Y
    have hz : Z.map e ⊆ C := map_subset_map.mpr (subset_univ _)
    ext x
    simp only [mem_inter,mem_union,mem_compl]
    have a : x ∈ Y → x ∉ C := fun h => mem_compl.mp (hy h)
    have b : x ∈ Z.map e → x ∈ C := fun h => hz h
    tauto
  · intro X _
    change w^X.card = w^(X ∩ Cᶜ).card * w^(pull e X).card
    rw [← pow_add,← sdiff_eq_inter_compl,← card_map (f := e) (s := pull e X),map_pull,
      add_comm,card_inter_add_card_sdiff]

theorem expand_mass (e : Fin s ↪ Fin n) (A : Family s) {a : ℝ} (ha : 0 < a) :
    μ a (expand e A) = ∑ X ∈ A, (1-a)^X.card * a^(s-X.card) := by
  have sn : s ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  rw [measure_dual ha,expand_weight,← mul_assoc,cancel_free ha (Nat.sub_le _ _),
    Nat.sub_sub_self sn,weight,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [odds,div_pow]
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel (card_finset_fin_le X),pow_add]
  rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ ha.ne'),mul_comm]

theorem expand_cross (e : Fin s ↪ Fin n) {A : Fin r → Family s} (ht : t ≤ s)
    (h : UnionBound (s-t) A) : Cross t (fun i => expand e (A i)) := by
  intro X hx
  have c := (cross_iff ht (fun i => dual (A i))).mpr (by simpa using h)
  have b := c (fun i => (pull e (X i)ᶜ)ᶜ) (fun i => by simpa using hx i)
  rw [← card_map (f := e)] at b
  apply b.trans
  apply card_le_card
  intro x he
  obtain ⟨y,hy,rfl⟩ := mem_map.mp he
  simpa using hy
end CrossMany
