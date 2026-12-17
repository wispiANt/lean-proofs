module

public import Threewise.Basic
public import Threewise.Statement
public import Mathlib.Data.Fintype.Powerset

@[expose] public noncomputable section
namespace Threewise
open Finset
variable {n : ℕ} {A : Finset (Finset (Fin n))}

def closure (A : Finset (Finset (Fin n))) :=
  univ.filter fun y => ∃ x ∈ A, x ⊆ y

@[simp] theorem mem_closure {y : Finset (Fin n)} :
    y ∈ closure A ↔ ∃ x ∈ A, x ⊆ y := by simp [closure]

theorem inc_closure : Increasing (closure A) := by
  intro x hx y hxy
  obtain ⟨u,hu,h⟩ := mem_closure.mp hx
  exact mem_closure.mpr ⟨u,hu,h.trans hxy⟩

theorem inter_closure (ha : Intersects A) : Intersects (closure A) := by
  intro x hx y hy z hz
  obtain ⟨u,hu,ux⟩ := mem_closure.mp hx
  obtain ⟨v,hv,vy⟩ := mem_closure.mp hy
  obtain ⟨w,hw,wz⟩ := mem_closure.mp hz
  obtain ⟨i,hi⟩ := ha u hu v hv w hw
  refine ⟨i, ?_⟩
  simp only [mem_inter] at hi ⊢
  exact ⟨⟨ux hi.1.1,vy hi.1.2⟩,wz hi.2⟩

theorem regular_closure (ha : Symmetric A) : Regular (closure A) := by
  suffices ∀ i j : Fin n, ((closure A).filter fun x => i ∈ x).card ≤
      ((closure A).filter fun x => j ∈ x).card from fun i j => le_antisymm (this i j) (this j i)
  intro i j
  obtain ⟨σ,rfl,hσ⟩ := ha i j
  apply card_le_card_of_injOn (map σ.toEmbedding) _ (map_injective _).injOn
  intro x hx
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨u,hu,h⟩ := mem_closure.mp hx
  exact mem_filter.mpr ⟨mem_closure.mpr ⟨_, (hσ u).mp hu,map_subset_map.mpr h⟩,
    mem_map.mpr ⟨i,hi,rfl⟩⟩

def bits : Finset (Fin n) ↪ Cube n where
  toFun x i := if i ∈ x then 1 else 0
  inj' := by
    intro x y h
    ext i
    have e := congrFun h i
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp_all

@[simp] theorem bits_one (x : Finset (Fin n)) (i : Fin n) : bits x i = 1 ↔ i ∈ x := by
  simp [bits]

theorem encode_up (ha : Increasing A) : Up (A.map bits) := by
  intro x hx y h
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  refine mem_map.mpr ⟨univ.filter fun i => y i = 1, ha _ hu _ ?_, ?_⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, h i ((bits_one _ _).mpr hi)⟩
  · funext i
    have z : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases z (y i) with e|e <;> simp [bits,e]

def Common (X : Family n) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∃ i, x i = 1 ∧ y i = 1 ∧ z i = 1

theorem encode_common (ha : Intersects A) : Common (A.map bits) := by
  intro x hx y hy z hz
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
  obtain ⟨i,hi⟩ := ha u hu v hv w hw
  exact ⟨i,by simpa [and_assoc] using hi⟩

theorem encode_dens : dens (A.map bits) = (A.card : ℝ) / 2^n := by
  simp only [dens, Fintype.expect_eq_sum_div_card, ind, sum_boole, filter_mem_eq_inter, univ_inter, card_map]
  simp [Cube, ZMod.card]

theorem encode_bias (ha : Regular A) : ∀ i j, bias (A.map bits) i = bias (A.map bits) j := by
  have aux (i : Fin n) : bias (A.map bits) i =
      ((2 * ((A.filter fun x => i ∈ x).card : ℝ) - A.card) / dens (A.map bits)) /
        Fintype.card (Cube n) := by
    rw [bias, Fintype.expect_eq_sum_div_card]
    congr 1
    calc
      _ = ∑ x : Cube n, if x ∈ A.map bits then
          (2 * (if x i = 1 then (1:ℝ) else 0) - 1) / dens (A.map bits) else 0 := by
            apply sum_congr rfl
            intro x _
            by_cases hx : x ∈ A.map bits <;> by_cases hi : x i = 1 <;> simp [mu,ind,hx,hi] <;> ring
      _ = _ := by
        simp only [div_eq_mul_inv]
        rw [sum_ite_mem,univ_inter,sum_map,← sum_mul,sum_sub_distrib,← mul_sum]
        simp [sum_boole]
  intro i j
  rw [aux,aux,ha i j]

theorem half_density {X : Family n} (hx : Common X) : dens X ≤ 1/2 := by
  let e : Cube n ↪ Cube n := (Equiv.subLeft (1 : Cube n)).toEmbedding
  have hd : Disjoint X (X.map e) := by
    apply disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h₂
    obtain ⟨i,hi,hi',-⟩ := hx _ h₁ y hy y hy
    change (1 : Cube n) i - y i = 1 at hi
    simp [hi'] at hi
  have h := card_le_univ (X ∪ X.map e)
  rw [card_union_of_disjoint hd,card_map] at h
  rw [dens,Fintype.expect_eq_sum_div_card]
  simp only [ind,sum_boole,filter_mem_eq_inter,univ_inter]
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num)]
  have hh : (X.card : ℝ) + X.card ≤ Fintype.card (Cube n) := by exact_mod_cast h
  linarith
end Threewise
