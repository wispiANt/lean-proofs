module
public import Critical.FaceFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {n : ℕ}

def pullSet (e : Fin k ↪ Fin n) (A : PointSet n) : PointSet k :=
  univ.filter fun i => e i ∈ A

def expand (e : Fin k ↪ Fin n) (D : Family k) : Family n :=
  univ.filter fun A => pullSet e A ∈ D

@[simp] theorem pullSet_mem (e : Fin k ↪ Fin n) (A : PointSet n) (a : Fin k) :
    a ∈ pullSet e A ↔ e a ∈ A := by simp [pullSet]

@[simp] theorem expand_mem (e : Fin k ↪ Fin n) (D : Family k) (A : PointSet n) :
    A ∈ expand e D ↔ pullSet e A ∈ D := by simp [expand]

theorem pullSet_compl (e : Fin k ↪ Fin n) (A : PointSet n) :
    pullSet e Aᶜ = (pullSet e A)ᶜ := by ext; simp

theorem expand_cross (e : Fin k ↪ Fin n) {D : Fin r → Family k}
    (h : Cross 1 (fun m => dual (D m))) : Cross 1 (fun m => dual (expand e (D m))) := by
  intro X hx
  have v := h (fun m => pullSet e (X m)) (fun m => by
    simpa only [mem_dual,expand_mem,pullSet_compl] using hx m)
  obtain ⟨a,b⟩ := card_pos.mp v
  exact card_pos.mpr ⟨e a,mem_filter.mpr ⟨mem_univ _,
    fun m => (pullSet_mem _ _ _).mp ((mem_filter.mp b).2 m)⟩⟩

theorem expand_mass (e : Fin k ↪ Fin n) (D : Family k) (q : ℝ) : μ q (expand e D) = μ q D := by
  let S := (univ.map e)ᶜ
  let U := fun (A : PointSet k) (B : PointSet n) => A.map e ∪ B
  have m (i) : e i ∉ S := by simp [S]
  have y (A : PointSet k) (B : PointSet n) (h : B ⊆ S) : pullSet e (U A B) = A := by
    ext i; simp [U,show e i ∉ B from fun t => m i (h t)]
  have l (A : PointSet k) (B : PointSet n) (h : B ⊆ S) : U A B ∩ S = B := by
    have d : A.map e ⊆ univ.map e := map_subset_map.mpr (subset_univ A)
    ext a
    simp only [U,mem_inter,mem_union]
    exact ⟨fun z => z.1.resolve_left (fun c => (mem_compl.mp z.2) (d c)),
      fun z => ⟨Or.inr z,h z⟩⟩
  have z : S.card = n-k := by simp [S,card_compl]
  have v : ∑ B ∈ S.powerset, q^B.card*(1-q)^(n-k-B.card) = 1 := by
    have g := Finset.prod_add (fun _ => q) (fun _ => 1-q) S
    simp only [prod_const,one_pow,
      show q+(1-q) = 1 by ring] at g
    conv_rhs => rw [g]
    apply sum_congr rfl
    intro B h
    rw [card_sdiff_of_subset (mem_powerset.mp h),z]
  rw [show μ q D = μ q D * (∑ B ∈ S.powerset, q^B.card*(1-q)^(n-k-B.card)) by rw [v,mul_one]]
  unfold μ
  rw [sum_mul_sum,← sum_product']
  apply Eq.symm
  refine sum_bij (fun X _ => U X.1 X.2) ?_ ?_ ?_ ?_
  · intro X h
    rw [expand_mem,y _ _ (mem_powerset.mp (mem_product.mp h).2)]
    exact (mem_product.mp h).1
  · intro X h Y g t
    have a := mem_powerset.mp (mem_product.mp h).2
    have b := mem_powerset.mp (mem_product.mp g).2
    exact Prod.ext ((y _ _ a).symm.trans ((congrArg (pullSet e) t).trans (y _ _ b)))
      ((l _ _ a).symm.trans ((congrArg (· ∩ S) t).trans (l _ _ b)))
  · intro X h
    refine ⟨(pullSet e X,X ∩ S),mem_product.mpr ⟨(expand_mem _ _ _).mp h,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    change (pullSet e X).map e ∪ (X ∩ S) = X
    ext a
    by_cases u : a ∈ univ.map e
    · obtain ⟨i,_,rfl⟩ := mem_map.mp u
      simp [S]
    have q : a ∉ (pullSet e X).map e := fun w => u (map_subset_map.mpr (subset_univ _) w)
    simp [q,S,u]
  intro X h
  obtain ⟨A,B⟩ := X
  have b := mem_powerset.mp (mem_product.mp h).2
  have d : Disjoint (A.map e) B := by
    apply disjoint_left.mpr
    intro i hi hb
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact m j (b hb)
  have a' := card_finset_fin_le A
  have b' : B.card ≤ n-k := (card_le_card b).trans z.le
  have kn : k ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  dsimp only [U]
  rw [card_union_of_disjoint d,card_map,show n-(A.card+B.card) = k-A.card+(n-k-B.card) by omega,
    pow_add,pow_add]
  ring
end Critical.TwoRow
