module

public import NearHalf.Moment
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! Finite averaging over a layer and over all coordinate permutations. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n k : ℕ}

def level (n k : ℕ) : Family n := (univ : PointSet n).powersetCard k

@[simp] theorem mem_level {X : PointSet n} : X ∈ level n k ↔ X.card = k := by
  simp [level]

@[simp] theorem card_level : (level n k).card = n.choose k := by
  simp [level]

theorem level_ne (h : k ≤ n) : (level n k).Nonempty :=
  card_pos.mp (by rw [card_level]; exact Nat.choose_pos h)

def mean {α : Type} (s : Finset α) (f : α → ℝ) := (∑ x ∈ s, f x) / s.card

section Means
variable {α β : Type} {s : Finset α} {f g : α → ℝ}

theorem mean_mono (h : ∀ x ∈ s, f x ≤ g x) : mean s f ≤ mean s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem mean_congr (h : ∀ x ∈ s, f x = g x) : mean s f = mean s g := by
  unfold mean; rw [sum_congr rfl h]

theorem mean_const (hs : s.Nonempty) (c : ℝ) : mean s (fun _ => c) = c := by
  have pos : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ pos.ne']

theorem mean_comm (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    mean s (fun x => mean t (f x)) = mean t (fun y => mean s (fun x => f x y)) := by
  simp only [mean,← sum_div]
  rw [sum_comm,div_right_comm]

theorem mean_prod (s : Finset α) (f g : α → ℝ) :
    mean s (fun x => mean s (fun y => f x * g y)) = mean s f * mean s g := by
  simp only [mean,← mul_sum,mul_div_assoc,← sum_mul]
  ring

theorem mean_add (s : Finset α) (f g : α → ℝ) :
    mean s (fun x => f x + g x) = mean s f + mean s g := by
  rw [mean,sum_add_distrib,add_div]; rfl

end Means

def renameSet (σ : Equiv.Perm (Fin n)) (X : PointSet n) := X.map σ.toEmbedding

@[simp] theorem card_rename (σ : Equiv.Perm (Fin n)) (X : PointSet n) :
    (renameSet σ X).card = X.card := card_map _

theorem transitive {X Y : PointSet n} (h : X.card = Y.card) :
    ∃ σ : Equiv.Perm (Fin n), renameSet σ X = Y := by
  let e : {x // x ∈ X} ≃ {x // x ∈ Y} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ (by rw [card_rename,h])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact e.extendSubtype_mem x hx

theorem reindex (σ : Equiv.Perm (Fin n)) (f : PointSet n → ℝ) (k : ℕ) :
    mean (level n k) (fun X => f (renameSet σ X)) = mean (level n k) f := by
  unfold mean
  congr 1
  refine sum_bij (fun X _ => renameSet σ X) (fun X h => by simpa using h)
    (fun _ _ _ _ h => map_injective σ.toEmbedding h) ?_ (fun _ _ => rfl)
  intro X h
  refine ⟨renameSet σ.symm X,by simpa using h,?_⟩
  simp [renameSet,map_map,show σ.symm.toEmbedding.trans σ.toEmbedding =
    Function.Embedding.refl _ by ext; simp]

theorem same_average {X Y : PointSet n} (h : X.card = Y.card) (f : PointSet n → ℝ) :
    mean univ (fun σ => f (renameSet σ X)) = mean univ (fun σ => f (renameSet σ Y)) := by
  obtain ⟨τ,rfl⟩ := transitive h
  unfold mean
  congr 1
  symm
  refine sum_bij (fun σ _ => τ.trans σ) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro σ _ ρ _ e
    apply Equiv.ext; intro x
    simpa using DFunLike.congr_fun e (τ.symm x)
  · intro σ _
    refine ⟨τ.symm.trans σ,mem_univ _,?_⟩
    ext; simp
  · intro σ _
    simp only [renameSet,map_map]
    rfl

theorem uniform_marginal (X : PointSet n) (f : PointSet n → ℝ) :
    mean univ (fun σ => f (renameSet σ X)) = mean (level n X.card) f := by
  have ne := level_ne (card_finset_fin_le X)
  calc
    _ = mean (level n X.card) (fun Y => mean univ (fun σ => f (renameSet σ Y))) := by
      rw [← mean_const ne (mean univ (fun σ => f (renameSet σ X)))]
      exact mean_congr fun Y hy => same_average (mem_level.mp hy).symm f
    _ = mean univ (fun σ => mean (level n X.card) (fun Y => f (renameSet σ Y))) :=
      mean_comm _ _ (fun Y σ => f (renameSet σ Y))
    _ = _ := by
      simp_rw [reindex]
      exact mean_const univ_nonempty _
end NearHalf
