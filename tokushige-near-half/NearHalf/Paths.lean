module

public import NearHalf.Chain

@[expose] public section

/-! A uniformly permuted maximal chain, with binomial weights on its hits. -/
open Finset EF
noncomputable section
namespace NearHalf
variable {n i j : ℕ} {F : Family n} {σ : Equiv.Perm (Fin n)}

def initial (n j : ℕ) : PointSet n := univ.filter fun x => x.val < j
def path (σ : Equiv.Perm (Fin n)) (j : ℕ) := renameSet σ (initial n j)

theorem initial_size (hj : j ≤ n) : (initial n j).card = j := by
  conv_rhs => rw [← card_range j]
  refine card_bij (fun x _ => x.val) (fun _ h => mem_range.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ e => Fin.ext e) ?_
  intro x hx
  have h := mem_range.mp hx
  exact ⟨⟨x,h.trans_le hj⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem path_size (σ : Equiv.Perm (Fin n)) (hj : j ≤ n) : (path σ j).card = j := by
  rw [path,card_rename,initial_size hj]

theorem path_mono (σ : Equiv.Perm (Fin n)) (h : i ≤ j) : path σ i ⊆ path σ j :=
  map_subset_map.mpr fun _ hx => mem_filter.mpr
    ⟨mem_univ _,((mem_filter.mp hx).2).trans_le h⟩

theorem path_through (X : PointSet n) : ∃ σ, path σ X.card = X :=
  transitive (initial_size (card_finset_fin_le X))

theorem path_mean (F : Family n) (hj : j ≤ n) :
    mean univ (fun σ => ind F (path σ j)) = density F j := by
  have e := uniform_marginal (initial n j) (ind F)
  rw [initial_size hj] at e
  exact e

theorem mean_sum {α β : Type} (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    mean s (fun x => ∑ y ∈ t, f x y) = ∑ y ∈ t, mean s (fun x => f x y) := by
  unfold mean
  rw [sum_comm,sum_div]

theorem mean_scale {α : Type} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    mean s (fun x => c*f x) = c * mean s f := by
  rw [mean,← mul_sum,mul_div_assoc]; rfl

def weight (F : Family n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ j ∈ range (n+1), (n.choose j : ℝ) * ind F (path σ j)

theorem weight_mean (F : Family n) : mean univ (weight F) = F.card := by
  unfold weight
  rw [mean_sum]
  have maps : (F : Set (PointSet n)).MapsTo Finset.card (range (n+1)) :=
    fun X _ => mem_range.mpr (Nat.lt_succ_iff.mpr (card_finset_fin_le X))
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have le := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mean_scale,path_mean _ le,density_eq,mul_div_cancel₀ _ (by
    exact_mod_cast (Nat.choose_pos le).ne')]

theorem hit_unique (ha : Antichain F) (hi : i ≤ n) (hj : j ≤ n)
    (h : path σ i ∈ F) (g : path σ j ∈ F) : i = j := by
  have eq : path σ i = path σ j := by
    rcases le_total i j with le|le
    · exact ha _ h _ g (path_mono _ le)
    exact (ha _ g _ h (path_mono _ le)).symm
  exact (path_size σ hi).symm.trans ((congrArg card eq).trans (path_size σ hj))

theorem hit_weight (ha : Antichain F) (hj : j ≤ n) (h : path σ j ∈ F) :
    weight F σ = n.choose j := by
  unfold weight
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp [ind,h]
  intro i hi ne
  have no : path σ i ∉ F := fun hx => ne (hit_unique ha
    (Nat.lt_succ_iff.mp (mem_range.mp hi)) hj hx h)
  simp [ind,no]

theorem weight_cases (ha : Antichain F) (σ : Equiv.Perm (Fin n)) :
    weight F σ = 0 ∨ ∃ j ≤ n, path σ j ∈ F ∧ weight F σ = n.choose j := by
  by_cases h : ∃ j ≤ n, path σ j ∈ F
  · obtain ⟨j,hj,h⟩ := h; exact .inr ⟨j,hj,h,hit_weight ha hj h⟩
  left
  exact sum_eq_zero fun j hj => by
    have no : path σ j ∉ F := fun hx => h ⟨j,Nat.lt_succ_iff.mp (mem_range.mp hj),hx⟩
    simp [ind,no]

theorem mean_strict {α : Type} {s : Finset α} {f : α → ℝ} {b : ℝ}
    (h : ∀ x ∈ s, f x ≤ b) (eq : b ≤ mean s f) {x} (hx : x ∈ s) : f x = b := by
  apply (h x hx).eq_or_lt.resolve_right
  intro lt
  have pos : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  have h' := sum_lt_sum h ⟨x,hx,lt⟩
  rw [sum_const,nsmul_eq_mul] at h'
  linarith only [h',(le_div_iff₀ pos).mp eq]

end NearHalf
