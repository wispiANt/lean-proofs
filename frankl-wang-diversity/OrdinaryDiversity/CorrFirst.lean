module

public import OrdinaryDiversity.MachineRank
public import OrdinaryDiversity.LeafFirst

@[expose] public section

open Finset Matrix
namespace FranklWang.Slice
open Replay
variable {n t : ℕ}

private theorem avoid_total (F : Family n) (h : uniform F t) (i : Fin n) (ht : t < n) :
    indicator (Function.Embedding.refl _) F t ⬝ᵥ avoidVec {i} t =
      delDen F t i * (n-1).choose t := by
  rw [avoid_one,indicator_count _ h]
  unfold point
  rw [dotProduct,indicator_point _ h,delDen,div_mul_cancel₀ _ (by
    exact_mod_cast (Nat.choose_pos (by omega : t ≤ n-1)).ne')]
  have e : #(through F i) + #(avoiding F i) = #F :=
    card_filter_add_card_filter_not (fun X => i ∈ X)
  simp only [map_refl,subset_univ,filter_true,Function.Embedding.refl_apply]
  rw [sub_eq_iff_eq_add,add_comm]
  exact_mod_cast e.symm

private theorem through_total (F : Family n) (h : uniform F t) (i : Fin n)
    (hk : 4 ≤ t) (ht : 2*t ≤ n) :
    indicator (Function.Embedding.refl _) F t ⬝ᵥ point t i =
      (wholeDen F t + (1-(t:ℝ)/n)*wholeVector F t i)*(n-1).choose (t-1) := by
  unfold point
  rw [dotProduct,indicator_point _ h]
  simpa [prob] using whole_point F hk ht i

private theorem total (F : Family n) (h : uniform F t) (ht : t ≤ n) :
    (∑ A, indicator (Function.Embedding.refl _) F t A) = wholeDen F t * n.choose t := by
  rw [indicator_count _ h,wholeDen,div_mul_cancel₀ _ (by exact_mod_cast (Nat.choose_pos ht).ne')]
  simp

theorem corr_first (F : Family n) {u g : ℕ → Vec (Fin n) t} (hn : 50 ≤ n)
    (ht : 3*n ≤ 8*t) (htn : 2*t ≤ n) (ha : 0 < wholeDen (up F (n/4)) (n/4))
    (hu : ∀ i ≤ n/4, Level i (u i))
    (hs : ∑ i ∈ range (n/4+1), u i =
      avg t (indicator (Function.Embedding.refl _) (up F (n/4)) (n/4)))
    (hg : ∀ i ≤ t, Level i (g i))
    (hz : ∑ i ∈ range (t+1), g i = indicator (Function.Embedding.refl _) (up F t) t) :
    mixed u g 1 = wholeDen (up F (n/4)) (n/4)*(1-(t:ℝ)/n)*corr F t := by
  rw [mixed_one (Fintype.card_fin n) (by omega) (by omega) (by omega) (by omega) hu hs hg hz
    (total _ up_uniform (by omega)) (total _ up_uniform (by omega))
    (fun i => avoid_total _ up_uniform i (by omega))
    (fun i => through_total _ up_uniform i (by omega) htn)
    (vector_zero up_uniform (by omega))]
  unfold corr displacement
  field_simp

end FranklWang.Slice
