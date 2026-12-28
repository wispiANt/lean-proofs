module

public import FixedProof.Ma.Core

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 4.1, summed over all cores. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

namespace Stage
variable {e : Fin n} {D : Family n}

theorem seg_union (S : Stage r t m p s e D) : seg n p ∪ insert e (Tp p e) = seg n m := by
  ext x
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact seg_mono (by have := S.hp; omega) h
    · exact mem_seg.mpr (S.T_lt h)
  · intro h; exact mem_union.mpr (S.seg_split h)

open Classical in
theorem W_cores (S : Stage r t m p s e D) : W n d m D = ∑ X ∈ (seg n p).powerset,
    ∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), wt n d m (X.card + Y.card) := by
  rw [W, ← sum_fiberwise_of_maps_to (g := fun A => A ∩ seg n p) (t := (seg n p).powerset) (fun A _ => mem_powerset.mpr inter_subset_right)]
  refine sum_congr rfl fun X hX => ?_
  have hX := mem_powerset.mp hX
  have dj : ∀ Y ⊆ insert e (Tp p e), Disjoint X Y := fun Y hY => S.PTe.mono hX hY
  have back : ∀ Y ⊆ insert e (Tp p e), (X ∪ Y) ∩ seg n p = X ∧ (X ∪ Y) ∩ insert e (Tp p e) = Y := fun Y hY => by
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hX, disjoint_iff_inter_eq_empty.mp (S.PTe.symm.mono_left hY), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hY, disjoint_iff_inter_eq_empty.mp (S.PTe.mono_left hX), empty_union]
  have split : ∀ A ∈ D, (A ∩ seg n p) ∪ (A ∩ insert e (Tp p e)) = A := fun A hA => by
    rw [← inter_union_distrib_left, S.seg_union, inter_eq_left]; exact S.G.sub A hA
  refine sum_bij' (fun A _ => A ∩ insert e (Tp p e)) (fun Y _ => X ∪ Y) (fun A hA => ?_) (fun Y hY => ?_) (fun A hA => ?_) (fun Y hY => ?_) fun A hA => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
    rw [← h2, split A h1]; exact h1
  · obtain ⟨h1, h2⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨h2, (back Y (mem_powerset.mp h1)).1⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hA
    rw [← h2]; exact split A h1
  · exact (back Y (mem_powerset.mp (mem_filter.mp hY).1)).2
  · obtain ⟨h1, h2⟩ := mem_filter.mp hA
    rw [← card_union_of_disjoint (dj _ inter_subset_right)]
    congr 2
    rw [← h2]; exact (split A h1).symm

/-- **Lemma 4.1**, with the bound `B` for every admissible family on `[p]` -/
theorem four_one (S : Stage r t m p s e D) (h2 : n + 3 ≤ 2 * d + t + r) (hf : 0 < wt n d m s) {B : ℕ}
    (hB : ∀ A : Family n, Adm r t p A → W n d p A ≤ B) : (W n d m D : ℝ) + ∑ F ∈ Piv e D, gn n d m p r s e D F ≤ B := by
  classical
  have H := rnd (d := d) S.G.mn S.hp (T := insert e (Tp p e)) (fun y hy => by
    have h := S.PTe; by_contra hn; exact disjoint_left.mp h (mem_seg.mpr (not_le.mp hn)) hy) S.card_T
  have : Nonempty (Numbering (Out n p)) := ⟨Fintype.equivFin _⟩
  generalize (RR d (insert e (Tp p e)) : Numbering (Out n p) → ℕ → PointSet n) = R at H
  generalize (ZZ d (insert e (Tp p e)) : Numbering (Out n p) → ℕ → PointSet n) = Z at H
  have K0 : (0 : ℝ) < Fintype.card (Numbering (Out n p)) := by exact_mod_cast Fintype.card_pos
  have h1 := sum_le_sum fun X hX => S.core hf H (mem_powerset.mp hX)
  rw [← mul_sum, sum_add_distrib] at h1
  have e1 : ∑ X ∈ (seg n p).powerset, ∑ F ∈ PX p e D X, gn n d m p r s e D F = ∑ F ∈ Piv e D, gn n d m p r s e D F :=
    sum_fiberwise_of_maps_to (g := fun F => F ∩ seg n p) (fun F _ => mem_powerset.mpr inter_subset_right) _
  have e2 : ∑ X ∈ (seg n p).powerset, ∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), (wt n d m (X.card + Y.card) : ℝ) = W n d m D := by
    rw [S.W_cores]; push_cast; rfl
  have e3 : ∑ X ∈ (seg n p).powerset, (wt n d p X.card : ℝ) * (univ.filter fun ω => X ∈ AA d p s e D (R ω) (Z ω)).card =
      ∑ ω, (W n d p (AA d p s e D (R ω) (Z ω)) : ℝ) := by
    have h3 : ∀ ω, (W n d p (AA d p s e D (R ω) (Z ω)) : ℝ) = ∑ X ∈ (seg n p).powerset, if X ∈ AA d p s e D (R ω) (Z ω) then (wt n d p X.card : ℝ) else 0 := fun ω => by
      rw [W, ← sum_filter]; push_cast
      refine sum_congr ?_ fun _ _ => rfl
      ext X; rw [mem_filter, mem_powerset]
      exact ⟨fun h => ⟨(mem_AA.mp h).1, h⟩, fun h => h.2⟩
    rw [sum_congr rfl fun ω _ => h3 ω, sum_comm]
    refine sum_congr rfl fun X _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [e1, e2, e3] at h1
  have h4 : ∑ ω, (W n d p (AA d p s e D (R ω) (Z ω)) : ℝ) ≤ ∑ _ω : Numbering (Out n p), (B : ℝ) := sum_le_sum fun ω _ => by
    exact_mod_cast hB _ (S.adm_AA h2 (H.subR ω) (H.subZ ω) (H.mono ω) (H.fill ω))
  rw [sum_const, card_univ, nsmul_eq_mul] at h4
  exact le_of_mul_le_mul_left (h1.trans h4) K0

end Stage
end Ma
