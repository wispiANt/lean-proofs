module

public import EvenHulls.Common

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Set MeasureTheory
open scoped Pointwise

theorem scores_max {m : ℕ} (hm : 0 < m) (s : ℕ) :
    ∃ q, IsGreatest (scores m s) q := by
  let F := Fin m → Fin (s+1)
  let f : F → Fin m → ℕ := fun c i => (c i).val
  let S := Finset.univ.filter fun c : F => ∑ i, f c i = s
  let j : Fin m := ⟨0,hm⟩
  have hn : S.Nonempty := by
    refine ⟨fun i => if i = j then ⟨s,by omega⟩ else 0, ?_⟩
    simp [S,f,apply_ite Fin.val]
  obtain ⟨c,hc,hmax⟩ := S.exists_max_image (fun c => score m (f c)) hn
  refine ⟨score m (f c), ⟨f c,(Finset.mem_filter.mp hc).2,rfl⟩, ?_⟩
  rintro _ ⟨d,hd,rfl⟩
  have hle (i : Fin m) : d i ≤ s := by
    rw [← hd]
    exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hmax (fun i => ⟨d i,Nat.lt_succ_of_le (hle i)⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩)

theorem alpha_bounds {m : ℕ} (hm : 4 ≤ m) :
    0 < alpha m ∧ alpha m < π / 2 := by
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  unfold alpha
  constructor
  · positivity
  · apply div_lt_div_of_pos_left pi_pos (by norm_num)
    linarith

theorem cellArea_pos {m : ℕ} (hm : 4 ≤ m) : 0 < cellArea m := by
  obtain ⟨h₁,h₂⟩ := alpha_bounds hm
  have ht := tan_pos_of_pos_of_lt_pi_div_two h₁ h₂
  unfold cellArea
  have : 0 < m := by omega
  positivity

theorem cell_translate (m : ℕ) (r : ℝ) (p : Point) (t : ℝ) :
    cell m r p t = {p} + cell m r 0 t := by
  unfold cell
  rw [← convexHull_singleton (𝕜 := ℝ) p, ← convexHull_add]
  congr 1
  ext y
  simp only [mem_add,mem_singleton_iff,mem_image,vertex,zero_add]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨p,rfl,_,⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨_,rfl,_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩

theorem hull_translates {ι : Type} (p : ι → Point) {P : Set Point} (hp : Convex ℝ P) :
    convexHull ℝ (⋃ i, {p i} + P) = convexHull ℝ (range p) + P := by
  rw [← iUnion_add, iUnion_singleton_eq_range, convexHull_add, hp.convexHull_eq]

theorem hull_common_phase {ι : Type} (p : ι → Point) (m : ℕ) (r t : ℝ) :
    convexHull ℝ (⋃ i, cell m r (p i) t) =
      convexHull ℝ (range p) + cell m r 0 t := by
  simp_rw [cell_translate m r (p _) t]
  exact hull_translates p (convex_convexHull ℝ _)

end EvenHulls
