module
public import CrossMany.Mass
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
open ThreeWise (bin count bin_pos)
namespace CrossMany
variable {m r t : ℕ} {F : Fin r → Family m} {a : Fin r → ℕ}

def badSets (E : Family m) (k : ℕ) : Family m :=
  univ.filter fun Y => ∃ X ∈ E, X.card = k+1 ∧ X ⊆ Y

def delta (E : Family m) (k d : ℕ) := (count (badSets E k) d : ℝ) / bin m d

theorem bad_bound (hu : UnionBound (m-t) F) (ht : t ≤ m)
    (e : ∑ i, a i = m-t) (i : Fin r) :
    delta (F i) (a i) (a i+t) ≤ ∑ j ∈ univ.erase i, holeFraction (F j) (a j) := by
  let b := Function.update a i (a i+t)
  have bi : b i = a i+t := Function.update_self ..
  have bj (j) (hj : j ∈ univ.erase i) : b j = a j :=
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [← add_sum_erase _ _ (mem_univ i)] at e
  have bs : ∑ j, b j ≤ m := by
    rw [← add_sum_erase _ _ (mem_univ i),bi,sum_congr rfl bj]; change a i+t + (∑ j ∈ univ.erase i, a j) ≤ m; omega
  obtain ⟨B,hB,hd⟩ := blocks univ b bs
  have hb (j) := hB j (mem_univ _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Pm m))
  unfold delta
  rw [← hit_sum _ ((hb i).trans bi),mul_sum]
  have eq (j) (hj : j ∈ univ.erase i) := (miss_sum (F j) ((hb j).trans (bj j hj))).symm
  rw [sum_congr rfl eq,sum_comm]
  refine sum_le_sum fun σ _ => ?_
  have nn (j : Fin r) (_ : j ∈ univ.erase i) : 0 ≤ 1-hit (F j) (im σ (B j)) := by
    unfold hit; split <;> norm_num
  unfold hit at *
  split_ifs with h
  case neg => exact sum_nonneg nn
  obtain ⟨X,hx,hc,sub⟩ := (mem_filter.mp h).2
  by_cases miss : ∃ j ∈ univ.erase i, im σ (B j) ∉ F j
  · obtain ⟨j,hj,u⟩ := miss
    simpa [u] using (single_le_sum nn hj)
  push Not at miss
  let Y := Function.update (fun j => im σ (B j)) i X
  have yi : Y i = X := Function.update_self ..
  have yj (j) (hj : j ≠ i) : Y j = im σ (B j) := Function.update_of_ne hj _ _
  have sub' (j) : Y j ⊆ im σ (B j) := by
    by_cases u : j = i
    · subst j; rwa [yi]
    rw [yj j u]
  have u := hu Y (fun j => by
    by_cases v : j = i
    · subst j; rwa [yi]
    rw [yj j v]; exact miss j (mem_erase.mpr ⟨v,mem_univ _⟩))
  have dis : ∀ j ∈ (univ : Finset (Fin r)), ∀ k ∈ univ, j ≠ k → Disjoint (Y j) (Y k) := by
    intro j hj k hk ne
    exact disjoint_left.mpr fun _ v w => disjoint_left.mp (hd j hj k hk ne)
      (mem_im.mp (sub' j v)) (mem_im.mp (sub' k w))
  have s : ∑ j ∈ univ.erase i, (Y j).card = ∑ j ∈ univ.erase i, a j := by
    apply sum_congr rfl
    intro j hj
    rw [yj j (mem_erase.mp hj).1,card_im,hb,bj j hj]
  rw [card_biUnion dis,← add_sum_erase _ _ (mem_univ i),s,yi,hc] at u
  omega

namespace Large
variable {n : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
variable (h : Large r ε p θ t n G a)
include h
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)

theorem bad_scale (i : Fin r) :
    delta (G i) (a i) (a i+t) ≤ 2*K*scale p G a := by
  have k0 := h.pos
  apply (bad_bound h.obs.union (h.obs.size.trans (Nat.le_succ _)) h.exhaust.1 i).trans
  apply le_trans (sum_le_sum (fun j _ => h.holes_loss j))
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (b := losses p G a)
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => h.loss_nn j
  exact le_add_of_nonneg_left (sum_nonneg fun j _ => h.gain_nn j)

theorem bad_small (hm : H r ε ^ 26 ≤ n+1) (i : Fin r) :
    delta (G i) (a i) (a i+t) ≤ 1/K^10 := by
  have k0 := h.pos
  have m : K^26 ≤ M := by exact_mod_cast hm
  apply (h.bad_scale i).trans
  apply le_trans (mul_le_mul_of_nonneg_left h.scale_upper (by positivity : 0 ≤ 2*K))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [m,mul_le_mul_of_nonneg_right h.big (pow_pos k0 25).le,pow_pos k0 25]
end Large
end CrossMany
