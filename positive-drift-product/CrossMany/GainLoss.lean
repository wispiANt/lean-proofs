module
public import CrossMany.Segment
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal EMC Real
open ThreeWise (count bin)
namespace CrossMany
variable {r n t k m : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}

theorem cover_cost {A B C : Family m} {v : ℝ} (hv : 0 < v) (sub : A ⊆ B ∪ C) (j : ℕ) :
    weight v A/S v m j ≤ weight v B/S v m j + weight v C/S v m j := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (S_pos hv _ _).le
  apply (Weighted.mono hv sub).trans
  unfold weight
  exact (le_add_of_nonneg_right (sum_nonneg fun X (_ : X ∈ B ∩ C) => (pow_pos hv X.card).le)).trans_eq
    sum_union_inter

theorem missing_loss {v : ℝ} (E : Family m) (j : ℕ) :
    weight v (ball univ j \ E)/S v m j = loss v E j := by
  have h (X) (hx : X ∈ ball univ j \ E) : X.card ≤ j := by simpa using (mem_sdiff.mp hx).1
  rw [layers_cap v h,loss]
  congr 1
  apply sum_congr rfl
  intro l hl
  have eq : layer l univ ∩ (ball univ j \ E) = layer l univ \ (layer l univ ∩ E) := by
    ext X
    by_cases u : X ∈ layer l (univ : PointSet m)
    · have v' : X ∈ ball univ j := by
        simpa [(mem_powersetCard.mp u).2] using Nat.le_of_lt_succ (mem_range.mp hl)
      simp [u,v']
    simp [u]
  unfold missing count bin
  rw [eq,card_sdiff_of_subset inter_subset_left,Nat.cast_sub (card_le_card inter_subset_left),
    card_powersetCard,card_fin]

local notation "K" => (H r ε:ℝ)
local notation "w" => oddsVec p
local notation "ℓ" => H r ε ^ 3
local notation "N" => H r ε ^ 18
local notation "E₀" => leaks p θ ε a G
local notation "T" => scale p G a
local notation "Y" => suffix (n+1) k
local notation "D" => heights p θ ε a G k
local notation "β" => rates p s

namespace Deep
variable (h : Deep r ε p θ t n G a s)
include h

theorem beta_lt (i : Fin r) : β i < 1 := (rate_range (h.valid i) ⟨h.param.pos,h.s1⟩).2.trans
  (sub_lt_self _ (h.valid i).1)
theorem positive_log : 0 < -log s := by
  have := h.pos
  exact lt_of_lt_of_le (by positivity) h.log_gap

theorem gain_estimate (hk : k < N) (good : ∑ i, leakage p θ ε a G k i ≤ T/K^10) :
    gains p G a ≤ (1+1/K^10)*(∑ i, Atom.plus Y (β i) (-log s) (D i))+2*(T/K^10) := by
  classical
  let U := fun i => (G i).filter (fun X => a i < X.card ∧
    ActiveRow (H r ε) (n+1) (a i) ∧ X.card ≤ a i+ℓ)
  have v (i) : weight (w i) (U i)/S (w i) (n+1) (a i) ≤
      (1+1/K^10)*Atom.plus Y (β i) (-log s) (D i)+leakage p θ ε a G k i := by
    have sub : U i ⊆ Atom.added Y (a i) (D i) ∪ E₀ i k := by
      intro X hx
      obtain ⟨x,y,u,z⟩ := mem_filter.mp hx
      rcases le_or_gt ((X.card:ℤ)-a i) (D i (X ∩ Y)) with q|q
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,y,q⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨x,u,z,mem_filter.mpr ⟨mem_univ _,q⟩⟩)
    exact (cover_cost (show 0 < w i from odds_pos (h.valid i)) sub (a i)).trans
      (add_le_add_left (Atom.gain_bound (h.calibrated hk.le i) (by positivity)
        (h.beta_pos i).le (h.beta_lt i).le) _)
  have g := sum_le_sum (s := univ) fun i _ => v i
  rw [sum_add_distrib,← mul_sum] at g
  have z := h.retained h.dim26 (U := U) (fun _ _ => mem_filter)
  have k0 := h.pos
  have u := div_le_div_of_nonneg_left h.scale_pos.le (pow_pos k0 10)
    (h.pow (by decide : 10 ≤ 17))
  linarith

theorem loss_estimate (hk : k < N) (good : ∑ i, leakage p θ ε a G k i ≤ T/K^10) :
    (1-1/K^10)*(∑ i, Atom.minus Y (β i) (-log s) (D i)) ≤ losses p G a+T/K^10 := by
  classical
  have v (i) : (1-1/K^10)*Atom.minus Y (β i) (-log s) (D i) ≤
      loss (w i) (G i) (a i)+leakage p θ ε a G k i := by
    have sub : Atom.removed Y (a i) (D i) ⊆ (ball univ (a i) \ G i) ∪ E₀ i k := by
      intro X hx
      obtain ⟨y,q⟩ := (mem_filter.mp hx).2
      by_cases x : X ∈ G i
      · have u : ActiveRow (H r ε) (n+1) (a i) := by
          by_contra f
          simp only [heights,f,ite_false] at q
          omega
        exact mem_union_right _ (mem_filter.mpr ⟨x,u,by omega,mem_filter.mpr ⟨mem_univ _,q⟩⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨by simpa using y,x⟩)
    rw [← missing_loss]
    exact (Atom.loss_bound (h.calibrated hk.le i) h.positive_log.le (odds_pos (h.valid i))).trans
      (cover_cost (odds_pos (h.valid i)) sub (a i))
  rw [mul_sum]
  apply (sum_le_sum fun i _ => v i).trans
  rw [sum_add_distrib]
  exact add_le_add_right good _
end Deep
end CrossMany
