module
public import JHighEdge
@[expose] public section
/-!
When the core is large and has too few high vertices, a positive fraction
of all pairs yield degree-raising insertions. The reverse count is at most
three times the number of high vertices. Weighting by the shortfall from
a small linear threshold gives a bounded expected shortfall.
-/
namespace Joint
open KS KSRandom KSDouble Pin Finset Filter KSAttachment
noncomputable section
open scoped Classical
variable {n : ℕ} {s : Board n} {δ a p c : ℝ}

namespace Density
private theorem info (h : loss δ a s ≠ 0) :
    δ*n ≤ (W s).card ∧ ((hi s).card : ℝ) ≤ a*n := by
  unfold loss at h
  split at h
  · rename_i w
    exact ⟨w,le_of_not_gt fun t => h (max_eq_right (sub_nonpos.mpr t.le))⟩
  contradiction

theorem upper (s : Board n) :
    (∑ i, ∑ j, ind (dst s i j)*loss δ a s) ≤ 3*a*n*loss δ a s := by
  simp only [← sum_mul]
  by_cases h : loss δ a s = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_right _ (nonneg _)
  rw [← sum_subset (subset_univ (hi s)) (fun i _ z => sum_eq_zero fun _ _ =>
    ind_no (show ¬dst s i _ from fun v => z v.1))]
  apply le_trans (b:=∑ _ ∈ hi s, (3:ℝ))
  · apply sum_le_sum
    intro i hi'
    by_cases e : (adj s i).card = 3
    · rw [← sum_subset (subset_univ (adj s i)) (fun j _ z =>
        ind_no (show ¬dst s i j from fun v => z v.2.2))]
      rw [sum_congr rfl (fun j hj => ind_yes (show dst s i j from ⟨hi',e,hj⟩)),sum_const,e]
      norm_num
    rw [sum_eq_zero fun j _ => ind_no (show ¬dst s i j from fun v => e v.2.1)]
    norm_num
  rw [sum_const,nsmul_eq_mul]
  linarith [(info h).2]

private theorem card_diff (X Y : Finset (Fin n)) :
    (X.card : ℝ) ≤ (X \ Y).card + (Y.card : ℝ) := by
  have t : X ⊆ (X \ Y) ∪ Y := by
    intro j hj
    by_cases a : j ∈ Y
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨hj,a⟩)
  exact_mod_cast (card_le_card t).trans (card_union_le _ _)

theorem lower (ha : a ≤ δ/2) (hn : 6 ≤ δ*n) (s : Board n) :
    (δ*n/2)^2 * loss δ a s - (n:ℝ)^2*2 ≤
    ∑ i, ∑ j, (ind (src s i j)*loss δ a s - 2) := by
  simp only [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [sq (n:ℝ),mul_assoc (n:ℝ)]
  refine sub_le_sub_right ?_ _
  by_cases h : loss δ a s = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_right _ (nonneg _)
  obtain ⟨w,b⟩ := info h
  rw [sq]
  let Y := W s \ hi s
  apply le_trans (b:=∑ _ ∈ Y, δ*n/2)
  · rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    unfold Y
    linarith [card_diff (W s) (hi s),mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Y) fun _ _ _ =>
    sum_nonneg fun _ _ => (ind_bounds _).1)
  apply sum_le_sum
  intro i hmem
  obtain ⟨l,r⟩ := mem_sdiff.mp hmem
  let X := W s \ insert i (adj s i)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => (ind_bounds _).1)
  have eq (j) (hj : j ∈ X) : ind (src s i j) = 1 := by
    obtain ⟨t,u⟩ := mem_sdiff.mp hj
    rw [mem_insert,not_or] at u
    exact ind_yes ⟨l,r,t,Ne.symm u.1,u.2⟩
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_one]
  have z : ((insert i (adj s i)).card:ℝ) ≤ 3 := by
    have k := card_insert_le i (adj s i)
    rw [degree_two l r] at k
    exact_mod_cast k
  unfold X
  linarith [card_diff (W s) (insert i (adj s i))]

theorem loss_bound (ha : a ≤ δ/2) (hb : a ≤ c*δ^2/24) (hn : 6 ≤ δ*n)
    (pos : 0 < (n:ℝ)) (hp : 0 ≤ c/n) (hq : c/n ≤ 1) :
    3*a*avg (c/n) (loss (n:=n) δ a) ≤ 2*c := by
  have l := avg_mono hp hq (lower ha hn)
  have u := avg_mono hp hq (upper (n:=n) (δ:=δ) (a:=a))
  rw [avg_sub,avg_mul,avg_const] at l
  rw [avg_mul] at u
  have k := (mul_le_mul_of_nonneg_left l hp).trans ((resampling hp hq).trans u)
  have nn := avg_mono hp hq (fun s : Board n => nonneg (δ:=δ) (a:=a) s)
  rw [avg_const] at nn
  field_simp at k
  linarith only [k,mul_le_mul_of_nonneg_right hb nn]

theorem markov (ha : 0 < a) (hp : 0 ≤ p) (hq : p ≤ 1) :
    mass p (fun s : Board n => ¬ a/2*n ≤ (hi s).card) * (a/2*n) ≤
      avg p (loss (n:=n) δ a) +
      mass p (fun s : Board n => ¬ δ*n ≤ (W s).card) * (a/2*n) := by
  rw [← avg_ind,← avg_ind,← avg_mul_right,← avg_mul_right,← avg_add]
  apply avg_mono hp hq
  intro s
  by_cases h : a/2*n ≤ (hi s).card
  · rw [ind_no (not_not.mpr h),zero_mul]
    exact add_nonneg (nonneg _) (mul_nonneg (ind_bounds _).1 (by positivity))
  rw [ind_yes h,one_mul]
  by_cases k : δ*n ≤ (W s).card
  · rw [ind_no (not_not.mpr k),zero_mul,add_zero,loss,ite_eq_left k]
    exact le_max_of_le_left (by linarith)
  rw [ind_yes k,one_mul]
  exact le_add_of_nonneg_left (nonneg _)
end Density

open Density
theorem high_law (hc : Real.exp 1 < c) :
    ∃ δ > (0:ℝ), U.Typical c (fun n E => δ*n ≤ (highV E).card) := by
  have cp := (Real.exp_pos _).trans hc
  obtain ⟨δ,hd,hw⟩ := PSize.large hc
  let a := min (δ/2) (c*δ^2/24)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a/2,half_pos ha,?_⟩
  intro z hz
  filter_upwards [valid cp.le,hw _ (half_pos hz),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*c/(3*a*(z/2)*(a/2))))]
    with n hn h t b
  obtain ⟨pos,hp,hq⟩ := hn
  have k : 6 ≤ δ*n := (div_le_iff₀' hd).mp t
  have l := loss_bound (min_le_left _ _) (min_le_right _ _) k pos hp hq.le
  have u : avg (c/n) (loss (n:=n) δ a) ≤ z/2*(a/2*n) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*a)
    apply l.trans
    rw [← mul_assoc,← mul_assoc]
    exact (div_le_iff₀' (by positivity)).mp b
  change mass (c/n) (fun s : Board n => ¬ a/2*n ≤ (hi s).card) ≤ z
  apply le_of_mul_le_mul_right _ (by positivity : 0 < a/2*n)
  apply (markov (δ:=δ) ha hp hq.le).trans
  change mass (c/n) (fun s : Board n => ¬ δ*n ≤ (W s).card) ≤ z/2 at h
  linarith only [u,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ a/2*n)]
end
end Joint
#print axioms Joint.high_law
