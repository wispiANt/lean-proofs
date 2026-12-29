module

public import GeneralPosition.Suppliers
public import GeneralPosition.Rate

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Scalar Two
noncomputable section
variable {d r k K : ℕ} (f : Failure d r k)
    {V : ℝ} {x : ℕ → ℝ}

theorem pair_upper {s t m L : ℕ} {w : ℝ} (hs : 1 ≤ s)
    (hp : s*L ≤ min (t*(t-1)) ((m-s)*(m-s+1)))
    (h : w^2 ≤ (s:ℝ)*L) : w ≤ t ∧ w ≤ m := by
  have hl := (hp.trans (min_le_left _ _)).trans (Nat.mul_le_mul_left t (Nat.sub_le _ _))
  have hu : s*L ≤ m*m := by
    by_cases hm : s ≤ m
    · exact (hp.trans (min_le_right _ _)).trans (Nat.mul_le_mul (by omega) (by omega))
    exact (hp.trans (min_le_right _ _)).trans (by simp [Nat.sub_eq_zero_of_le (by omega : m ≤ s)])
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    exact h.trans (by rw [sq]; exact_mod_cast hl)
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans (by rw [sq]; exact_mod_cast hu)

theorem flow (h : Roots (f.kept K) x (f.seven K) (f.higher K))
    (hm : 400000*K ≤ 14*transverse f.X f.x) (hk : 1 ≤ K)
    (hv : 1 ≤ V) (hV : ∀ j, 1 ≤ j → j ≤ 6 → x j ≤ V)
    (hsup : f.Supply K) (j : ℕ) (hj : j ≤ K) (i : Fin r) (hi : i ∈ low f.rank 6 1)
    (P : Finset (Fin r)) (D : Finset (Point d)) (hp : P.card+j ≤ K)
    (hP : ∀ l ∈ P, f.rank l ≤ 6) (hip : i ∉ P)
    (hd : D ⊆ f.pool) (hD : D.card+7*j ≤ 7*K) (hu : f.Unblocked D i) :
    rate V j*x (f.rank i) ≤ (f.release P D i).card ∧
    rate V j*x (f.rank i) ≤ transverse f.X f.x := by
  induction j generalizing i P D with
  | zero =>
    obtain ⟨hl,hq⟩ := (mem_low _ _).mp hi
    have he : rate V 0*x (f.rank i) ≤ 1 := by
      rw [rate,one_div,← div_eq_inv_mul]
      exact (div_le_one (by linarith : 0 < V)).mpr (hV _ hl hq)
    obtain ⟨A,ha,hc⟩ := hu
    have he' : f.rank i+1 ≤ (f.pool \ D).card := by
      have hcard : A.card = f.rank i+1 := hc.1.trans (by rw [(f.row i).supp.rank,f.coe_support];rfl)
      exact hcard.symm.trans_le (card_le_card ha)
    have ht := (f.path_common P D i hip hd ⟨A,ha,hc⟩).trans (min_le_left _ _)
    have hpos : 0 < f.rank i*(f.rank i+1)*((f.pool \ D).card-f.rank i) :=
      Nat.mul_pos (by positivity) (by omega)
    have ht' : 0 < (f.release P D i).card := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,zero_mul] at ht
      omega
    exact ⟨he.trans (by exact_mod_cast (show 1 ≤ (f.release P D i).card from ht')),he.trans (by exact_mod_cast
      (show 1 ≤ transverse f.X f.x by omega))⟩
  | succ j ih =>
    obtain ⟨hl,hq⟩ := (mem_low _ _).mp hi
    obtain ⟨A,ha,hc⟩ := hu
    have hcard : A.card = f.rank i+1 := hc.1.trans (by rw [(f.row i).supp.rank,f.coe_support];rfl)
    let P' := insert i P
    let D' := D ∪ A
    have hp' : P'.card+j ≤ K := by unfold P'; rw [card_insert_of_notMem hip]; omega
    have hP' : ∀ l ∈ P', f.rank l ≤ 6 := by
      intro l h
      exact (mem_insert.mp h).elim (fun he => he ▸ hq) (hP l)
    have hd' : D' ⊆ f.pool := union_subset hd (ha.trans sdiff_subset)
    have hD' : D'.card+7*j ≤ 7*K := by
      have : D'.card ≤ D.card+A.card := card_union_le _ _
      omega
    let J := f.ready P' D' (f.rank i)
    let H := f.above 7
    let Y := fun l => (f.joint P' D' l).card
    have hJ (l) (h : l ∈ J) := (mem_low _ _).mp (mem_filter.mp h).1
    have hH (l) (h : l ∈ H) : 7 ≤ f.rank l := (mem_filter.mp h).2
    have hstep := f.joint_step P D i hq hip hd ha hc (J ∪ H) (by
      intro l h
      rcases mem_union.mp h with h|h
      · exact ⟨fun he => (mem_filter.mp h).2.1 (he ▸ mem_insert_self ..),(hJ l h).1⟩
      have := hH l h
      exact ⟨by rintro rfl; omega,by omega⟩)
    have hdis : Disjoint J H := disjoint_left.mpr fun l hj hh =>
      (Nat.not_succ_le_self 6) ((hH l hh).trans (hJ l hj).2)
    have hsum : rate V j*(∑ t ∈ Icc (f.rank i) 6, f.kept K t*x t) ≤
        ∑ l ∈ J, (Y l:ℝ) := by
      apply (mul_le_mul_of_nonneg_left
        (f.ready_sum P' D' (by omega) (by omega) hm hk x h.nn) (rate_bounds hv j).1).trans
      rw [mul_sum]
      apply sum_le_sum
      intro l h
      obtain ⟨hn,hu⟩ := (mem_filter.mp h).2
      unfold Y
      rw [f.joint_low _ _ _ (hJ l h).2]
      exact (ih (by omega) l ((mem_low _ _).mpr ⟨hl.trans (hJ l h).1,(hJ l h).2⟩)
        P' D' hp' hP' hn hd' hD' hu).1
    have hhigh : rate V j*bonus (f.seven K) (f.higher K) ≤ ∑ l ∈ H, (Y l:ℝ) :=
      (mul_le_of_le_one_left (by unfold bonus; positivity) (rate_bounds hv j).2).trans
        (hsup P' D' hd' (by omega) hP' (by omega))
    apply pair_upper hl hstep
    rw [mul_pow,rate,Real.sq_sqrt (rate_bounds hv j).1,h.eq _ hl hq,mul_left_comm,
      sum_union hdis]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add,add_comm (rate V j*bonus _ _)]
    exact (add_le_add hsum hhigh).trans (le_add_of_nonneg_left (by positivity))

end
end Cascade.Failure
