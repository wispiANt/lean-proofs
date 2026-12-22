module

public import Many.Concentration

@[expose] public section


open Finset
namespace EF.Tail
open Weighted
variable {n r t i k : ℕ} {p : ℝ} {G : Family n}

theorem onset (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) (hr : 0 < r)
    (ht : 1 ≤ t) (hn : t+r*k ≤ n)
    (big : ∀ i, t+r*i ≤ n → top (odds p) n r t i ≤ weight (odds p) G)
    (mass : 2/3*weight (odds p) G ≤ weight (odds p) (G ∩ cell G r t k)) :
    19*r*k < t+r*k := by
  cases k with
  | zero => simp; omega
  | succ k =>
    let m := t+r*k
    let U := front n (t+r*(k+1))
    have mp : 0 < m := by unfold m; omega
    have mn : m ≤ n := by unfold m; rw [Nat.mul_add,Nat.mul_one] at hn; omega
    have hU : U.card = m+r := by unfold U m; rw [front_card hn,Nat.mul_add,Nat.mul_one,add_assoc]
    have hw : 0 < odds p := div_pos (by linarith) (by linarith)
    have sub : G ∩ cell G r t (k+1) ⊆ box U ((front n m).powersetCard (k+1)) Uᶜ.powerset := by
      intro X hx
      have h := (mem_cell.mp (mem_inter.mp hx).2).1
      have inc : front n m ⊆ U := front_mono (by unfold m; rw [Nat.mul_add,Nat.mul_one]; omega)
      have b := h.before hr (Nat.lt_succ_self _)
      have eq : X ∩ front n m = X ∩ U := eq_of_subset_of_card_le
        (inter_subset_inter (Subset.refl _) inc) (h.1.trans_le b)
      exact mem_box.mpr ⟨mem_powersetCard.mpr ⟨eq ▸ inter_subset_right,h.1⟩,
        mem_powerset.mpr (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)⟩
    have le := (mul_le_mul_of_nonneg_left (big k mn) (by norm_num : (0:ℝ) ≤ 2/3)).trans
      (mass.trans (mono hw sub))
    have inc : front n m ⊆ U := front_mono (by unfold m; rw [Nat.mul_add,Nat.mul_one]; omega)
    rw [box_weight _ (fun A h => mem_powerset.mpr ((mem_powersetCard.mp h).1.trans inc))
      (Subset.refl _),layer_weight,front_card mn,weight_power,card_compl,Fintype.card_fin,hU] at le
    change 2/3*((1+odds p)^(n-m)*((m.choose k:ℝ)*odds p^k)) ≤ _ at le
    have e : n-m = n-(m+r)+r := by have := card_finset_fin_le U; omega
    rw [e,pow_add,pow_succ (odds p)] at le
    have b : 2/3*(1+odds p)^r*m.choose k ≤ m.choose (k+1)*odds p := by
      apply le_of_mul_le_mul_right _ (show 0 < (1+odds p)^(n-(m+r))*odds p^k by positivity)
      linarith only [le]
    have h0 : 0 < p := by linarith
    have v : (1+odds p)^r*p^r = 1 := by
      rw [← mul_pow,show (1+odds p)*p = 1 by unfold odds; field_simp; ring,one_pow]
    have km : k ≤ m := (Nat.le_mul_of_pos_left k hr).trans (Nat.le_add_left _ _)
    have step : (m.choose (k+1):ℝ)*((k:ℝ)+1) ≤ m.choose k*(m:ℝ) := by
      have h := Nat.choose_succ_right_eq m k
      exact_mod_cast (h.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    have bp : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos km
    have c : 2/3*((k:ℝ)+1) ≤ m*odds p*p^r := by
      apply le_of_mul_le_mul_left _ bp
      have h := mul_le_mul_of_nonneg_right b (show 0 ≤ ((k:ℝ)+1)*p^r by positivity)
      linarith only [h,mul_le_mul_of_nonneg_right step (show 0 ≤ odds p*p^r by positivity),
        congrArg (fun z => z*((k:ℝ)+1)*m.choose k) v]
    have m0 : (0:ℝ) < m := by exact_mod_cast mp
    have h : 19*(r:ℝ)*(k+1) < m := by
      linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg r),
        mul_le_mul_of_nonneg_left (sharp_decay hp hu hc) m0.le,m0]
    exact lt_of_lt_of_le (by exact_mod_cast h : 19*r*(k+1) < m)
      (by unfold m; rw [Nat.mul_add,Nat.mul_one]; omega)
end EF.Tail
