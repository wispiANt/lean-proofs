module

public import Many.Narrow

@[expose] public section

open Finset ThreeWise
namespace EF.Tail
variable {n k r t b s m : ℕ} {G : Family n} {U Y : PointSet n} {p w δ : ℝ}

theorem outside (hw : 0 < w) (hd : Downward G) :
    weight w (G \ ball (front n m) k) ≤
      (∑ s ∈ Icc 1 n, N G m (k+s)*w^s)*w^k*(1+w)^(front n m)ᶜ.card := by
  let U := front n m
  let D := fun s => U.powersetCard (k+s) ∩ G
  let E := (Icc 1 n).biUnion D
  have sub : G \ ball U k ⊆ box U E Uᶜ.powerset := by
    intro X hx
    obtain ⟨g,l⟩ := mem_sdiff.mp hx
    rw [mem_ball,not_le] at l
    have u := card_finset_fin_le (X ∩ U)
    exact mem_box.mpr ⟨mem_biUnion.mpr ⟨(X ∩ U).card-k,mem_Icc.mpr (by omega),
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩,hd X g _ inter_subset_left⟩⟩,
      mem_powerset.mpr fun _ h => mem_compl.mpr (mem_sdiff.mp h).2⟩
  have e : E ⊆ U.powerset := by
    intro X hx
    obtain ⟨s,_,h⟩ := mem_biUnion.mp hx
    exact mem_powerset.mpr (mem_powersetCard.mp (mem_inter.mp h).1).1
  apply (Weighted.mono hw sub).trans
  rw [box_weight _ e (Subset.refl _),weight_power]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have d : Set.PairwiseDisjoint (↑(Icc 1 n)) D := by
    intro i _ j _ ij
    apply disjoint_left.mpr
    intro X hi hj
    have a := (mem_powersetCard.mp (mem_inter.mp hi).1).2
    have b := (mem_powersetCard.mp (mem_inter.mp hj).1).2
    omega
  unfold E
  rw [weight,sum_biUnion d,sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl (g := fun _ => w^(k+s)) (fun X h => by
    rw [(mem_powersetCard.mp (mem_inter.mp h).1).2]),sum_const,nsmul_eq_mul,pow_add]
  change N G m (k+s)*_ = _
  ring

theorem paid (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p))
    (hs : Right G) (hd : Downward G) (hb : UnionBound (n-t) (fun _ : Fin r => G))
    (hm : t+r*k = m) (hn : m ≤ n) (large : 19*r*k < m)
    (hδ : 0 ≤ δ) (hl : δ ≤ 1/3)
    (he : (∑ Y ∈ (front n m)ᶜ.powerset, odds p^Y.card*loss G (front n m) k Y) =
      (1+odds p)^(front n m)ᶜ.card*δ) :
    weight (odds p) (G \ ball (front n m) k) ≤
      7/8*δ*bin m k*odds p^k*(1+odds p)^(front n m)ᶜ.card := by
  have hr : (10:ℝ) < r := by nlinarith
  have rn : 10 < r := by exact_mod_cast hr
  have km : k < m := by nlinarith
  have hw : 0 < odds p := div_pos (by linarith) (by linarith)
  have wq : odds p ≤ 2*(1-p) := (div_le_iff₀ (by linarith : 0 < p)).mpr (by nlinarith)
  have hU : k ≤ (front n m).card := by rw [front_card hn];omega
  obtain ⟨b,bp,br,bc,bd,Y,hy,nw,low,i⟩ := pick hp hu hc hU hδ hl he
  have f s (sp : 0 < s) := band_count (G := G) hn km (s := s) (b := b)
    (fun H hh => crowded hs hd hb hm hn br large hy nw low hh sp)
  apply (outside hw hd).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let x := ThreeWise.odds m k
  have x0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast km.le))
  have xr : 18*r*x ≤ 1 := by
    unfold x ThreeWise.odds
    rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr (by exact_mod_cast km : (k:ℝ) < m))]
    have e : 19*(r:ℝ)*k < m := by exact_mod_cast large
    nlinarith
  by_cases one : b = 1
  · subst b
    have l := loss_nn hU G Y
    apply narrow hw (by linarith) l (by nlinarith [i rfl]) hδ
    intro s sp
    exact narrow_layer x0 (by nlinarith) (ThreeWise.odds_pos km) sp l (f s sp)
      (cube_count hs hd hb hm hn br large hy nw sp)
  exact wide hw wq hδ (by omega) bc bd hc x0 xr f
end EF.Tail
