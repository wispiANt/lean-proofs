module

public import Many.Outside

@[expose] public section

open Finset
namespace EF.Tail
open Weighted
variable {n k r t m : ℕ} {G : Family n} {U : PointSet n} {p w : ℝ}

theorem difference (w : ℝ) (G H : Family n) :
    weight w (G \ H) + weight w (G ∩ H) = weight w G := by
  rw [show G \ H = G \ (G ∩ H) by ext; simp only [mem_sdiff,mem_inter]; tauto]
  exact sum_sdiff inter_subset_left

theorem maximal (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) (hr : 0 < r)
    (hs : Right G) (hd : Downward G) (hb : UnionBound (n-t) (fun _ : Fin r => G))
    (ht : 1 ≤ t) (hn : t ≤ n)
    (big : ∀ i, t+r*i ≤ n → single (odds p) r n t i ≤ weight (odds p) G) :
    ∃ k, t+r*k ≤ n ∧ G = ball (front n (t+r*k)) k := by
  let w := odds p
  have hw : 0 < w := div_pos (by linarith) (by linarith)
  have le i h := (top_le hw i).trans (big i h)
  have ne := ne_of_pos (lt_of_lt_of_le (by simp [top]; positivity) (le 0 (by simpa)))
  obtain ⟨k,hk,h⟩ := concentration hp hu hc hr hs hd hb hn ne le
  have l := onset hp hu hc hr ht hk le h
  let m := t+r*k
  let U := front n m
  have uc : U.card = m := front_card hk
  have km : k ≤ U.card := by rw [uc];unfold m;nlinarith
  have b : weight w (ball U k) ≤ weight w G := by
    rw [weight_ball,uc,show n-m = n-t-r*k by unfold m;omega]
    exact big k hk
  let L := weight w (slab U k)
  have eq : L = U.card.choose k*w^k*(1+w)^Uᶜ.card := by
    unfold L slab
    rw [box_weight _ (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1) (Subset.refl _),
      layer_weight,weight_power]
  have lp : 0 < L := by
    rw [eq]
    have : (0:ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos km
    positivity
  have lg : L ≤ weight w G := by
    rw [eq,card_compl,Fintype.card_fin,uc,mul_comm]
    exact le k hk
  let M := weight w (slab U k \ G)
  let δ := M / L
  have hδ : 0 ≤ δ := div_nonneg (nonneg hw _) lp.le
  have md : M = L*δ := (mul_div_cancel₀ _ lp.ne').symm
  have hi : G ∩ cell G r t k ⊆ slab U k ∩ G := by
    intro X hx
    obtain ⟨g,c⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_box.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,(mem_cell.mp c).1.1⟩,
      mem_powerset.mpr fun _ h => mem_compl.mpr (mem_sdiff.mp h).2⟩,g⟩
  have dl : δ ≤ 1/3 := by
    apply le_of_mul_le_mul_left _ lp
    rw [← md]
    have a : M + weight w (slab U k ∩ G) = L := difference w _ _
    linarith only [lg,a,h.trans (mono hw hi)]
  have f : (∑ Y ∈ Uᶜ.powerset, w^Y.card*loss G U k Y) = (1+w)^Uᶜ.card*δ := by
    have cp : (0:ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos km
    apply mul_left_cancel₀ (show (U.card.choose k:ℝ)*w^k ≠ 0 by positivity)
    rw [← missing_sum hw km G,← mul_assoc,← eq]
    exact md
  have a := paid hp hu hc hs hd hb rfl hk l hδ dl f
  have ae : weight w (G \ ball U k) ≤ 7/8*M := by
    apply a.trans
    rw [md,eq,uc,ThreeWise.bin]
    exact le_of_eq (by ring)
  have sub : slab U k \ G ⊆ ball U k \ G := by
    intro X hx
    obtain ⟨g,i⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_ball.mpr (mem_powersetCard.mp (mem_box.mp g).1).2.le,i⟩
  have e := difference w (ball U k) G
  rw [inter_comm] at e
  have c : M ≤ weight w (ball U k \ G) := mono hw sub
  have zero : weight w (G \ ball U k) ≤ 0 := by
    linarith only [c,b,ae,e,difference w G (ball U k)]
  refine ⟨k,hk,rigid hw ?_ b⟩
  exact fun X hx => by_contra fun he => zero.not_gt (positive hw ⟨X,mem_sdiff.mpr ⟨hx,he⟩⟩)
end EF.Tail
