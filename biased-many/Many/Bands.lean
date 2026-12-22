module

public import Many.Strip

@[expose] public section

open Finset EMC ThreeWise.General ThreeWise
namespace EF.Tail
variable {n k r t b s m : ℕ} {G : Family n} {U Y A H : PointSet n}
noncomputable def N (G : Family n) (m k : ℕ) : ℝ := ((front n m).powersetCard k ∩ G).card

theorem band_count (hn : m ≤ n) (km : k < m)
    (h : ∀ H ∈ (front n m).powersetCard (k+s) ∩ G,
      ∃ d ∈ Icc 1 k, s+d ≤ (H ∩ band n m b d).card) :
    N G m (k+s) ≤ ∑ d ∈ Icc 1 k, bin (3*b*d/2) (s+d)*(bin m k*ThreeWise.odds m k^d) := by
  let D := fun d => ((band n m b d).powersetCard (s+d) ×ˢ
    (front n m).powersetCard (k-d)).image fun p => p.1 ∪ p.2
  have sub : (front n m).powersetCard (k+s) ∩ G ⊆ (Icc 1 k).biUnion D := by
    intro H hH
    obtain ⟨d,hd,e⟩ := h H hH
    obtain ⟨X,hx,c⟩ := exists_subset_card_eq e
    have l : X ⊆ H := hx.trans inter_subset_left
    obtain ⟨i,j⟩ := mem_powersetCard.mp (mem_inter.mp hH).1
    refine mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨(X,H \ X),
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨hx.trans inter_subset_right,c⟩,
        mem_powersetCard.mpr ⟨sdiff_subset.trans i,by rw [card_sdiff_of_subset l,j,c];omega⟩⟩,?_⟩⟩
    exact union_sdiff_of_subset l
  have le := (card_le_card sub).trans card_biUnion_le
  unfold N
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr le)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro d hd
  have dc : (band n m b d).card ≤ 3*b*d/2 := by
    unfold band
    rw [card_sdiff_of_subset (front_mono (Nat.sub_le _ _)),front_card hn,front_card (by omega)]
    omega
  have hl : (D d).card ≤ (3*b*d/2).choose (s+d)*m.choose (k-d) := by
    refine card_image_le.trans ?_
    rw [card_product,card_powersetCard,card_powersetCard,front_card hn]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ dc)
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hl)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (downward km (mem_Icc.mp hd).2) (Nat.cast_nonneg _)

theorem cube_count (hs : Right G) (hd : Downward G) (hb : UnionBound (n-t) (fun _ : Fin r => G))
    (hm : t+r*k = m) (hn : m ≤ n) (br : 1 < r) (large : 19*r*k < m)
    (hy : Y ⊆ (front n m)ᶜ) (nw : Y ∉ walk (front n m)ᶜ (r-1) 1)
    (sp : 0 < s) (sk : s < k) :
    N G m (k+s) * ThreeWise.odds m k^s ≤ 4*loss G (front n m) k Y^3*bin m k := by
  let U := front n m
  let E := fiber G U Y
  have uc : U.card = m := front_card hn
  have mk : 5*k ≤ m := by nlinarith
  have u : avg (layer (k+s) U) (ind G)*(1/4) ≤ loss G U k Y^3 := by
    refine le_trans ?_ (missing_cube (k := k) (l := k+s) (U := U) (by omega) E G)
    rw [← avg_mul_right]
    apply avg_mono
    intro H hH
    by_cases e : H ∈ G
    case neg => simp [ind,e]
    rw [show ind G H = 1 from if_pos e,one_mul,one_mul]
    apply le_max_of_le_left
    obtain ⟨i,j⟩ := mem_powersetCard.mp hH
    have c : (U \ H).card = m-(k+s) := by rw [card_sdiff_of_subset i,uc,j]
    have bad : ∀ A ∈ layer k (U \ H) ∩ E, ¬fits (U \ H) (r-1) A := by
      intro A ha fit
      obtain ⟨asub,ac⟩ := mem_powersetCard.mp (mem_inter.mp ha).1
      obtain ⟨z,hz,h⟩ := strip hs hb hm hn br hy nw
        (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨asub.trans sdiff_subset,ac⟩,(mem_inter.mp ha).2⟩)
        (mem_inter.mpr ⟨hH,e⟩) sp
      have f := fit_strip (hz.le.trans hn) fit
      have eq : (U \ H) \ front n z = (U \ front n z) \ (H \ front n z) := by
        ext; simp only [mem_sdiff]; tauto
      rw [eq,card_sdiff_of_subset (sdiff_subset_sdiff i (Subset.refl _))] at f
      have g := card_le_card (sdiff_subset_sdiff i (Subset.refl (front n z)))
      have v : (U \ front n z).card = m-z := by
        rw [card_sdiff_of_subset (front_mono hz.le),uc,front_card (hz.le.trans hn)]
      omega
    have a := density_loss (fiber_right hs hd hy) (by omega) (by omega) bad
    have l : 4*(r-1)*k < (U \ H).card := by
      rw [c]; have := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 (Nat.sub_le r 1)); have aux : 4*r*k + (k+s) < m := by nlinarith
      omega
    have w : 4*((r-1:ℕ):ℝ)*k < (U \ H).card := by exact_mod_cast l
    unfold K
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (U \ H).card by exact_mod_cast (by omega : 0 < (U \ H).card))
    linarith
  rw [density,uc] at u
  have pp : (0:ℝ) < m.choose (k+s) := by exact_mod_cast Nat.choose_pos (by omega : k+s ≤ m)
  rw [div_mul_eq_mul_div,div_le_iff₀ pp] at u
  have a := upward mk sk
  have op := ThreeWise.odds_pos (by omega : k < m) (by omega)
  change N G m (k+s)*(1/4) ≤ loss G U k Y^3*bin m (k+s) at u
  change _ ≤ 4*loss G U k Y^3*_
  linarith only [mul_le_mul_of_nonneg_right u (pow_nonneg op.le s),
    mul_le_mul_of_nonneg_left a (pow_nonneg (loss_nn (by omega : k ≤ U.card) G Y) 3)]
end EF.Tail
