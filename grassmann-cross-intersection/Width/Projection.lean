module

public import Width.Dual
public import Width.Binary
public import Width.Regular

@[expose] public section

noncomputable section
open Module Finset FT FT.Numeric
open scoped Classical
namespace Width

variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r d : ℕ} {I : Finset ι}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

lemma at_center (hd : d < n) :
    mass q d n (↑(n)-1) = density q n d := by
  obtain ⟨H,_,hh⟩ := exists_rank_le (⊤ : Submodule K V)
    (show n-1 ≤ _ by rw [finrank_top]; omega)
  have hh' : finrank K H + 1 = n := by omega
  have h := dens_inside H hh' hd.le
  rw [FT.dens,inside_card] at h
  rw [mass,total hd.le,← show (↑(finrank K H):ℝ) = ↑(n)-1 by
    rw [hh,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one],
    total (show d ≤ finrank K H by omega)]
  exact h

lemma mass_dens {F : Finset (Gr K V d)} {x : ℝ} (h : HasWidth F x) :
    mass q d n x = FT.dens F := by rw [mass,h.count,total (dim_le h.ne),FT.dens]

private lemma scalar {x : ℝ} {w : ι → ℝ}
    (H : Data I q d n x w) (hd : 2 ≤ d) (hn : n = (I.card+1)*d) :
    Witness I (mass q d n x) (density q (n-d) d)
      (fun i => mass q d n (w i)) (Numeric.odds q n d) := by
  have hq := card_ge_two K
  have hm := H.hm
  have ht : I.card*d < n := by nlinarith
  have hh : 2*d < n := by nlinarith
  have he : n = d+d+(n-2*d) := by omega
  by_cases good : 3 ≤ d ∨ 4 ≤ I.card+1 ∨ 3 ≤ q
  · obtain ⟨ha,hb,_,_,hl,heq⟩ := equal_params hq hd hm ht
    have el : loss (density q n d) (Numeric.odds q n d) 1 = baseline q n d d := by
      rw [loss,← hl]
      have h1 := ha.1
      have h2 := sub_pos.mpr ha.2
      field_simp
    rw [← heq,← el]
    refine regular H hq hd hn good (at_center (by omega : d < n)).symm
      (density_lt hq (by omega) (by omega)) (Numeric.odds_pos hq (by omega) (by omega)) ?_ ?_
    · rw [el]; exact hb.1
    · rw [el]
      exact baseline_rel hq (by omega) (by omega) (by omega) he
  push Not at good
  have h2 : d = 2 := by omega
  have hm2 : I.card = 2 := by omega
  have hn6 : n = 6 := by rw [hn,hm2,h2]
  have hq2 : q = 2 := by
    have h3 : Fintype.card K < 3 := by exact_mod_cast good.2.2
    have h4 : 2 ≤ Fintype.card K := by exact_mod_cast hq
    exact_mod_cast (by omega : Fintype.card K = 2)
  rw [h2,hn6,hq2] at H ⊢
  norm_num [density,Numeric.odds,qnum] at H ⊢
  exact binary H hm2

open FT.Scaled
private lemma exclude (F : Finset (Gr K V d)) (G : ι → Finset (Gr K V d)) {b : ℝ}
    (hd : 0 < d) (hn : d+d ≤ n) (hs : 0 < FT.dens F ∧ FT.dens F < 1)
    (hg : ∀ i ∈ I, 0 < FT.dens (G i))
    (hU : ∀ A ∈ F, (∏ i ∈ I, disjAvg d (ind (G i)) A) ≤ b^I.card)
    (hw : Witness I (FT.dens F) b (fun i => FT.dens (G i)) (FT.odds K V d)) : False := by
  let := gr_nonempty (show d ≤ n by omega)
  obtain ⟨L,hL,hc,hK,hvar,hlt⟩ := hw.exists_loss
  apply hlt.not_ge
  have hF := weight_range hs.1 (le_refl (FT.dens F))
  have hwG i (hi : i ∈ I) : weight (G i) (FT.dens (G i)) = ind (G i) := by
    rw [weight,div_self (hg i hi).ne',one_smul]
  refine (projection_moment I _ (fun i => disjAvg d (ind (G i))) _ (fun i => FT.dens (G i))
    (fun _ => L) _ hs hF (weight_avg hs.1 le_rfl) hg (fun _ _ => hL)
    (fun _ _ => hc) (by rw [sum_const,nsmul_eq_mul]; exact hK) ?_ ?_ ?_).1
  · intro i _
    rw [avg_disjAvg hn,Base.ind_avg]
  · intro i hi
    have h := projected_var hd hd hn (hg i hi) le_rfl
    rw [hwG i hi] at h
    exact h.trans (hvar i hi)
  · exact fun A hA => hU A (weight_support A hA)

lemma large_boundary (hr : 3 ≤ r) (hd : 2 ≤ d) (hn : n = r*d) :
    Rect K V r d := by
  intro F w hc hw hs
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image univ w hne
  let I := univ.erase i
  have hm : I.card+1 = r := by simp [I]; omega
  have hn' : n = (I.card+1)*d := by rw [hm,hn]
  have hm' : 2 ≤ I.card := by omega
  have hdn : 2*d < n := by nlinarith
  have hq := field_gt_one K
  have ha := at_center (show d < n by omega)
  let G := fun j => dualFam (F j)
  have hG j : FT.dens (G j) = mass q d n (w j) := by
    rw [mass_dens (hw j),dens_dualFam _ (by omega)]
  have hx := (cross_iff G).mp ((dual_cross F (fun _ => by omega)).mp hc)
  have hsmall : w i < ↑(n)-1 ∨ ∀ j, w j = ↑(n)-1 := by
    by_cases hl : w i < ↑(n)-1
    · exact Or.inl hl
    right
    have hk : 0 < n-d ∧ n-d < finrank K (Dual K V) := by
      rw [Subspace.dual_finrank_eq]; omega
    have hd' : finrank K (Dual K V) ≤ (univ : Finset (Fin r)).card *
        (finrank K (Dual K V)-(n-d)) := by
      rw [Subspace.dual_finrank_eq,card_univ,Fintype.card_fin,Nat.sub_sub_self (by omega),← hn]
    have hb := (normalized (by simp; omega : 2 ≤ (univ : Finset (Fin r)).card)
      (fun _ _ => hk) (fun _ _ => hd') hx).1
    have hR (j) : 1 ≤ ratio (G j) := by
      rw [ratio,hG,Subspace.dual_finrank_eq]
      change 1 ≤ mass q d n (w j) / density q n d
      rw [one_le_div
        (density_pos (card_ge_two K) (show d < n by omega)),← ha]
      have h := (le_of_not_gt hl).trans (hmin j (mem_univ _))
      rcases h.eq_or_lt with e|e
      · rw [e]
      · exact (mass_mono hq (by omega) ((hw j).lo.trans (hw j).hi)
          (by have ht : (d:ℝ)+1 ≤ ↑(n) := by exact_mod_cast (show d+1 ≤ n by omega)
              linarith) e).le
    have he := (normalized (by simp; omega : 2 ≤ (univ : Finset (Fin r)).card)
      (fun _ _ => hk) (fun _ _ => hd') hx).2.mp
      (le_antisymm hb (one_le_prod₀ (fun j _ => hR j)))
    exact (equality (by omega) (fun _ => by constructor <;> omega) (fun _ => hn.le)
      hc hw).mpr ((dual_extremal F (fun _ => by omega)).mp ((FT.extremal_iff G).mpr he))
  rcases hsmall with hsmall|ht
  · exfalso
    have hsum : (↑(n):ℝ)-1-w i ≤ ∑ j ∈ I, (w j-(↑(n)-1)) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      rw [← add_sum_erase _ _ hi] at hs
      have he : (I.card:ℝ)+1 = r := by exact_mod_cast hm
      rw [← he] at hs
      unfold I at *
      linarith
    have hlow : (d:ℝ) ≤ ↑(n)-(I.card+1:ℝ) := by
      have he : (d:ℝ)+(I.card+1:ℝ) ≤ ↑(n) := by
        exact_mod_cast (by nlinarith : d+(I.card+1) ≤ n)
      linarith
    have H : Data I q d n (w i) w := ⟨hq,by omega,hm',hlow,(hw i).lo,hsmall,
      fun j _ => hmin j (mem_univ _),fun j _ => (hw j).hi,hsum⟩
    have hsc := scalar H hd hn'
    have ih : Bound K I := by
      intro W _ _ _ k A hk hdim hcr
      exact (normalized hm' hk hdim hcr).1
    have hm2 : n-d ≤ I.card * (n-(n-d)) := by
      rw [Nat.sub_sub_self (by omega)]; rw [add_mul, one_mul] at hn'; omega
    have hu := project_avg ih (G i) (F := G) (by rw [Subspace.dual_finrank_eq]; omega)
      (fun _ _ => by rw [Subspace.dual_finrank_eq]; constructor <;> omega)
      (by rw [Subspace.dual_finrank_eq]; exact hm2)
      (fun A hA => by
        have h := hx.fix hi hA
        rw [top_inf_eq] at h
        convert h using 1
        unfold I
        congr 1
        exact Subsingleton.elim _ _)
    have hg j : FT.dens (dualFam (G j)) = mass q d n (w j) := by
      rw [dens_dualFam _ (by rw [Subspace.dual_finrank_eq];omega),hG]
    have hp j := mass_pos hq ((hw j).lo.trans (hw j).hi) (hw j).lo
    have he : finrank K (Dual K V)-(n-d) = d := by rw [Subspace.dual_finrank_eq]; omega
    have he' : finrank K (Dual K (Dual K V)) = n := by rw [Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq]
    refine exclude (dualFam (G i)) (fun j => dualFam (G j)) (I := I)
      (b := density q (n-d) d) (by omega) (by omega) ?_ ?_ ?_ ?_
    · rw [hg]
      exact ⟨hp i,(mass_mono hq H.hd ((hw i).lo.trans (hw i).hi)
        H.hx (by linarith : w i < ↑(n))).trans_eq H.top⟩
    · exact fun j _ => (hg j).symm ▸ hp j
    · simpa only [he,prod_const] using hu
    · simp only [hg,FT.odds,he,he']
      exact hsc
  · exact ht

end Width
