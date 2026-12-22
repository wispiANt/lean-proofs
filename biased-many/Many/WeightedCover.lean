module

-- Adapted from EF.WeightedCover (Apache-2.0). Local dependencies, only biased interfaces.
public import Many.WeightedBalance
public import Many.Reversal
public import Many.Sections

@[expose] public section


open Finset
noncomputable section
namespace EF.Weighted
variable {r n t l : ℕ} {q : ℝ} {F G : Family n}

theorem nonneg (hq : 0 < q) (F : Family n) : 0 ≤ weight q F :=
  sum_nonneg fun _ _ => by positivity

theorem positive (hq : 0 < q) (h : F.Nonempty) : 0 < weight q F :=
  sum_pos (fun _ _ => by positivity) h

theorem ne_of_pos (h : 0 < weight q F) : F.Nonempty := by
  by_contra! he
  simp [he,weight] at h

theorem mono (hq : 0 < q) (h : F ⊆ G) : weight q F ≤ weight q G :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem rigid (hq : 0 < q) (h : F ⊆ G) (he : weight q G ≤ weight q F) : F = G := by
  by_contra hn
  have sub : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨h,hn⟩
  have hp := positive hq (sdiff_nonempty.mpr (not_subset.mpr (exists_of_ssubset sub)))
  have e : weight q (G \ F) + weight q F = weight q G := sum_sdiff h
  linarith

def N (q : ℝ) (H : Fin r → Family n) := ∏ i, weight q (H i)

theorem M_pos (hq : 0 < q) (r n t : ℕ) : 0 < M q r n t := by
  apply lt_of_lt_of_le _ (below (Nat.le_refl (n-t)))
  simp [score,S]
  positivity

theorem factor_pos {H : Fin r → Family n} (hq : 0 < q) (h : 0 < N q H) (i : Fin r) :
    0 < weight q (H i) :=
  lt_of_le_of_ne (nonneg hq _) (prod_ne_zero_iff.mp h.ne' i (mem_univ i)).symm

def Goal (q : ℝ) (r n t : ℕ) : Prop :=
  ∀ H : Fin r → Family n, UnionBound (n-t) H → (∀ i, (H i).Nonempty) →
    (∀ i, Downward (H i)) → M q r n t ≤ N q H → HasCover t H

theorem exact_cover {H : Fin r → Family n} (hq : 0 < q) (hr : 0 < r)
    (hb : M q r n t ≤ N q H) (hc : HasCover t H) :
    N q H = M q r n t ∧ ∃ l ≤ n-t, score q r n t l = M q r n t ∧
      Block t l (fun i => dual (H i)) := by
  obtain ⟨l,hl,C,hC,a,ha,hs⟩ := hc
  have count (i) : weight q (ball C (a i)) = (1+q)^l*S q (n-l) (a i) := by
    rw [weight_ball,hC,Nat.sub_sub_self (show l ≤ n by omega)]
  have ub (i) (_ : i ∈ univ) := mono hq (hs i)
  have pos (i) (_ : i ∈ univ) := factor_pos hq ((M_pos hq _ _ _).trans_le hb) i
  have hle := prod_le_prod₀ (fun i hi => (pos i hi).le) ub
  have h := balance_score hq hr hl a ha
  simp_rw [← count] at h
  have he := h.1.antisymm (hb.trans hle)
  obtain ⟨ba,sc⟩ := h.2 he
  refine ⟨(hle.trans h.1).antisymm hb,l,hl,sc,C,hC,a,ba,fun i => ?_⟩
  have eq : H i = ball C (a i) := by
    apply rigid hq (hs i)
    by_contra! hlt
    exact (prod_lt_prod₀ pos ub ⟨i,mem_univ _,hlt⟩).not_ge (he.le.trans hb)
  dsimp only
  rw [eq,← dual_omissions,dual_dual]

theorem all_cover (hq : 0 < q) (hc : Goal q r n t) {H : Fin r → Family n}
    (hu : UnionBound (n-t) H) (hb : M q r n t ≤ N q H) : HasCover t H := by
  have big : M q r n t ≤ N q (fun i => down (H i)) := hb.trans
    (prod_le_prod₀ (fun _ _ => nonneg hq _) (fun _ _ => mono hq (down_contains _)))
  obtain ⟨l,hl,C,he,a,ha,hs⟩ := hc _ hu.downward
    (fun i => ne_of_pos (factor_pos hq ((M_pos hq _ _ _).trans_le big) i))
    (fun i => down_closed _) big
  exact ⟨l,hl,C,he,a,ha,fun i => (down_contains _).trans (hs i)⟩

theorem upper (hq : 0 < q) (hr : 0 < r) (hc : Goal q r n t)
    {H : Fin r → Family n} (hu : UnionBound (n-t) H) : N q H ≤ M q r n t := by
  rcases le_total (N q H) (M q r n t) with h|h
  · exact h
  exact (exact_cover hq hr h (all_cover hq hc hu h)).1.le

theorem from_shifted (hq : 0 < q) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (h : ∀ H : Fin r → Family n, UnionBound (n-t) H → (∀ i, (H i).Nonempty) →
      (∀ i, Downward (H i)) → (∀ i, Right (H i)) →
      M q r n t ≤ N q H → HasCover t H) : Goal q r n t := by
  intro F hu _ hd hbig
  obtain ⟨G,hg,hright⟩ := shift_exists F
  obtain ⟨hc,hd',he⟩ := hg.invariants hu hd q
  have big : M q r n t ≤ N q G := by simpa only [N,he] using hbig
  have ne (i) := ne_of_pos (factor_pos hq ((M_pos hq _ _ _).trans_le big) i)
  obtain ⟨_,l,hl,_,V,hv,c,hc',he'⟩ := exact_cover hq (by omega) big (h G hc ne hd' hright big)
  have heq (i) : G i = ball V (c i) := by simpa using congrArg dual (he' i)
  have sum := hc'.1
  obtain ⟨W,hw,hf⟩ := hg.recover hr hu hd (by omega) (by rw [hv,sum];omega) heq
  exact ⟨l,hl,W,hw.trans hv,c,sum,fun i => (hf i).subset⟩
end EF.Weighted
