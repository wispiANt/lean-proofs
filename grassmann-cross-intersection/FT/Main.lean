module

public import FT.Delete
public import FT.EqualProjection
public import FT.Line
public import FT.Mixed
public import FT.Small

@[expose] public section

/-! Induction in the order of informal-proof.md §9. The two-family alternative
is retained in the induction statement, but only the inequality is needed
for projected families in smaller ambient spaces. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {C : Submodule K V} {i j : ι}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

private theorem equal_shadows (H : Critical F S) (hi : i ∈ S)
    (ih : Bound K (S.erase i)) (hr : 3 ≤ S.card)
    {a : ℕ} (ha : a < n) (hd : 2 ≤ n-a) (hn : (S.card-1)*(n-a) < n)
    (hm : a ≤ (S.card-1)*(n-a)) (hk : ∀ j ∈ S, k j ≤ a)
    (hall : ∀ j ∈ S, 1 ≤ ratio (F j)) : Full F S := by
  let G := fun j => shadow a (F j)
  have hg (j) (hj : j ∈ S) : 1 ≤ ratio (G j) :=
    (le_min (hall j hj) le_rfl).trans (ratio_le_shadow _ (H.rank j hj).1 (hk j hj) ha)
  have he := card_erase_of_mem hi
  have hI : 2 ≤ (S.erase i).card := by omega
  have hN : (S.erase i).card * (n-a) < n := by rwa [he]
  have hu (A : Gr K V a) (hA : A ∈ G i) :
      (∏ j ∈ S.erase i, dens (projected (2*a-n) A (G j))) ≤
        (qnum q (2*a-n) / qnum q a)^(S.erase i).card := by
    have hd' := (Nat.mul_le_mul_right (n-a) hI).trans_lt hN
    have hp := project_dens ih A ha (k := fun _ => a) (fun _ _ => ⟨by omega,le_rfl⟩)
      (by rwa [he]) (Mixed.pivot_cross H hi a (fun _ => a) A hA)
    simp only [ Numeric.density,show a-(n-a) = a+a-n by omega,
      prod_const] at hp
    rw [two_mul]; exact hp
  obtain ⟨P,hp,hg'⟩ := equal_projection (S.erase i) (G i) G hI hd ha hN
    (hg i hi) (fun j hj => hg j (mem_of_mem_erase hj)) hu
  apply H.fill P
  intro j hj B hB
  have hs : G j = star a P.val := by
    by_cases e : j = i
    · exact e.symm ▸ hp
    · exact hg' j (mem_erase.mpr ⟨e,hj⟩)
  apply star_sep (B.property.le.trans (hk j hj)) ha P
  intro A hA
  have hmem : A ∈ G j := (mem_shadow _ _).mpr ⟨B,hB,(mem_filter.mp hA).2⟩
  exact (star_iff P A).mp (hs ▸ hmem)

private def Step (K : Type) [Field K] [Fintype K] (I : Finset ι) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] {l : ι → ℕ}
    (G : ∀ i, Finset (Gr K W (l i))), 2 ≤ I.card →
    (∀ i ∈ I, finrank K W ≤ I.card * (finrank K W - l i)) →
    Critical G I → Full G I ∨ Exception G I

private lemma Step.bound (h : Step K S) (hr : 2 ≤ S.card) : Bound K S := by
  intro W _ _ _ l G hdim hd hc
  by_contra! hgt
  have he := h G hr hd ⟨hdim,hc,hgt.le⟩
  exact hgt.ne (prod_eq_one (extremal_ratios he hdim)).symm


private theorem induction_step (K : Type) [Field K] [Fintype K] (S : Finset ι) :
    Step K S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro W _ _ _ l G hr hdim H
    let N := finrank K W
    by_cases htwo : S.card = 2
    · apply H.two htwo
      intro j hj
      have h := hdim j hj
      rw [htwo] at h
      have := H.rank j hj
      omega
    have hr3 : 3 ≤ S.card := by omega
    left
    have hS : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨t,ht,hmax⟩ := S.exists_max_image l hS
    let a := l t
    let d := N-a
    have ha : a < N := (H.rank t ht).2
    have hd : 1 ≤ d := by unfold d; omega
    have hupper : N ≤ S.card*d := hdim t ht
    have herase (j) (hj : j ∈ S) : 2 ≤ (S.erase j).card := by
      rw [card_erase_of_mem hj]
      omega
    by_cases hdel : N ≤ (S.card-1)*d
    · apply H.delete hr3
      intro j hj
      apply ih _ (erase_ssubset hj) G (herase j hj)
      intro u hu
      rw [card_erase_of_mem hj]
      exact hdel.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hmax u (mem_of_mem_erase hu)) N))
    have hlow : (S.card-1)*d < N := lt_of_not_ge hdel
    by_cases hline : d = 1
    · rw [hline, mul_one] at hupper hlow
      apply H.line
      change N = _
      omega
    have hd2 : 2 ≤ d := by omega
    have hm : a ≤ (S.card-1)*d := by
      have h := Nat.sub_mul S.card 1 d
      rw [one_mul] at h
      have hd' : d = N-a := rfl
      omega
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (fun j => ratio (G j)) hS
    have hb : Bound K (S.erase p) := Step.bound (ih _ (erase_ssubset hp)) (herase p hp)
    by_cases hlo : 1 ≤ ratio (G p)
    · exact equal_shadows H hp hb hr3 ha hd2 hlow hm hmax
        (fun j hj => hlo.trans (hmin j hj))
    have hhi : ∃ j ∈ S, 1 < ratio (G j) := by
      by_contra! he
      have h := H.large
      rw [← mul_prod_erase _ _ hp] at h
      have hb' : (∏ j ∈ S.erase p, ratio (G j)) ≤ 1 :=
        prod_le_one₀ (fun _ _ => ratio_nonneg _) (fun j hj => he j (mem_of_mem_erase hj))
      exact hlo (h.trans (mul_le_of_le_one_right (H.pos hp).le hb'))
    by_cases hs : ∃ j ∈ S, l j ≤ d+1
    · exact (H.small hr3 hd2 hupper (fun j hj => (hmax j hj).trans
        (show a ≤ N - d by unfold d; omega)) ⟨p,hp,lt_of_not_ge hlo⟩ hhi hs).elim
    push Not at hs
    exact (Mixed.contradiction H hp hb hr3 ha hd2 hlow hm
      (fun j hj => ⟨hs j hj,hmax j hj⟩) (lt_of_not_ge hlo) hmin hhi).elim

/-- Sharp bound in units of the individual star sizes. -/
theorem normalized (hr : 2 ≤ S.card) (hrank : ∀ i ∈ S, 0 < k i ∧ k i < n)
    (hd : ∀ i ∈ S, n ≤ S.card * (n - k i)) (hc : Cross F S) :
    (∏ i ∈ S, ratio (F i)) ≤ 1 ∧
    ((∏ i ∈ S, ratio (F i)) = 1 ↔ Full F S ∨ Exception F S) :=
  ⟨Step.bound (induction_step K S) hr F hrank hd hc,
    fun he => induction_step K S F hr hd ⟨hrank,hc,he.ge⟩,
    fun h => prod_eq_one (extremal_ratios h hrank)⟩

end FT
