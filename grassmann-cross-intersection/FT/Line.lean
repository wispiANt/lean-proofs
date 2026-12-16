module

public import FT.Shadow
public import FT.Telescope

@[expose] public section

/-!
# The line boundary

We use the primal version of the independent transversal lemma. To bound
the ratios on a defective set, take the shadow all the way up to the
hyperplanes. The common intersection persists under this operation.
-/
noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S J : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {a : ℕ} {C : Submodule K V}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

lemma ratio_of_common_space (G : Finset (Gr K V a)) (ha : 0 < a) (han : a < n)
    (hC : 2 ≤ finrank K C) (hg : ∀ A ∈ G, C ≤ A.val) :
    ratio G ≤ 1 / q^(finrank K C - 1) := by
  have hs : shadow (n-1) G ⊆ star (n-1) C := by
    intro A hA
    obtain ⟨B,hB,hba⟩ := (mem_shadow _ _).mp hA
    exact mem_filter.mpr ⟨mem_univ _,(hg B hB).trans hba⟩
  obtain ⟨P⟩ := gr_nonempty (ha.trans_le han.le)
  have hq := field_gt_one K
  have hn : n-1+1 = n := by omega
  have hsh := ratio_le_shadow G ha (show a ≤ n-1 by omega) (by omega)
  rw [ratio_card (shadow (n-1) G) (by omega) P, hyperplanes_ambient_card P.val hn, P.property] at hsh
  have hc : ((shadow (n-1) G).card : ℝ) ≤ qnum q (n-finrank K C) := by
    rw [← hyperplanes_ambient_card C hn]
    exact_mod_cast card_le_card hs
  have hp := qnum_pos hq (show 0 < n-1 by omega)
  have he : min (ratio G) 1 ≤ 1 / q^(finrank K C - 1) := by
    refine hsh.trans ((div_le_div_of_nonneg_right hc hp.le).trans ?_)
    rw [div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
    have hdim := Submodule.finrank_le C
    have hh : n-1 = finrank K C-1 + (n-finrank K C) := by omega
    nth_rw 1 [hh]
    rw [qnum_add hq]
    exact le_add_of_nonneg_left (qnum_pos hq (by omega)).le
  exact (min_le_iff.mp he).resolve_right
    (not_le.mpr ((div_lt_one (by positivity)).mpr (one_lt_pow₀ hq (by omega))))

private lemma deficient (H : Critical F S) (hn : n = S.card) :
    ∃ J ⊆ S, n < finrank K (J.inf (common F) : Submodule K V) + J.card ∧
      ∀ I ⊂ J, finrank K (I.inf (common F) : Submodule K V) + I.card ≤ n := by
  let D := S.powerset.filter (fun J => n < finrank K (J.inf (common F) : Submodule K V) + J.card)
  have hD : D.Nonempty := by
    by_contra h
    obtain ⟨f,hf,he⟩ := cut_transversal F S ⊤ (by
      intro I hi
      rw [top_inf_eq, finrank_top]
      exact le_of_not_gt (fun hy => h ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hi,hy⟩⟩))
    rw [finrank_top] at he
    exact H.cross f hf (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨J,hJ,hm⟩ := exists_min_image D Finset.card hD
  obtain ⟨hs,hd⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hs
  refine ⟨J,hsub,hd,?_⟩
  intro I hi
  by_contra! he
  exact (card_lt_card hi).not_ge (hm I (mem_filter.mpr
    ⟨mem_powerset.mpr (hi.1.trans hsub),he⟩))

private lemma complement_prod (H : Critical F S) (hJ : J ⊆ S) (hne : J.Nonempty)
    (hmin : ∀ I ⊂ J, finrank K (I.inf (common F) : Submodule K V) + I.card ≤ n) :
    ∏ i ∈ S \ J, ratio (F i) ≤ qnum q (n-J.card+1) := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨f,hf,he⟩ := cut_transversal F (J.erase i) ⊤ (by
    intro I hI
    rw [top_inf_eq, finrank_top]
    exact hmin I (Finset.ssubset_of_subset_of_ssubset hI (erase_ssubset hi)))
  rw [top_inf_eq, finrank_top, card_erase_of_mem hi] at he
  have hh : CrossIn F (S \ J) ((J.erase i).inf f) := by
    obtain ⟨A,hA⟩ := H.ne (hJ hi)
    intro g hg
    let u := fun l => if l ∈ J then if l = i then A.val else f l else g l
    have hu : ChoiceOn F S u := by
      intro l hl
      by_cases h : l ∈ J
      · by_cases heq : l = i
        · subst l
          exact ⟨A,hA,by simp [u,hi]⟩
        simpa [u,h,heq] using hf l (mem_erase.mpr ⟨heq,h⟩)
      simpa [u,h] using hg l (mem_sdiff.mpr ⟨hl,h⟩)
    have hl : S.inf u ≤ (J.erase i).inf f ⊓ (S \ J).inf g := by
      apply le_inf
      · apply Finset.le_inf
        intro l hl
        obtain ⟨hl',hlJ⟩ := mem_erase.mp hl
        simpa [u,hlJ,hl'] using Finset.inf_le (f := u) (hJ hlJ)
      · apply Finset.le_inf
        intro l hl
        obtain ⟨hlS,hlJ⟩ := mem_sdiff.mp hl
        simpa [u,hlJ] using Finset.inf_le (f := u) hlS
    intro h
    exact H.cross u hu (bot_unique (inf_le_right.trans (hl.trans h.le)))
  apply le_trans (telescope hh (fun l hl => H.rank _ (mem_sdiff.mp hl).1)
    (fun _ hl => H.ne (mem_sdiff.mp hl).1))
  exact qnum_mono (field_gt_one K) (by omega)

private lemma power_estimate {e j : ℕ} {r : ℝ} (hr : 2 ≤ r) (he : 1 ≤ e) (hj : 2 ≤ j) :
    qnum r (e+1) * (1 / r^e)^j < 1 := by
  have hr' : 1 < r := by linarith
  have hp : 0 < r := by linarith
  rw [div_pow, one_pow, ← pow_mul, ← mul_div_assoc, mul_one, div_lt_one (by positivity)]
  have hnum : qnum r (e+1) < r^(e+1) := by
    rw [qnum, div_lt_iff₀ (by linarith)]
    nlinarith only [mul_nonneg (show 0 ≤ r^(e+1) by positivity) (show 0 ≤ r-2 by linarith)]
  exact hnum.trans_le (pow_le_pow_right₀ hr'.le (by nlinarith))

/-- The boundary `n = r`, including mixed ranks. -/
theorem Critical.line (H : Critical F S) (hn : n = S.card) : Full F S := by
  obtain ⟨J,hJ,hdef,hm⟩ := deficient H hn
  let D := J.inf (common F)
  change n < finrank K D + J.card at hdef
  have contains (i) (hi : i ∈ J) (A) (ha : A ∈ F i) : D ≤ A.val :=
    (Finset.inf_le (f := common F) hi).trans (Finset.inf_le ha)
  by_cases he : J = S
  · obtain ⟨P,hp⟩ := Rigid.below D (show 1 ≤ finrank K D by rw [he] at hdef; omega)
    exact H.fill P (fun i hi A ha => hp.trans (contains i (he.symm ▸ hi) A ha))
  have hj := card_lt_card (show J ⊂ S from ⟨hJ, fun h => he (Subset.antisymm hJ h)⟩)
  have hne : J.Nonempty := card_pos.mp (by have := D.finrank_le; omega)
  have hj' : 2 ≤ J.card := by
    obtain ⟨i,hi⟩ := hne
    obtain ⟨A,ha⟩ := H.ne (hJ hi)
    have hd := Submodule.finrank_mono (contains i hi A ha)
    rw [A.property] at hd
    have := (H.rank i (hJ hi)).2
    omega
  have hq := field_gt_one K
  have hprod : (∏ i ∈ J, ratio (F i)) ≤ (1 / q^(n-J.card))^J.card := by
    rw [← Finset.prod_const]
    apply prod_le_prod₀ (fun i _ => ratio_nonneg (F i))
    intro i hi
    obtain ⟨hki,hki'⟩ := H.rank i (hJ hi)
    refine le_trans (ratio_of_common_space (F i) hki hki' (C := D) (by omega) (contains i hi)) ?_
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq.le (by omega))
  have hcomp := complement_prod H hJ hne hm
  have ht := mul_le_mul hcomp hprod (prod_nonneg (fun i _ => ratio_nonneg (F i)))
    (qnum_pos hq (Nat.succ_pos _)).le
  rw [prod_sdiff hJ] at ht
  exact False.elim ((power_estimate (card_ge_two K) (show 1 ≤ n-J.card by omega) hj').not_ge
    (H.large.trans ht))

end FT
