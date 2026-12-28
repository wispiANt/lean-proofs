module

public import Chord.VertexRank
public import Chord.TightSetSizes
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Chord

open Finset

private theorem pair_triple_of_active_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 6) (T : Finset (Finset ι)) {w : ι → ℝ} {b : ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    (ht : ∀ {S : Finset ι}, S ∈ T → (∑ i ∈ S, w i) = b)
    (hcount : Fintype.card ι + 1 ≤ (univ.filter (fun i => w i = 0 ∨ w i = 1)).card + T.card)
    (hdir : ∀ u : ι → ℝ, (∀ i, w i = 0 ∨ w i = 1 → u i = 0) →
      (∀ S ∈ T, (∑ i ∈ S, u i) = 0) → u = 0)
    {P B : Finset ι} (hP' : P ∈ T) (hB' : B ∈ T)
    (hP₂ : P.card = 2) (hB₃ : B.card = 3) :
    Fintype.card ι = 6 ∧ b = 2 ∧ (∀ i ∈ P, w i = 1) ∧
      (∀ i ∉ P, w i = 2/3) := by
  classical
  let E := univ.filter (fun i => w i = 0 ∨ w i = 1)
  have hPt := ht hP'
  have hBt := ht hB'
  have hcard {S : Finset ι} (hS : S ∈ T) : S.card = 2 ∨ S.card = 3 := by
    by_cases he : S.card = 2
    · exact Or.inl he
    · right
      have h := ht hS
      rcases lt_or_gt_of_ne he with hs | hs
      · have hsz := mixed_tight_sizes_of_card_le_six hd hw hp S P (h.trans hPt.symm)
          (by omega)
        rcases hsz with hsz | hsz <;> omega
      · have hsz := mixed_tight_sizes_of_card_le_six hd hw hp P S (hPt.trans h.symm)
          (by omega)
        rcases hsz with hsz | hsz <;> omega
  have hdis {S R : Finset ι} (hS : S ∈ T) (hR : R ∈ T) (h₂ : S.card = 2) (h₃ : R.card = 3) :
      Disjoint S R := by
    have hh := mixed_tight_sizes_of_card_le_six hd hw hp S R ((ht hS).trans (ht hR).symm)
      (by omega)
    rcases hh with hh | hh
    · exact hh.2.2
    · omega
  have hb₂ : b ≤ 2 := by
    rw [← hPt]
    calc
      _ ≤ ∑ _i ∈ P, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hw i).2
      _ = 2 := by simp [hP₂]
  have hfrac {R : Finset ι} (hR : R ∈ T) (hR₃ : R.card = 3) {i : ι} (hi : i ∈ R) : w i < 1 := by
    apply lt_of_le_of_ne (hw i).2
    intro he
    have hpos := sum_weight_gt_one_of_card_ge_two (fun i => (hw i).1.le) hp
      (A := R.erase i) (by rw [card_erase_of_mem hi,hR₃]; decide)
    have hs := sum_erase_add (f := w) _ hi
    rw [he, ht hR] at hs
    linarith only [hs,hpos,hb₂]
  obtain ⟨B', hB'', hB₃', hBB⟩ : ∃ R ∈ T, R.card = 3 ∧ R ≠ B := by
    by_contra! huniq
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < B.card by omega)
    let u (a : ι) : ℝ := (if a = i then 1 else 0)-(if a = j then 1 else 0)
    have hz := hdir u ?_ ?_
    · have hi := congrFun hz i
      simpa [u, hij] using hi
    · intro a ha
      have hai : a ≠ i := by
        intro h
        subst a
        rcases ha with ha | ha
        · exact (hw i).1.ne' ha
        · exact (hfrac hB' hB₃ hi).ne ha
      have haj : a ≠ j := by
        intro h
        subst a
        rcases ha with ha | ha
        · exact (hw j).1.ne' ha
        · exact (hfrac hB' hB₃ hj).ne ha
      simp [u, hai, haj]
    · intro R hR'
      rcases hcard hR' with hR₂ | hR₃
      · have hdj := hdis hR' hB' hR₂ hB₃
        have hni : i ∉ R := fun h => disjoint_left.mp hdj h hi
        have hnj : j ∉ R := fun h => disjoint_left.mp hdj h hj
        simp [u, sum_sub_distrib, hni, hnj]
      · have he := huniq R hR' hR₃
        subst R
        simp [u, sum_sub_distrib, hi, hj]
  let U := B ∪ B'
  have hPU : Disjoint P U :=
    disjoint_union_right.mpr ⟨hdis hP' hB' hP₂ hB₃, hdis hP' hB'' hP₂ hB₃'⟩
  have hUgt : 3 < U.card := by
    have hsub : B ⊆ U := subset_union_left
    by_contra! hm
    have hEq : B = U := eq_of_subset_of_card_le hsub (by omega)
    have hsub' : B' ⊆ U := subset_union_right
    have hEq' : B' = U := eq_of_subset_of_card_le hsub' (by omega)
    exact hBB (hEq'.trans hEq.symm)
  have hPcard := (P ∪ U).card_le_univ
  rw [card_union_of_disjoint hPU] at hPcard
  have hd₆ : Fintype.card ι = 6 := by omega
  have hU₄ : U.card = 4 := by omega
  have hall : P ∪ U = univ := (card_eq_iff_eq_univ (P ∪ U)).mp (by
    rw [card_union_of_disjoint hPU,hP₂,hU₄,hd₆])
  have hsubP {R : Finset ι} (hR : R ∈ T) (h₂ : R.card = 2) : R ⊆ P := by
    have hRU : Disjoint R U :=
      disjoint_union_right.mpr ⟨hdis hR hB' h₂ hB₃, hdis hR hB'' h₂ hB₃'⟩
    intro i hi
    have h := mem_union.mp (show i ∈ P ∪ U by rw [hall]; exact mem_univ i)
    exact h.resolve_right (fun hu => disjoint_left.mp hRU hi hu)
  have hsubU {R : Finset ι} (hR : R ∈ T) (h₃ : R.card = 3) : R ⊆ U := by
    have hPR := hdis hP' hR hP₂ h₃
    intro i hi
    have h := mem_union.mp (show i ∈ P ∪ U by rw [hall]; exact mem_univ i)
    exact h.resolve_left (fun hp => disjoint_left.mp hPR hp hi)
  have hE : E ⊆ P := by
    intro i hi
    have hU : i ∈ P ∪ U := by rw [hall]; exact mem_univ i
    apply (mem_union.mp hU).resolve_right
    intro hu
    have hlt : w i < 1 := by
      rcases mem_union.mp hu with h | h
      · exact hfrac hB' hB₃ h
      · exact hfrac hB'' hB₃' h
    rcases (mem_filter.mp hi).2 with h | h
    · exact (hw i).1.ne' h
    · exact hlt.ne h
  have hT : T ⊆ insert P (U.powersetCard 3) := by
    intro R hR
    rcases hcard hR with h₂ | h₃
    · have he : R = P := eq_of_subset_of_card_le (hsubP hR h₂) (by omega)
      simp [he]
    · exact mem_insert_of_mem (mem_powersetCard.mpr ⟨hsubU hR h₃,h₃⟩)
  have hT₅ : (insert P (U.powersetCard 3)).card = 5 := by
    have hnot : P ∉ U.powersetCard 3 := fun h => by
      have he := (mem_powersetCard.mp h).2
      omega
    rw [card_insert_of_notMem hnot, card_powersetCard,hU₄]
    decide
  change Fintype.card ι + 1 ≤ E.card+T.card at hcount
  have he₂ : E.card ≤ 2 := (card_le_card hE).trans_eq hP₂
  have ht₅ := (card_le_card hT).trans_eq hT₅
  have heEq : E = P := eq_of_subset_of_card_le hE (by omega)
  have htEq : T = insert P (U.powersetCard 3) := eq_of_subset_of_card_le hT (by omega)
  have hunit (i : ι) (hi : i ∈ P) : w i = 1 := by
    have h : i ∈ E := heEq.symm ▸ hi
    exact ((mem_filter.mp h).2).resolve_left (hw i).1.ne'
  have hb : b = 2 := by
    rw [← hPt, sum_congr rfl (fun i hi => hunit i hi)]
    simp [hP₂]
  have hErase (i : ι) (hi : i ∈ U) : (∑ j ∈ U.erase i, w j) = b := by
    apply ht
    rw [htEq]
    apply mem_insert_of_mem
    exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hi,hU₄]⟩
  refine ⟨hd₆,hb,hunit,fun i hi => ?_⟩
  have hiU : i ∈ U := (mem_union.mp (show i ∈ P ∪ U by rw [hall]; exact mem_univ i)).resolve_left hi
  have hsame (j : ι) (hj : j ∈ U) : w j = w i := by
    have he₁ := sum_erase_add (f := w) _ hiU
    have he₂ := sum_erase_add (f := w) _ hj
    rw [hErase i hiU] at he₁
    rw [hErase j hj] at he₂
    linarith only [he₁,he₂]
  have hh := hErase i hiU
  rw [sum_congr rfl (fun j hj => hsame j (mem_of_mem_erase hj)), sum_const, nsmul_eq_mul,
    card_erase_of_mem hiU, hU₄,hb] at hh
  norm_num at hh
  linarith only [hh]

theorem quotaVertex_pair_triple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 6) {accepted : Finset (Finset ι)}
    {w : ι → ℝ} {b : ℝ} (hx : (w,b) ∈ (quotaPolytope accepted).extremePoints ℝ)
    (hw₀ : ∀ i, 0 < w i) (hb₀ : 0 < b) (hb₁ : b < (Fintype.card ι : ℝ))
    (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    {P B : Finset ι} (hP : P ∈ accepted) (hB : B ∈ accepted)
    (hP₂ : P.card = 2) (hB₃ : B.card = 3)
    (hPt : (∑ i ∈ P, w i) = b) (hBt : (∑ i ∈ B, w i) = b) :
    Fintype.card ι = 6 ∧ b = 2 ∧ (∀ i ∈ P, w i = 1) ∧
      (∀ i ∉ P, w i = 2/3) := by
  let T := accepted.filter (fun A => (∑ i ∈ A, w i) = b)
  apply pair_triple_of_active_rank hd T (fun i => ⟨hw₀ i, (hx.1.1 i).2⟩) hp
    (fun h => (mem_filter.mp h).2) (quotaVertex_active_card accepted hx hb₀ hb₁)
    _ (mem_filter.mpr ⟨hP,hPt⟩) (mem_filter.mpr ⟨hB,hBt⟩) hP₂ hB₃
  intro u huz ht
  by_contra hne
  have hnon : (u,(0 : ℝ)) ≠ 0 := fun he => hne (congrArg Prod.fst he)
  exact (not_extreme_of_active_direction accepted hx.1 huz (fun _ => rfl)
    (fun A hA hEq => ht A (mem_filter.mpr ⟨hA,hEq⟩)) hnon) hx

theorem quotaVertex_complemented_pair_triple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 6) {accepted : Finset (Finset ι)}
    {w : ι → ℝ} {b : ℝ} (hx : (w,b) ∈ (quotaPolytope accepted).extremePoints ℝ)
    (hw₀ : ∀ i, 0 < w i) (hb₀ : 0 < b) (hb₁ : b < (Fintype.card ι : ℝ))
    (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    {A B : Finset ι} (hA : A ∈ accepted) (hB : B ∈ accepted)
    (hA₃ : A.card = 3) (hB₄ : B.card = 4)
    (hAt : (∑ i ∈ A, w i) = b) (hBt : (∑ i ∈ B, w i) = b) :
    Fintype.card ι = 6 ∧ b = 8/3 ∧ (∀ i ∈ Bᶜ, w i = 1) ∧
      (∀ i ∈ B, w i = 2/3) := by
  classical
  have hUnion := (A ∪ B).card_le_univ
  have hmix := mixed_tight_sizes_of_card_le_six hd (fun i => ⟨hw₀ i,(hx.1.1 i).2⟩)
    hp A B (hAt.trans hBt.symm) (by omega)
  have hAB₁ : (A ∩ B).card = 1 := by rcases hmix with h | h <;> omega
  have hUC := card_union_add_card_inter A B
  have hd₆ : Fintype.card ι = 6 := by omega
  let T := accepted.filter (fun S => (∑ i ∈ S, w i) = b)
  let C := T.image (fun A => Aᶜ)
  let b' := (∑ i, w i)-b
  have hCA : Aᶜ ∈ C := mem_image.mpr ⟨A, mem_filter.mpr ⟨hA,hAt⟩, rfl⟩
  have hCB : Bᶜ ∈ C := mem_image.mpr ⟨B, mem_filter.mpr ⟨hB,hBt⟩, rfl⟩
  have hTC : C.card = T.card := card_image_of_injective T compl_injective
  have hcount := quotaVertex_active_card accepted hx hb₀ hb₁
  change Fintype.card ι + 1 ≤
    (univ.filter (fun i => w i = 0 ∨ w i = 1)).card+T.card at hcount
  have hsum {R : Finset ι} (hR : R ∈ C) : (∑ i ∈ R, w i) = b' := by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hR
    have hSeq := (mem_filter.mp hS).2
    have h := sum_add_sum_compl S w
    dsimp [b']
    linarith only [hSeq,h]
  have hdir (u : ι → ℝ) (hbox : ∀ i, w i = 0 ∨ w i = 1 → u i = 0)
      (hu : ∀ S ∈ C, (∑ i ∈ S, u i) = 0) : u = 0 := by
    by_contra hne
    let v := ∑ i, u i
    have hv : (u,v) ≠ 0 := fun he => hne (congrArg Prod.fst he)
    have ht (S : Finset ι) (hS : S ∈ accepted) (hSeq : (∑ i ∈ S, w i) = b) :
        (∑ i ∈ S, u i) = v := by
      have hC : Sᶜ ∈ C := mem_image.mpr ⟨S, mem_filter.mpr ⟨hS,hSeq⟩, rfl⟩
      have hs := sum_add_sum_compl S u
      rw [hu _ hC, add_zero] at hs
      exact hs
    exact (not_extreme_of_active_direction accepted hx.1 hbox
      (fun h => False.elim (h.elim hb₀.ne' hb₁.ne)) ht hv) hx
  obtain ⟨_,hb',hunit,hfrac⟩ := pair_triple_of_active_rank hd C
    (fun i => ⟨hw₀ i,(hx.1.1 i).2⟩) hp hsum (hTC.symm ▸ hcount) hdir hCB hCA
    (by rw [card_compl, hd₆, hB₄]) (by rw [card_compl, hd₆, hA₃])
  have hfrac' (i : ι) (hi : i ∈ B) : w i = 2/3 :=
    hfrac i (fun h => (mem_compl.mp h) hi)
  have hb : b = 8/3 := by
    rw [← hBt, sum_congr rfl hfrac', sum_const, nsmul_eq_mul, hB₄]
    norm_num
  exact ⟨hd₆,hb,hunit,hfrac'⟩

theorem quotaVertex_classification_of_card_le_six {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 6) {accepted : Finset (Finset ι)}
    {w : ι → ℝ} {b : ℝ} (hx : (w,b) ∈ (quotaPolytope accepted).extremePoints ℝ)
    (hw₀ : ∀ i, 0 < w i) (hb₀ : 0 < b) (hb₁ : b < (Fintype.card ι : ℝ))
    (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    (htight : ∃ A ∈ accepted, (∑ i ∈ A, w i) = b) :
    ((∀ i, w i = 1) ∧ ∃ K : ℕ, b = K) ∨
      (Fintype.card ι = 6 ∧ (b = 2 ∨ b = 8/3) ∧
        ∃ P : Finset ι, P.card = 2 ∧ (∀ i ∈ P, w i = 1) ∧ (∀ i ∉ P, w i = 2/3)) := by
  have hw (i : ι) : 0 < w i ∧ w i ≤ 1 := ⟨hw₀ i, (hx.1.1 i).2⟩
  obtain ⟨A,hA,hAt⟩ := htight
  by_cases hcommon : ∀ B ∈ accepted, (∑ i ∈ B, w i) = b → B.card = A.card
  · left
    have he (i : ι) : w i = 1 := by
      apply le_antisymm (hw i).2
      by_contra! hn
      exact (not_extreme_of_common_tight_cardinality accepted hx.1 hw₀ hb₁
        (fun h => False.elim (hb₀.ne' h)) hcommon ⟨i,hn⟩) hx
    refine ⟨he, A.card, ?_⟩
    rw [← hAt, sum_congr rfl (fun i _ => he i), sum_const, nsmul_eq_mul, mul_one]
  · right
    push_neg at hcommon
    obtain ⟨B,hB,hBt,hne⟩ := hcommon
    have haux (U W : Finset ι) (hU : U ∈ accepted) (hW : W ∈ accepted)
        (hUt : (∑ i ∈ U, w i) = b) (hWt : (∑ i ∈ W, w i) = b) (hsize : U.card < W.card) :
        Fintype.card ι = 6 ∧ (b = 2 ∨ b = 8/3) ∧
          ∃ P : Finset ι, P.card = 2 ∧ (∀ i ∈ P, w i = 1) ∧ (∀ i ∉ P, w i = 2/3) := by
      rcases mixed_tight_sizes_of_card_le_six hd hw hp U W (hUt.trans hWt.symm) hsize
        with ⟨hU₂,hW₃,_⟩ | ⟨hU₃,hW₄,_⟩
      · obtain ⟨hd₆,hz,hunit,hfrac⟩ :=
          quotaVertex_pair_triple hd hx hw₀ hb₀ hb₁ hp hU hW hU₂ hW₃ hUt hWt
        exact ⟨hd₆,Or.inl hz,U,hU₂,hunit,hfrac⟩
      · obtain ⟨hd₆,hz,hunit,hfrac⟩ :=
          quotaVertex_complemented_pair_triple hd hx hw₀ hb₀ hb₁ hp hU hW hU₃ hW₄ hUt hWt
        exact ⟨hd₆,Or.inr hz,Wᶜ,by rw [card_compl,hd₆,hW₄],hunit,
          fun i hi => hfrac i (by simpa only [mem_compl,not_not] using hi)⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact haux B A hB hA hBt hAt h
    · exact haux A B hA hB hAt hBt h

end Chord
