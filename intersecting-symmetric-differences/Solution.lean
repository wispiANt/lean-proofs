module

/- Adapted from google-deepmind/formal-papers-2026, arxiv/2606.20043,
   commit 704d409a167f1834d9c4b31e8c03bba27373ed83 (Apache-2.0).
   Selected definitions and results have been regrouped and the targets strengthened.
   The upstream formalization adapts Lihua Feng, Zejun Huang, Qifan Wang and
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   https://arxiv.org/abs/2606.20043v2, copyright 2026 the authors, CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/). The translation of statements
   and proofs was AI-generated. No endorsement or warranty is implied.
-/

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Tauto
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

namespace Papers.arxiv_2606_20043

open Finset
open scoped FinsetFamily
/-! ### Core Set-Family Operations -/

/-- The full star `𝒮_x = {F ∈ ([n] choose k) : x ∈ F}` centered at `x` on a finite ground type. -/
def fullStar {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (x : α) : Finset (Finset α) :=
  ((Finset.univ : Finset α).powersetCard k).filter (fun F ↦ x ∈ F)

/-- Unfolding identity for `fullStar`. -/
theorem fullStar_def {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (x : α) :
    fullStar k x = ((Finset.univ : Finset α).powersetCard k).filter (fun F ↦ x ∈ F) := by
  rfl

/-- Membership characterization for `fullStar`. -/
@[simp]
theorem mem_fullStar {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {x : α} {F : Finset α} :
    F ∈ fullStar k x ↔ #F = k ∧ x ∈ F := by
  simp [fullStar]

/-- The family of symmetric differences `𝒮𝒟(ℱ) = {F △ G : F, G ∈ ℱ}`. -/
def symmDiffSet {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  (ℱ ×ˢ ℱ).image (fun p ↦ symmDiff p.1 p.2)

/-- Unfolding identity for `symmDiffSet`. -/
theorem symmDiffSet_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    symmDiffSet ℱ = (ℱ ×ˢ ℱ).image (fun p ↦ symmDiff p.1 p.2) := by
  rfl

/-- Membership characterization for `symmDiffSet`. -/
@[simp]
theorem mem_symmDiffSet {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {D : Finset α} :
    D ∈ symmDiffSet ℱ ↔ ∃ F ∈ ℱ, ∃ G ∈ ℱ, symmDiff F G = D := by
  simp only [symmDiffSet, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨F, G, ⟨hF, hG⟩, h⟩ ↦ ⟨F, hF, G, hG, h⟩,
    fun ⟨F, hF, G, hG, h⟩ ↦ ⟨F, G, ⟨hF, hG⟩, h⟩⟩

/-- Monotonicity of `symmDiffSet`. -/
theorem symmDiffSet_mono {α : Type*} [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    symmDiffSet ℱ ⊆ symmDiffSet 𝒢 := by
  intro D hD
  rcases mem_symmDiffSet.mp hD with ⟨F, hF, G, hG, rfl⟩
  exact mem_symmDiffSet.mpr ⟨F, h hF, G, h hG, rfl⟩

/-- The `i`-th level slice `𝒢^(i) = {G ∈ 𝒢 : |G| = i}`. -/
def levelSlice {α : Type*} (𝒢 : Finset (Finset α)) (i : ℕ) : Finset (Finset α) :=
  𝒢.filter (fun G ↦ #G = i)

/-- Unfolding identity for `levelSlice`. -/
theorem levelSlice_def {α : Type*} (𝒢 : Finset (Finset α)) (i : ℕ) :
    levelSlice 𝒢 i = 𝒢.filter (fun G ↦ #G = i) := by
  rfl

/-- Membership characterization for `levelSlice`. -/
@[simp]
theorem mem_levelSlice {α : Type*} {𝒢 : Finset (Finset α)} {i : ℕ} {G : Finset α} :
    G ∈ levelSlice 𝒢 i ↔ G ∈ 𝒢 ∧ #G = i := by
  simp [levelSlice]

/-- Every level slice is `i`-uniform. -/
theorem sized_levelSlice {α : Type*} (𝒢 : Finset (Finset α)) (i : ℕ) :
    (levelSlice 𝒢 i : Set (Finset α)).Sized i := by
  intro G hG
  exact (mem_levelSlice.mp hG).2

/-! ### Full Star Symmetric-Difference Cardinality -/

/-- Exact symmetric-difference cardinality of a full star: for `1 ≤ k` and `2 * k - 1 ≤ |α|`,
`|𝒮𝒟(𝒮_x)| = ∑_{l=0}^{k-1} (|α| - 1).choose (2 * l)`. -/
theorem card_symmDiffSet_fullStar {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k - 1 ≤ Fintype.card α) (x : α) :
    #(symmDiffSet (fullStar k x)) = ∑ l ∈ range k, (Fintype.card α - 1).choose (2 * l) := by
  set U : Finset α := Finset.univ.erase x
  have hUcard : #U = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ x), card_univ]
  have hEq : symmDiffSet (fullStar k x) =
      (range k).biUnion (fun l ↦ U.powersetCard (2 * l)) := by
    ext D
    simp only [mem_symmDiffSet, mem_fullStar, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨F, ⟨hFc, hxF⟩, G, ⟨hGc, hxG⟩, rfl⟩
      have hSub : symmDiff F G ⊆ U := by
        intro a ha
        refine mem_erase.mpr ⟨?_, mem_univ a⟩
        rintro rfl
        rw [mem_symmDiff] at ha
        exact ha.elim (fun h ↦ h.2 hxG) (fun h ↦ h.2 hxF)
      have hInt : 1 ≤ #(F ∩ G) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxF, hxG⟩⟩
      have hIntLe : #(F ∩ G) ≤ k := (card_le_card inter_subset_left).trans_eq hFc
      have hSDcard : #(symmDiff F G) = 2 * (k - #(F ∩ G)) := by
        have h1 : #(F \ G) + #(F ∩ G) = #F := card_sdiff_add_card_inter F G
        have h2 : #(G \ F) + #(G ∩ F) = #G := card_sdiff_add_card_inter G F
        rw [inter_comm] at h2
        rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
        omega
      exact ⟨k - #(F ∩ G), by omega, hSub, hSDcard⟩
    · rintro ⟨l, hlk, hDU, hDcard⟩
      obtain ⟨D₁, hD₁D, hD₁card⟩ := exists_subset_card_eq (show l ≤ #D by omega)
      set D₂ : Finset α := D \ D₁
      have hD₂card : #D₂ = l := by
        rw [card_sdiff_of_subset hD₁D, hDcard, hD₁card]; omega
      have hUrem : k - 1 - l ≤ #(U \ D) := by
        rw [card_sdiff_of_subset hDU, hUcard, hDcard]; omega
      obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq hUrem
      have hxC : x ∉ C := fun hx ↦ (notMem_erase x Finset.univ) (mem_sdiff.mp (hCsub hx)).1
      have hxD₁ : x ∉ D₁ := fun hx ↦ (notMem_erase x Finset.univ) (hDU (hD₁D hx))
      have hxD₂ : x ∉ D₂ := fun hx ↦ (notMem_erase x Finset.univ) (hDU (sdiff_subset hx))
      have hD₁C : Disjoint D₁ C := Finset.disjoint_right.mpr fun a haC haD₁ ↦
        (mem_sdiff.mp (hCsub haC)).2 (hD₁D haD₁)
      have hD₂C : Disjoint D₂ C := Finset.disjoint_right.mpr fun a haC haD₂ ↦
        (mem_sdiff.mp (hCsub haC)).2 (sdiff_subset haD₂)
      set F : Finset α := insert x (C ∪ D₁)
      set G : Finset α := insert x (C ∪ D₂)
      refine ⟨F, ⟨?_, mem_insert_self x _⟩, G, ⟨?_, mem_insert_self x _⟩, ?_⟩
      · rw [card_insert_of_notMem (by simp [hxC, hxD₁]), card_union_of_disjoint hD₁C.symm,
          hCcard, hD₁card]
        omega
      · rw [card_insert_of_notMem (by simp [hxC, hxD₂]), card_union_of_disjoint hD₂C.symm,
          hCcard, hD₂card]
        omega
      · ext a
        simp only [F, G, D₂, mem_symmDiff, mem_insert, mem_union, mem_sdiff]
        by_cases haD₁ : a ∈ D₁
        · have haD : a ∈ D := hD₁D haD₁
          have hax : a ≠ x := fun h ↦ hxD₁ (h ▸ haD₁)
          have haC : a ∉ C := Finset.disjoint_left.mp hD₁C haD₁
          simp [haD₁, haD, hax, haC]
        · by_cases haD : a ∈ D
          · have hax : a ≠ x := fun h ↦ (notMem_erase x Finset.univ) (hDU (h ▸ haD))
            have haC : a ∉ C := fun h ↦ (mem_sdiff.mp (hCsub h)).2 haD
            simp [haD₁, haD, hax, haC]
          · simp only [haD₁, haD, false_and, or_false]
            tauto
  rw [hEq, card_biUnion]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [card_powersetCard, hUcard]
  · intro l₁ _ l₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    have h1 := (mem_powersetCard.mp hD₁).2
    have h2 := (mem_powersetCard.mp hD₂).2
    exact hne (by omega)

theorem card_symmDiff_of_intersecting {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hInt : (ℱ : Set (Finset α)).Intersecting) {D : Finset α} (hD : D ∈ symmDiffSet ℱ) :
    ∃ i < k, #D = 2 * i := by
  rcases mem_symmDiffSet.mp hD with ⟨F, hF, G, hG, rfl⟩
  have hne : (F ∩ G).Nonempty := Finset.not_disjoint_iff.mp (hInt hF hG) |>.elim fun x ⟨hxF, hxG⟩ ↦
    ⟨x, mem_inter.mpr ⟨hxF, hxG⟩⟩
  have hIntPos : 1 ≤ #(F ∩ G) := card_pos.mpr hne
  have hIntLe : #(F ∩ G) ≤ k := (card_le_card inter_subset_left).trans_eq (hℱ hF)
  have h1 : #(F \ G) + #(F ∩ G) = #F := card_sdiff_add_card_inter F G
  have h2 : #(G \ F) + #(G ∩ F) = #G := card_sdiff_add_card_inter G F
  rw [inter_comm] at h2
  have hFc := hℱ hF
  have hGc := hℱ hG
  have hSD : #(symmDiff F G) = 2 * (k - #(F ∩ G)) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  exact ⟨k - #(F ∩ G), by omega, hSD⟩

/-- Decomposition of `|𝒮𝒟(ℱ)|` into even level slices `0, 2, …, 2k - 2`. -/
theorem card_symmDiffSet_eq_sum_even_slices {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hInt : (ℱ : Set (Finset α)).Intersecting) :
    #(symmDiffSet ℱ) = ∑ i ∈ range k, #(levelSlice (symmDiffSet ℱ) (2 * i)) := by
  have hEq : symmDiffSet ℱ = (range k).biUnion (fun i ↦ levelSlice (symmDiffSet ℱ) (2 * i)) := by
    ext D
    simp only [mem_biUnion, mem_range, mem_levelSlice]
    constructor
    · intro hD
      obtain ⟨i, hik, hDi⟩ := card_symmDiff_of_intersecting hℱ hInt hD
      exact ⟨i, hik, hD, hDi⟩
    · rintro ⟨_, _, hD, _⟩
      exact hD
  conv_lhs => rw [hEq]
  rw [card_biUnion]
  intro i₁ _ i₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro D hD₁ hD₂
  have h1 := (mem_levelSlice.mp hD₁).2
  have h2 := (mem_levelSlice.mp hD₂).2
  exact hne (by omega)

/-- Trivial upper bound `|𝒢^(i)| ≤ |α|.choose i`. -/
theorem card_levelSlice_le_choose {α : Type*} [Fintype α]
    (𝒢 : Finset (Finset α)) (i : ℕ) :
    #(levelSlice 𝒢 i) ≤ (Fintype.card α).choose i := by
  have hSub : levelSlice 𝒢 i ⊆ (Finset.univ : Finset α).powersetCard i := by
    intro G hG
    exact mem_powersetCard.mpr ⟨subset_univ G, (mem_levelSlice.mp hG).2⟩
  exact (card_le_card hSub).trans_eq (by rw [card_powersetCard, card_univ])

end Papers.arxiv_2606_20043

open Finset
namespace FKK

lemma step {N i c : ℕ} (h : c * (i+1) ≤ N-i) :
    c * N.choose i ≤ N.choose (i+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [Nat.choose_succ_right_eq, mul_comm c, mul_assoc]
  exact Nat.mul_le_mul_left _ h

lemma lower {n k : ℕ} (h : 10*k ≤ n) :
    15 * (∑ i ∈ range k, n.choose (2*i)) ≤ n.choose (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := step (N := n) (i := 2*k) (c := 4) (by omega)
    have b := step (N := n) (i := 2*k+1) (c := 4) (by omega)
    rw [sum_range_succ, show 2*(k+1) = 2*k+1+1 by omega]
    specialize ih (by omega)
    omega

lemma odd_sum {N k : ℕ} (h : 8*k ≤ N) :
    2 * (∑ i ∈ range k, N.choose (2*i+1)) ≤ N.choose (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := step (N := N) (i := 2*k) (c := 3) (by omega)
    have b := step (N := N) (i := 2*k+1) (c := 3) (by omega)
    rw [sum_range_succ, show 2*(k+1) = 2*k+1+1 by omega]
    specialize ih (by omega)
    omega

lemma delete_one {n r : ℕ} (h : 5*r ≤ n) :
    4 * n.choose r ≤ 5 * (n-1).choose r := by
  cases r with
  | zero => simp
  | succ r =>
    have a := step (N := n-1) (i := r) (c := 4) (by omega)
    have b := Nat.choose_succ_succ' (n-1) r
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at b
    omega

lemma ratio {N r : ℕ} (h : 4*r ≤ N) (hr : 0 < r) :
    4 * (N-1).choose (r-1) ≤ N.choose r := by
  apply Nat.le_of_mul_le_mul_right _ hr
  have e := Nat.add_one_mul_choose_eq (N-1) (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hr] at e
  rw [← e, mul_comm 4, mul_assoc, mul_comm N]
  exact Nat.mul_le_mul_left _ h
end FKK

open Finset Finset.Colex
open scoped FinsetFamily
namespace FKK
variable {n r : ℕ} {A B : Finset (Finset (Fin n))}

lemma trim (h : IsInitSeg A r) {m : ℕ} (hm : m ≤ #A) :
    ∃ C ⊆ A, #C = m ∧ IsInitSeg C r := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases e : m = #A
    · exact ⟨A,Subset.rfl,e.symm,h⟩
    obtain ⟨a,ha,top⟩ := exists_max_image A toColex (card_pos.mp (by omega))
    have g : IsInitSeg (A.erase a) r := by
      refine ⟨fun s hs => h.1 (mem_erase.mp hs).2, ?_⟩
      intro s t hs ht
      have u := (mem_erase.mp hs).2
      refine mem_erase.mpr ⟨?_, h.2 u ht⟩
      rintro rfl
      exact (not_lt_of_ge (top s u)) ht.1
    obtain ⟨C,c,p,q⟩ := ih _ (erase_ssubset ha) g (by rw [card_erase_of_mem ha]; omega)
    exact ⟨C,c.trans (erase_subset _ _),p,q⟩

lemma segment (t : ℕ) (ht : t ≤ n) {m : ℕ} (hm : m ≤ t.choose r) :
    ∃ (V : Finset (Fin n)) (C : Finset (Finset (Fin n))),
      #V = t ∧ C ⊆ V.powersetCard r ∧ #C = m ∧ IsInitSeg C r := by
  let V := attachFin (range t) (by intro a ha; exact (mem_range.mp ha).trans_le ht)
  have v : #V = t := by rw [card_attachFin, card_range]
  have g : IsInitSeg (V.powersetCard r) r := by
    refine ⟨Set.sized_powersetCard _ _, ?_⟩
    intro S T hs h
    refine mem_powersetCard.mpr ⟨fun z hz => ?_, h.2⟩
    rw [mem_attachFin, mem_range]
    have l : toColex (image Fin.val T) < toColex (image Fin.val S) := by
      rw [toColex_image_lt_toColex_image Fin.val_strictMono]
      exact h.1
    apply Colex.forall_lt_mono l.le _ z.val (mem_image.mpr ⟨z,hz,rfl⟩)
    simp_rw [mem_image]
    rintro _ ⟨a,ha,rfl⟩
    simpa [V] using (mem_powersetCard.mp hs).1 ha
  obtain ⟨C,c,p,q⟩ := trim g (m := m) (by rwa [card_powersetCard,v])
  exact ⟨V,C,v,c,p,q⟩

lemma dual_size (V : Finset (Fin n)) (s : ∀ X ∈ A, X ⊆ V) :
    #(A.image (fun X => V \ X)) = #A := by
  apply card_image_of_injOn
  intro X a Y b e
  simpa only [Finset.sdiff_sdiff_eq_self (s X a), Finset.sdiff_sdiff_eq_self (s Y b)]
    using congrArg (fun Z => V \ Z) e

/-- On t-1 points count r-subsets of each compressed (t-r)-set.
The reverse degree counts complements of size r-1. -/
lemma incidence {V : Finset (Fin n)} {t : ℕ} (v : #V = t-1)
    (hr : 0 < r) (ht : 5*r ≤ t) (s : A ⊆ V.powersetCard (t-r)) :
    4 * #A ≤ #(∂^[t-r-r] A) := by
  classical
  let S := ∂^[t-r-r] A
  have count : #A * (t-r).choose r ≤ #S * (t-r-1).choose (r-1) := by
    apply card_mul_le_card_mul (fun X Y => Y ⊆ X)
    · intro X hx
      have c := (mem_powersetCard.mp (s hx)).2
      rw [← c, ← card_powersetCard]
      apply card_le_card
      intro Y hy
      obtain ⟨u,w⟩ := mem_powersetCard.mp hy
      exact mem_filter.mpr ⟨mem_shadow_iterate_iff_exists_mem_card_add.mpr
        ⟨X,hx,u,by omega⟩,u⟩
    · intro Y hy
      obtain ⟨Z,hz,u,w⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hy
      obtain ⟨sub,c⟩ := mem_powersetCard.mp (s hz)
      let L := A.filter (fun X => Y ⊆ X)
      have l : ∀ X ∈ L, X ⊆ V := fun X hx => (mem_powersetCard.mp (s (mem_filter.mp hx).1)).1
      change #L ≤ _
      rw [← dual_size V l, show t-r-1 = #(V \ Y) by
        rw [card_sdiff_of_subset (u.trans sub)]; omega, ← card_powersetCard]
      apply card_le_card
      intro W hw
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hw
      obtain ⟨a,b⟩ := mem_filter.mp hx
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (Subset.refl _) b, ?_⟩
      rw [card_sdiff_of_subset (l X hx), (mem_powersetCard.mp (s a)).2,v]
      omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show r-1 ≤ t-r-1 by omega))
  rw [mul_comm 4, mul_assoc]
  exact (Nat.mul_le_mul_left _ (ratio (by omega : 4*r ≤ t-r) hr)).trans count

/-- Cross-intersection on an arbitrary subset of Fin n. -/
lemma cross {U : Finset (Fin n)} (hr : 0 < r) (ht : 5*r ≤ #U)
    (a : A ⊆ U.powersetCard r) (b : B ⊆ U.powersetCard r)
    (big : (#U).choose r ≤ 4 * #A)
    (meet : ∀ X ∈ A, ∀ Y ∈ B, ¬ Disjoint X Y) :
    4 * #B + #A ≤ (#U).choose r := by
  let C := B.image (fun X => U \ X)
  have eq : #C = #B := dual_size U fun X hx => (mem_powersetCard.mp (b hx)).1
  have sz : (C : Set (Finset (Fin n))).Sized (#U-r) := by
    intro Z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨u,w⟩ := mem_powersetCard.mp (b hx)
    rw [card_sdiff_of_subset u,w]
  have bound : #(∂^[#U-r-r] C) + #A ≤ (#U).choose r := by
    rw [← card_powersetCard, ← card_sdiff_add_card_eq_card a]
    apply Nat.add_le_add_right
    apply card_le_card
    intro Y hy
    obtain ⟨Z,hz,u,w⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hy
    have c := sz hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨u.trans sdiff_subset,by omega⟩,fun p =>
      meet Y p X hx (disjoint_left.mpr fun _ i => (mem_sdiff.mp (u i)).2)⟩
  have hn : #U-1 ≤ n := by have h := card_le_univ U; simp at h; omega
  have small : #C ≤ (#U-1).choose (#U-r) := by
    by_contra! h
    have kk := kruskal_katona_lovasz_form (i := #U-r-r) (Nat.sub_le _ _)
      (by omega : #U-r ≤ #U-1) hn sz h.le
    rw [Nat.sub_sub_self (by omega : r ≤ #U-r)] at kk
    have := delete_one ht
    have pos := Nat.choose_pos (by omega : r ≤ #U)
    omega
  obtain ⟨V,L,v,s,e,g⟩ := segment _ hn small
  have p := incidence v hr ht s
  rw [e,eq] at p
  have z := p.trans (iterated_kk (k := #U-r-r) sz e.le g)
  omega
end FKK

open Finset Papers.arxiv_2606_20043
namespace FKK
variable {n k : ℕ} {F : Finset (Finset (Fin n))} {D E : Finset (Fin n)} {x y : Fin n}

/-- The ground outside a difference that both witnesses use. -/
lemma core_card (sz : (F : Set (Finset (Fin n))).Sized k) {A B : Finset (Fin n)}
    (a : A ∈ F) (b : B ∈ F) :
    #(symmDiff A B) + 2 * #(A ∩ B) = 2 * k := by
  have h := card_sdiff_add_card_inter A B
  have g := card_sdiff_add_card_inter B A
  rw [inter_comm] at g
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have := sz a
  have := sz b
  omega

def Color (F : Finset (Finset (Fin n))) (D : Finset (Fin n)) (x : Fin n) : Prop :=
  x ∉ D ∧ (∃ A ∈ F, A ⊆ insert x D) ∧
    ∀ y ≠ x, ∃ A ∈ F, A ⊆ insert x D ∧ y ∉ A

lemma color_exists (sz : (F : Set (Finset (Fin n))).Sized (k+1))
    (h : D ∈ levelSlice (symmDiffSet F) (2*k)) : ∃ x, Color F D x := by
  obtain ⟨hd, hc⟩ := mem_levelSlice.mp h
  obtain ⟨A,a,B,b,rfl⟩ := mem_symmDiffSet.mp hd
  have := core_card sz a b
  obtain ⟨x,hx⟩ := card_eq_one.mp (show #(A ∩ B) = 1 by omega)
  have hx' : ∀ z, z ∈ A ∧ z ∈ B ↔ z = x := by
    intro z
    rw [← mem_inter, hx, mem_singleton]
  have sub : A ∪ B ⊆ insert x (symmDiff A B) := by
    intro z hz
    rw [mem_insert, mem_symmDiff, ← hx']
    rw [mem_union] at hz
    tauto
  have ha := subset_trans subset_union_left sub
  have hb := subset_trans subset_union_right sub
  refine ⟨x, ?_, ⟨A,a,ha⟩, fun y hy => ?_⟩
  · have h := (hx' x).mpr rfl
    simp [mem_symmDiff, h.1, h.2]
  by_cases h : y ∈ A
  · exact ⟨B,b,hb,fun g => hy ((hx' y).mp ⟨h,g⟩)⟩
  exact ⟨A,a,ha,h⟩

lemma compatible (hit : (F : Set (Finset (Fin n))).Intersecting) (a : Color F D x)
    (b : Color F E y) (d : Disjoint D E) : x = y := by
  by_contra ne
  obtain ⟨A,u,s,p⟩ := a.2.2 y (Ne.symm ne)
  obtain ⟨B,v,t,q⟩ := b.2.2 x ne
  obtain ⟨z,i,j⟩ := not_disjoint_iff.mp (hit u v)
  rcases mem_insert.mp (s i) with rfl|i'
  · exact q j
  rcases mem_insert.mp (t j) with rfl|j'
  · exact p i
  exact disjoint_left.mp d i' j'

lemma misses (hit : (F : Set (Finset (Fin n))).Intersecting) (a : Color F D x)
    {U : Finset (Fin n)} (u : U ∈ F) (p : x ∉ U) (d : Disjoint D U) : False := by
  obtain ⟨A,v,s⟩ := a.2.1
  obtain ⟨z,i,j⟩ := not_disjoint_iff.mp (hit v u)
  rcases mem_insert.mp (s i) with rfl|i'
  · exact p j
  exact disjoint_left.mp d i' j

lemma witness_union (sz : (F : Set (Finset (Fin n))).Sized k) {i : ℕ}
    (h : D ∈ levelSlice (symmDiffSet F) (2*i)) (p : x ∈ D) :
    ∃ W : Finset (Fin n), D ⊆ W ∧ #W = k+i ∧ ∃ U ∈ F, x ∉ U ∧ U ⊆ W := by
  obtain ⟨hd,hc⟩ := mem_levelSlice.mp h
  obtain ⟨A,a,B,b,rfl⟩ := mem_symmDiffSet.mp hd
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_symmDiff] at hz
    rw [mem_union]
    tauto
  · have := core_card sz a b
    have h' := card_union_add_card_inter A B
    rw [sz a, sz b] at h'
    omega
  · rcases mem_symmDiff.mp p with h|h
    · exact ⟨B,b,h.2,subset_union_right⟩
    · exact ⟨A,a,h.2,subset_union_left⟩
end FKK

open Finset Papers.arxiv_2606_20043
namespace FKK
variable {n k r : ℕ} {F T : Finset (Finset (Fin n))}

lemma split (c : Finset (Fin n) → Fin n) {m : ℕ}
    (small : ∀ x, 4 * #(T.filter fun D => c D = x) < m)
    (S : Finset (Fin n)) (large : m ≤ 4 * #(T.filter fun D => c D ∈ S)) :
    ∃ P : Finset (Fin n), m ≤ 4 * #(T.filter fun D => c D ∈ P) ∧
      2 * #(T.filter fun D => c D ∈ P) < m := by
  induction S using Finset.induction_on with
  | empty =>
    simp at large
    have := small (c ∅)
    omega
  | @insert x S hx ih =>
    by_cases h : m ≤ 4 * #(T.filter fun D => c D ∈ S)
    · exact ih h
    refine ⟨insert x S,large,?_⟩
    have u : (T.filter fun D => c D ∈ insert x S) ⊆
        (T.filter fun D => c D = x) ∪ (T.filter fun D => c D ∈ S) := by
      intro D hd
      simp only [mem_filter, mem_insert, mem_union] at *
      tauto
    have := (card_le_card u).trans (card_union_le _ _)
    specialize small x
    omega

lemma majority (hr : 0 < r) (hn : 5*r ≤ n)
    (sub : T ⊆ univ.powersetCard r) (dense : 11 * n.choose r ≤ 15 * #T)
    (c : Finset (Fin n) → Fin n)
    (ok : ∀ D ∈ T, ∀ E ∈ T, Disjoint D E → c D = c E) :
    ∃ x, n.choose r ≤ 4 * #(T.filter fun D => c D = x) := by
  by_contra! small
  obtain ⟨P,p,q⟩ := split c small univ (by simp; omega)
  have a := cross (U := univ) hr (by simpa using hn)
    ((filter_subset (fun D => c D ∈ P) T).trans sub)
    ((filter_subset (fun D => c D ∉ P) T).trans sub) (by simpa using p)
    (by
      intro D hd E he d
      obtain ⟨u,v⟩ := mem_filter.mp hd
      obtain ⟨w,z⟩ := mem_filter.mp he
      exact z ((ok D u E w d) ▸ v))
  rw [card_univ, Fintype.card_fin] at a
  have e := T.card_filter_add_card_filter_not (fun D => c D ∈ P)
  omega

lemma dense_top (hn : 10*(k+1) ≤ n)
    (sz : (F : Set (Finset (Fin n))).Sized (k+1))
    (hit : (F : Set (Finset (Fin n))).Intersecting)
    (big : (∑ i ∈ range (k+1), (n-1).choose (2*i)) ≤ #(symmDiffSet F)) :
    11 * n.choose (2*k) ≤ 15 * #(levelSlice (symmDiffSet F) (2*k)) := by
  rw [card_symmDiffSet_eq_sum_even_slices sz hit, sum_range_succ, sum_range_succ] at big
  have a : (∑ i ∈ range k, #(levelSlice (symmDiffSet F) (2*i))) ≤
      ∑ i ∈ range k, n.choose (2*i) := by
    apply sum_le_sum
    intro i _
    simpa using card_levelSlice_le_choose (symmDiffSet F) (2*i)
  have b := lower (by omega : 10*k ≤ n)
  have d := delete_one (by omega : 5*(2*k) ≤ n)
  omega

lemma dominant (hk : 0 < k) (hn : 10*(k+1) ≤ n)
    (sz : (F : Set (Finset (Fin n))).Sized (k+1))
    (hit : (F : Set (Finset (Fin n))).Intersecting)
    (big : (∑ i ∈ range (k+1), (n-1).choose (2*i)) ≤ #(symmDiffSet F)) :
    ∃ (x : Fin n) (H : Finset (Finset (Fin n))),
      n.choose (2*k) ≤ 4 * #H ∧ H ⊆ levelSlice (symmDiffSet F) (2*k) ∧
      (∀ D ∈ H, Color F D x) ∧
      ∀ D ∈ H, ∀ E ∈ levelSlice (symmDiffSet F) (2*k), E ∉ H → ¬Disjoint D E := by
  classical
  let T := levelSlice (symmDiffSet F) (2*k)
  have ex : ∀ D, ∃ x : Fin n, D ∈ T → Color F D x := by
    intro D
    by_cases h : D ∈ T
    · obtain ⟨x,hx⟩ := color_exists sz h
      exact ⟨x,fun _ => hx⟩
    exact ⟨⟨0,by omega⟩,fun p => (h p).elim⟩
  choose c hc using ex
  have ok : ∀ D ∈ T, ∀ E ∈ T, Disjoint D E → c D = c E :=
    fun D d E e => compatible hit (hc D d) (hc E e)
  obtain ⟨x,p⟩ := majority (by omega : 0 < 2*k) (by omega : 5*(2*k) ≤ n)
    (fun D d => mem_powersetCard.mpr ⟨subset_univ _,(mem_levelSlice.mp d).2⟩)
    (dense_top hn sz hit big) c ok
  refine ⟨x,_,p,filter_subset _ _,?_,?_⟩
  · intro D d
    obtain ⟨u,rfl⟩ := mem_filter.mp d
    exact hc D u
  · intro D d E e w h
    obtain ⟨u,v⟩ := mem_filter.mp d
    exact w (mem_filter.mpr ⟨e,(ok D u E e h).symm.trans v⟩)
end FKK

open Finset Papers.arxiv_2606_20043
namespace FKK
variable {n k : ℕ} {F H : Finset (Finset (Fin n))} {x : Fin n}

lemma off_card (x : Fin n) : #((univ : Finset (Fin n)).erase x) = n-1 := by
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

lemma off {D : Finset (Fin n)} (p : x ∉ D) : D ⊆ univ.erase x := by
  intro z hz
  exact mem_erase.mpr ⟨fun e => p (e ▸ hz),mem_univ _⟩

/-- For one missing set E, erase x from all differences disjoint from E.
The possible remainders lie on odd levels. -/
lemma reverse_degree (sz : (F : Set (Finset (Fin n))).Sized (k+1))
    (hit : (F : Set (Finset (Fin n))).Intersecting)
    {E : Finset (Fin n)} (e : E ∈ (univ.erase x).powersetCard (2*k)) :
    #(((symmDiffSet F).filter fun D => x ∈ D).filter fun D => Disjoint D E) ≤
      ∑ i ∈ range k, (n-1-2*k).choose (2*i+1) := by
  let L := ((symmDiffSet F).filter fun D => x ∈ D).filter fun D => Disjoint D E
  let V := univ.erase x \ E
  obtain ⟨u,w⟩ := mem_powersetCard.mp e
  have v : #V = n-1-2*k := by rw [card_sdiff_of_subset u,off_card,w]
  have p : ∀ D ∈ L, x ∈ D := fun D h => (mem_filter.mp (mem_filter.mp h).1).2
  have eq : #(L.image fun D => D.erase x) = #L := by
    apply card_image_of_injOn
    intro A a B b h
    simpa only [insert_erase (p A a), insert_erase (p B b)] using congrArg (insert x) h
  have s : (L.image fun D => D.erase x) ⊆
      (range k).biUnion (fun i => V.powersetCard (2*i+1)) := by
    intro Y hy
    obtain ⟨D,d,rfl⟩ := mem_image.mp hy
    obtain ⟨a,b⟩ := mem_filter.mp d
    obtain ⟨i,hi,c⟩ := card_symmDiff_of_intersecting sz hit (mem_filter.mp a).1
    have := card_pos.mpr (show D.Nonempty from ⟨x,p D d⟩)
    refine mem_biUnion.mpr ⟨i-1,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro z hz
      exact mem_sdiff.mpr ⟨off (notMem_erase x D) hz,
        disjoint_left.mp b (mem_erase.mp hz).2⟩
    · rw [card_erase_of_mem (p D d)]
      omega
  change #L ≤ _
  rw [← eq]
  refine ((card_le_card s).trans card_biUnion_le).trans_eq ?_
  simp only [card_powersetCard,v]

/-- Every difference containing x is disjoint from many missing top sets:
avoid the whole union of its witnesses, of size at most 2k+1. -/
lemma charge (hn : 10*(k+1) ≤ n)
    (sz : (F : Set (Finset (Fin n))).Sized (k+1))
    (hit : (F : Set (Finset (Fin n))).Intersecting)
    (col : ∀ D ∈ H, Color F D x) :
    2 * #((symmDiffSet F).filter fun D => x ∈ D) ≤
      #((univ.erase x).powersetCard (2*k) \ H) := by
  classical
  let L := (symmDiffSet F).filter fun D => x ∈ D
  let M := (univ.erase x).powersetCard (2*k) \ H
  let N := n-1-2*k
  have count : #L * N.choose (2*k) ≤ #M * (∑ i ∈ range k, N.choose (2*i+1)) := by
    apply card_mul_le_card_mul (fun D E => Disjoint D E)
    · intro D d
      obtain ⟨a,b⟩ := mem_filter.mp d
      obtain ⟨i,hi,c⟩ := card_symmDiff_of_intersecting sz hit a
      obtain ⟨W,w,z,U,u,p,t⟩ := witness_union sz (mem_levelSlice.mpr ⟨a,c⟩) b
      have size : N ≤ #((univ : Finset (Fin n)) \ W) := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,z]
        unfold N
        omega
      refine (Nat.choose_le_choose _ size).trans ?_
      rw [← card_powersetCard]
      apply card_le_card
      intro E e
      obtain ⟨s,q⟩ := mem_powersetCard.mp e
      have dis : Disjoint E W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (s h)).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨off (fun h => disjoint_left.mp dis h (w b)),q⟩,
        fun h => misses hit (col E h) u p (dis.mono_right t)⟩,(dis.mono_right w).symm⟩
    · intro E e
      exact reverse_degree sz hit (mem_sdiff.mp e).1
  have h := odd_sum (by unfold N; omega : 8*k ≤ N)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 2*k ≤ N by omega))
  change 2 * #L * _ ≤ #M * _
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 count).trans (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h)
end FKK

open Finset Papers.arxiv_2606_20043
namespace FKK
variable {n k : ℕ} {F : Finset (Finset (Fin n))}

lemma avoiding (sz : (F : Set (Finset (Fin n))).Sized (k+1))
    (hit : (F : Set (Finset (Fin n))).Intersecting) (x : Fin n) :
    #((symmDiffSet F).filter fun D => x ∉ D) ≤
      (∑ i ∈ range k, (n-1).choose (2*i)) +
      #((levelSlice (symmDiffSet F) (2*k)).filter fun D => x ∉ D) := by
  let B := (range k).biUnion fun i => (univ.erase x).powersetCard (2*i)
  have b : #B ≤ ∑ i ∈ range k, (n-1).choose (2*i) := by
    refine card_biUnion_le.trans_eq ?_
    simp only [card_powersetCard,off_card]
  refine le_trans ?_ (Nat.add_le_add_right b _)
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro D d
  obtain ⟨a,p⟩ := mem_filter.mp d
  obtain ⟨i,h,c⟩ := card_symmDiff_of_intersecting sz hit a
  by_cases e : i = k
  · subst i
    exact mem_union_right _ (mem_filter.mpr ⟨mem_levelSlice.mpr ⟨a,c⟩,p⟩)
  exact mem_union_left _ (mem_biUnion.mpr
    ⟨i,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨off p,c⟩⟩)

/-- Reaching the claimed bound forces membership in a star. -/
lemma center (hn : 10*(k+1) ≤ n)
    (sz : (F : Set (Finset (Fin n))).Sized (k+1))
    (hit : (F : Set (Finset (Fin n))).Intersecting)
    (big : (∑ i ∈ range (k+1), (n-1).choose (2*i)) ≤ #(symmDiffSet F)) :
    ∃ x : Fin n, F ⊆ fullStar (k+1) x := by
  by_cases hk : k = 0
  · subst k
    have ne : F.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at big
      simp [symmDiffSet] at big
    obtain ⟨A,a⟩ := ne
    obtain ⟨x,e⟩ := card_eq_one.mp (sz a)
    refine ⟨x,fun B b => mem_fullStar.mpr ⟨sz b,?_⟩⟩
    obtain ⟨z,u,v⟩ := not_disjoint_iff.mp (hit a b)
    rw [e,mem_singleton] at u
    exact u ▸ v
  obtain ⟨x,H,large,sub,col,meet⟩ := dominant (by omega) hn sz hit big
  let U := univ.erase x
  let T := (levelSlice (symmDiffSet F) (2*k)).filter fun D => x ∉ D
  have a : H ⊆ T := fun D d => mem_filter.mpr ⟨sub d,(col D d).1⟩
  have b : T ⊆ U.powersetCard (2*k) := by
    intro D d
    obtain ⟨u,p⟩ := mem_filter.mp d
    exact mem_powersetCard.mpr ⟨off p,(mem_levelSlice.mp u).2⟩
  have u : #U = n-1 := off_card x
  have c := cross (by omega : 0 < 2*k) (by omega : 5*(2*k) ≤ #U)
    (a.trans b) (show T \ H ⊆ U.powersetCard (2*k) from sdiff_subset.trans b)
    ((Nat.choose_le_choose _ (by omega : #U ≤ n)).trans large)
    (fun D d E e => meet D d E (mem_filter.mp (mem_sdiff.mp e).1).1 (mem_sdiff.mp e).2)
  rw [card_sdiff_of_subset a,u] at c
  have q := charge hn sz hit col
  change 2 * _ ≤ #(U.powersetCard (2*k) \ H) at q
  rw [card_sdiff_of_subset (a.trans b),card_powersetCard,u] at q
  have small := avoiding sz hit x
  change _ ≤ _ + #T at small
  have parts := (symmDiffSet F).card_filter_add_card_filter_not (fun D => x ∈ D)
  rw [sum_range_succ] at big
  have full : U.powersetCard (2*k) = H := by
    symm
    apply eq_of_subset_of_card_le (a.trans b)
    rw [card_powersetCard,u]
    omega
  refine ⟨x, fun A h => mem_fullStar.mpr ⟨sz h,?_⟩⟩
  by_contra p
  have w : 2*k ≤ #(U \ A) := by
    rw [card_sdiff_of_subset (off p),u,sz h]
    omega
  obtain ⟨D,d,z⟩ := exists_subset_card_eq w
  have y : D ∈ H := by
    rw [← full]
    exact mem_powersetCard.mpr ⟨d.trans sdiff_subset,z⟩
  exact misses hit (col D y) h p (disjoint_left.mpr fun _ i => (mem_sdiff.mp (d i)).2)
end FKK

open Finset
namespace Papers.arxiv_2606_20043

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- The sharp bound including n = 10k and rank zero. -/
theorem fkk_bound (sz : (F : Set (Finset (Fin n))).Sized k)
    (hit : (F : Set (Finset (Fin n))).Intersecting) (hn : 10*k ≤ n) :
    #(symmDiffSet F) ≤ ∑ i ∈ range k, (n-1).choose (2*i) := by
  cases k with
  | zero => rw [card_symmDiffSet_eq_sum_even_slices sz hit]; simp
  | succ k =>
    by_contra! h
    obtain ⟨x,s⟩ := FKK.center hn sz hit h.le
    have e := card_symmDiffSet_fullStar (Nat.succ_pos k)
      (by rw [Fintype.card_fin]; omega : 2*(k+1)-1 ≤ Fintype.card (Fin n)) x
    rw [Fintype.card_fin] at e
    exact h.not_ge ((card_le_card (symmDiffSet_mono s)).trans_eq e)

/-- A subfamily of a star can attain equality without being the whole star. -/
theorem fkk_equality_iff (hk : 1 ≤ k) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hit : (F : Set (Finset (Fin n))).Intersecting) (hn : 10*k ≤ n) :
    #(symmDiffSet F) = (∑ i ∈ range k, (n-1).choose (2*i)) ↔
      ∃ x : Fin n, F ⊆ fullStar k x ∧ symmDiffSet F = symmDiffSet (fullStar k x) := by
  have star (x : Fin n) : #(symmDiffSet (fullStar k x)) =
      ∑ i ∈ range k, (n-1).choose (2*i) := by
    simpa using card_symmDiffSet_fullStar hk (by rw [Fintype.card_fin]; omega) x
  constructor
  · intro h
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨x,s⟩ := FKK.center hn sz hit h.ge
      exact ⟨x,s,eq_of_subset_of_card_le (symmDiffSet_mono s) (by rw [star,h])⟩
  · rintro ⟨x,_,e⟩
    rw [e,star]

end Papers.arxiv_2606_20043
