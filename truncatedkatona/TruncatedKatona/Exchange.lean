module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section

open Finset
namespace Exchange

variable {α : Type*} [DecidableEq α]

/-- A failed Hall test gives an intersecting saving I whose entire neighborhood
can be discarded at a cost strictly smaller than I. -/
private theorem hallStep (D : Finset (Finset α)) :
    (∃ σ : Equiv.Perm ↥D, ∀ X : ↥D, Disjoint X.val (σ X).val) ∨
    ∃ I C : Finset (Finset α), I ⊆ D ∧ C.card < I.card ∧
      ∀ X ∈ I, ∀ Y ∈ D, Disjoint X Y → Y ∈ C ∧ Y ∉ I := by
  let t : ↥D → Finset (Finset α) := fun X => D.filter (Disjoint X.val)
  by_cases h : ∀ a : Finset ↥D, a.card ≤ (a.biUnion t).card
  · obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp h
    let g : ↥D → ↥D := fun X => ⟨f X, (mem_filter.mp (ht X)).1⟩
    have hg : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
    exact .inl ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),
      fun X => (mem_filter.mp (ht X)).2⟩
  right
  push Not at h
  obtain ⟨a, ha⟩ := h
  let A := a.image Subtype.val
  let B := a.biUnion t
  have hA : A ⊆ D := by
    intro X hX
    obtain ⟨x, _, rfl⟩ := mem_image.mp hX
    exact x.property
  have hAB : B.card < A.card := by
    unfold A
    rw [card_image_of_injective _ Subtype.val_injective]
    exact ha
  have neighbor (X Y : Finset α) (hx : X ∈ A) (hy : Y ∈ D)
      (hd : Disjoint X Y) : Y ∈ B := by
    obtain ⟨x, hxa, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨x, hxa, mem_filter.mpr ⟨hy, hd⟩⟩
  refine ⟨A \ B, B \ A, sdiff_subset.trans hA, ?_, ?_⟩
  · have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h₂
    omega
  intro X hX Y hY hd
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hX
  have hy := neighbor X Y hx hY hd
  exact ⟨mem_sdiff.mpr ⟨hy, fun h => hn (neighbor Y X h (hA hx) hd.symm)⟩,
    fun h => (mem_sdiff.mp h).2 hy⟩

/-- Peel off Hall obstructions until the disjointness relation supports a
permutation. Intersections include each saved member with itself. -/
theorem hallReduction (D : Finset (Finset α)) :
    ∃ S R : Finset (Finset α), S ⊆ D ∧ R ⊆ D ∧ Disjoint S R ∧
      (∀ X ∈ S, ∀ Y ∈ S ∪ R, ¬ Disjoint X Y) ∧
      D.card ≤ 2 * S.card + R.card ∧
      ∃ σ : Equiv.Perm ↥R, ∀ X : ↥R, Disjoint X.val (σ X).val := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases hallStep D with h | ⟨I,C,hI,hc,hn⟩
    · exact ⟨∅, D, by simp, by simp, by simp, by simp, by simp, h⟩
    let E := D \ (I ∪ C)
    have hE : E ⊆ D := sdiff_subset
    have hsize : E.card + I.card ≤ D.card := by
      have hle : E ⊆ D \ I := by
        intro x hx
        obtain ⟨hx, hy⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hx, fun hi => hy (mem_union_left _ hi)⟩
      have ha := card_le_card hle
      rw [card_sdiff_of_subset hI] at ha
      have := card_le_card hI
      omega
    obtain ⟨S,R,hS,hR,hsr,hs,hw,hm⟩ :=
      ih E (Finset.ssubset_iff_subset_ne.mpr ⟨hE, by intro e; have := congrArg card e; omega⟩)
    have di : Disjoint I E := disjoint_left.mpr fun _ hi he =>
      (mem_sdiff.mp he).2 (mem_union_left _ hi)
    have safe (X Y : Finset α) (hx : X ∈ I) (hy : Y ∈ E) : ¬ Disjoint X Y :=
      fun hd => (mem_sdiff.mp hy).2 (mem_union_right _ (hn X hx Y (hE hy) hd).1)
    refine ⟨I ∪ S,R,union_subset hI (hS.trans hE),hR.trans hE,
      disjoint_union_left.mpr ⟨di.mono_right hR,hsr⟩,?_,?_,hm⟩
    · intro X hx Y hy
      rw [union_assoc] at hy
      have hse := union_subset hS hR
      rcases mem_union.mp hx with hi | hj <;> rcases mem_union.mp hy with hk | hl
      · exact fun hd => (hn X hi Y (hI hk) hd).2 hk
      · exact safe X Y hi (hse hl)
      · exact fun hd => safe Y X hk (hS hj) hd.symm
      · exact hs X hj Y hl
    · rw [card_union_of_disjoint (di.mono_right hS)]
      have ha : D ⊆ E ∪ (I ∪ C) := by
        intro x hx
        by_cases hh : x ∈ I ∪ C
        · exact mem_union_right _ hh
        exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hh⟩)
      have hb := (card_le_card ha).trans (card_union_le E (I ∪ C))
      have hd := card_union_le I C
      omega

end Exchange

namespace Exchange
open Finset

variable {α : Type*} [DecidableEq α]

def Meets (H : Finset (Finset α)) : Prop :=
  ∀ X ∈ H, ∀ Y ∈ H, ¬ Disjoint X Y

/-- Maximize directly inside W. Each absent nonempty set has a disjoint witness. -/
private theorem extend (W J : Finset (Finset α)) (hj : J ⊆ W) (hm : Meets J) :
    ∃ H : Finset (Finset α), J ⊆ H ∧ H ⊆ W ∧ Meets H ∧
      ∀ X ∈ W, X ∉ H → X ≠ ∅ → ∃ Y ∈ H, Disjoint X Y := by
  classical
  let B := W.powerset.filter fun H => J ⊆ H ∧ Meets H
  have hB : J ∈ B := mem_filter.mpr ⟨mem_powerset.mpr hj, Subset.rfl, hm⟩
  obtain ⟨H,hH,hmax⟩ := B.exists_max_image card ⟨J,hB⟩
  obtain ⟨hw, hjh, hh⟩ := mem_filter.mp hH
  refine ⟨H,hjh,mem_powerset.mp hw,hh,?_⟩
  intro X hx hn hne
  by_contra! no
  have hi : insert X H ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hw)),
      hjh.trans (subset_insert _ _), ?_⟩
    intro A ha C hc
    rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hc with rfl|hc
    · exact fun hd => hne ((disjoint_self_iff_empty _).mp hd)
    · exact no _ hc
    · exact fun hd => no _ ha₁ hd.symm
    · exact hh _ ha₁ _ hc
  have hl := hmax _ hi
  rw [card_insert_of_notMem hn] at hl
  omega

variable [Fintype α] [Nonempty α]

/-- All complete complementary pairs contribute at least half their size. -/
theorem traceExtension (W D J : Finset (Finset α)) (hd : D ⊆ W)
    (hc : ∀ X ∈ W \ D, Xᶜ ∈ W \ D) (hj : J ⊆ D) (hm : Meets J) :
    ∃ H : Finset (Finset α), J ⊆ H ∧ H ⊆ W ∧ Meets H ∧
      W.card + 2 * J.card ≤ 2 * H.card + D.card := by
  obtain ⟨H,hjh,hw,hh,he⟩ := extend W J (hj.trans hd) hm
  refine ⟨H,hjh,hw,hh,?_⟩
  let P := W \ D
  have cover (X : Finset α) (hx : X ∈ P) (hn : X ∉ H) : Xᶜ ∈ H := by
    by_contra hn'
    have hfull (A : Finset α) (ha : A ∈ W) (hna : A ∉ H) : A ≠ univ := by
      rintro rfl
      obtain ⟨Y, hy, hdj⟩ := he _ ha hna univ_nonempty.ne_empty
      exact hh Y hy Y hy (hdj.mono_left (subset_univ Y))
    have hwx := (mem_sdiff.mp hx).1
    have hwc := (mem_sdiff.mp (hc X hx)).1
    obtain ⟨A,ha,da⟩ := he X hwx hn (by
      intro e
      apply hfull _ hwc hn'
      simp [e])
    obtain ⟨B,hb,db⟩ := he _ hwc hn' (by
      intro e
      apply hfull _ hwx hn
      simpa using congrArg (fun Z : Finset α => Zᶜ) e)
    exact hh A ha B hb (db.mono_left (subset_compl_iff_disjoint_left.mpr da))
  have hle : (P \ H).card ≤ (H \ J).card := by
    have hs : (P \ H).image (fun X => Xᶜ) ⊆ H \ J := by
      intro Z hz
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨cover X hx hn, fun hjx => (mem_sdiff.mp (hc X hx)).2 (hj hjx)⟩
    have hl := card_le_card hs
    rwa [card_image_of_injective _ (show Function.Injective (fun X : Finset α => Xᶜ)
      from fun _ _ e => by simpa using congrArg (fun Z : Finset α => Zᶜ) e)] at hl
  have hi : P ∩ H ⊆ H \ J := by
    intro X hx
    obtain ⟨hp,hhx⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hhx, fun j => (mem_sdiff.mp hp).2 (hj j)⟩
  have ha := card_le_card hi
  have hb := card_sdiff_add_card_inter P H
  have hp : P.card + D.card = W.card := card_sdiff_add_card_eq_card hd
  have heq := card_sdiff_add_card_eq_card hjh
  omega

end Exchange

namespace Exchange
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]

private theorem star (R : Finset (Finset α)) :
    ∃ a : α, (∑ X ∈ R, X.card) ≤ Fintype.card α * (R.filter (a ∈ ·)).card := by
  let f (a : α) := (R.filter (a ∈ ·)).card
  obtain ⟨a,_,ha⟩ := univ.exists_max_image f univ_nonempty
  refine ⟨a,?_⟩
  calc
    _ = ∑ X ∈ R, ∑ b : α, if b ∈ X then 1 else 0 := by
      simp
    _ = ∑ b : α, f b := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter]
      simp [f]
    _ ≤ ∑ _b : α, f a := sum_le_sum ha
    _ = _ := by simp [f]

/-- A disjoint permutation on R and a large intersecting trace on W.
The deficit is expressed using integer first moments, including when R is empty. -/
theorem matchingTrace (W D : Finset (Finset α)) (hd : D ⊆ W)
    (hc : ∀ X ∈ W \ D, Xᶜ ∈ W \ D) :
    ∃ R H : Finset (Finset α), R ⊆ D ∧ H ⊆ W ∧ Meets H ∧
      (∃ σ : Equiv.Perm ↥R, ∀ X : ↥R, Disjoint X.val (σ X).val) ∧
      Fintype.card α * W.card + 2 * (∑ X ∈ R, X.card) ≤
        2 * Fintype.card α * H.card + Fintype.card α * R.card := by
  obtain ⟨S,R,hs,hr,hsr,hm,hsize,hperm⟩ := hallReduction D
  obtain ⟨a,ha⟩ := star R
  let K := R.filter (a ∈ ·)
  have hk : K ⊆ R := filter_subset _ _
  have hj : Meets (S ∪ K) := by
    intro X hx Y hy
    have hsub : S ∪ K ⊆ S ∪ R := union_subset_union (Subset.refl _) hk
    rcases mem_union.mp hx with xs|xk
    · exact hm X xs Y (hsub hy)
    rcases mem_union.mp hy with ys|yk
    · exact fun e => hm Y ys X (mem_union_right _ (hk xk)) e.symm
    exact fun e => disjoint_left.mp e (mem_filter.mp xk).2 (mem_filter.mp yk).2
  obtain ⟨H,_,hw,hh,hb⟩ := traceExtension W D _ hd hc (union_subset hs (hk.trans hr)) hj
  refine ⟨R,H,hr,hw,hh,hperm,?_⟩
  rw [card_union_of_disjoint (hsr.mono_right hk)] at hb
  change (∑ X ∈ R, X.card) ≤ Fintype.card α * K.card at ha
  have h : W.card + 2 * K.card ≤ 2 * H.card + R.card := by omega
  have hl := Nat.mul_le_mul_left (Fintype.card α) h
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc _ 2, Nat.mul_comm _ 2,
    ← Nat.mul_assoc _ 2, Nat.mul_comm (Fintype.card α) 2] at hl
  exact le_trans (Nat.add_le_add_left (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 ha) _) hl

end Exchange

namespace Exchange
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- All sets lying above a member and below the complement of another member. -/
def intervals (W : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter fun Z => ∃ X ∈ W, ∃ Y ∈ W, X ⊆ Z ∧ Z ⊆ Yᶜ

theorem mem_intervals {W : Finset (Finset α)} {Z : Finset α} :
    Z ∈ intervals W ↔ ∃ X ∈ W, ∃ Y ∈ W, X ⊆ Z ∧ Z ⊆ Yᶜ :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- Intervals through the cutoff are in W, and longer intervals contribute
their complements to W. -/
theorem intervalsBound (W : Finset (Finset α)) (L : ℕ)
    (hl : Fintype.card α ≤ 2 * L)
    (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ Z : Finset α, X ⊆ Z → Z ⊆ Yᶜ → Z.card ≤ L → Z ∈ W) :
    (intervals W).card ≤ 2 * W.card := by
  have h : intervals W ⊆ W ∪ W.image (fun X => Xᶜ) := by
    intro Z hz
    obtain ⟨X,hx,Y,hy,hxz,hzy⟩ := mem_intervals.mp hz
    by_cases hsmall : Z.card ≤ L
    · exact mem_union_left _ (hc X hx Y hy Z hxz hzy hsmall)
    have hlarge : Zᶜ.card ≤ L := by rw [card_compl]; omega
    have hsub : Y ⊆ Zᶜ := subset_compl_iff_disjoint_left.mpr
      (subset_compl_iff_disjoint_right.mp hzy)
    have hm := hc Y hy X hx Zᶜ hsub (compl_le_compl hxz) hlarge
    exact mem_union_right _ (mem_image.mpr ⟨Zᶜ,hm,compl_compl _⟩)
  rw [Nat.two_mul]
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Remove the unpaired short sets, using a strict cutoff so that equality
is included in the complete pairs. -/
theorem paired (W : Finset (Finset α)) (L : ℕ)
    (hr : ∀ X ∈ W, X.card ≤ L)
    (hp : ∀ X ∈ W, ∃ Y ∈ W, Disjoint X Y)
    (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ Z : Finset α, X ⊆ Z → Z ⊆ Yᶜ → Z.card ≤ L → Z ∈ W) :
    let D := W.filter fun X => X.card + L < Fintype.card α
    ∀ X ∈ W \ D, Xᶜ ∈ W \ D := by
  intro D X hx
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hx
  obtain ⟨Y,hy,hd⟩ := hp X hw
  have hlo : ¬ (X.card + L < Fintype.card α) := fun h => hn (mem_filter.mpr ⟨hw,h⟩)
  have hcl : Xᶜ.card ≤ L := by rw [card_compl]; omega
  have hm := hc Y hy X hw Xᶜ (subset_compl_iff_disjoint_left.mpr hd) (Subset.refl _) hcl
  refine mem_sdiff.mpr ⟨hm, ?_⟩
  intro h
  have hlt := (mem_filter.mp h).2
  have hle := hr X hw
  rw [card_compl] at hlt
  omega

theorem tailReduction [Nonempty α] (W : Finset (Finset α)) (L : ℕ)
    (hl : Fintype.card α ≤ 2 * L)
    (hr : ∀ X ∈ W, X.card ≤ L)
    (hp : ∀ X ∈ W, ∃ Y ∈ W, Disjoint X Y)
    (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ Z : Finset α, X ⊆ Z → Z ⊆ Yᶜ → Z.card ≤ L → Z ∈ W) :
    (intervals W).card ≤ 2 * W.card ∧
    ∃ R H : Finset (Finset α), R ⊆ W ∧ (∀ X ∈ R, X.card + L < Fintype.card α) ∧
      H ⊆ W ∧ Meets H ∧
      (∃ σ : Equiv.Perm ↥R, ∀ X : ↥R, Disjoint X.val (σ X).val) ∧
      Fintype.card α * W.card + 2 * (∑ X ∈ R, X.card) ≤
        2 * Fintype.card α * H.card + Fintype.card α * R.card := by
  let D := W.filter fun X => X.card + L < Fintype.card α
  have hd : D ⊆ W := filter_subset _ _
  obtain ⟨R,H,hrd,h⟩ := matchingTrace W D hd (paired W L hr hp hc)
  exact ⟨intervalsBound W L hl hc, R,H,hrd.trans hd,fun _ hx => (mem_filter.mp (hrd hx)).2,h⟩

end Exchange
