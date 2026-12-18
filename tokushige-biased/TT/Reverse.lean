module

public import TT.Shift
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Reverse.
 Adapted from the Apache-2.0 ThreeWise library of the Erdős–Frankl
three-family project, Shift, Exchange and Unshift, with EF.Reversal.
The equal-cardinality argument below uses the swap involution directly. -/
open Finset
namespace TT
variable {n : ℕ}
def ball (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (X ∩ C).card ≤ a

@[simp] theorem mem_ball {X C : PointSet n} {a : ℕ} :
    X ∈ ball C a ↔ (X ∩ C).card ≤ a := by simp [ball]

namespace Reverse
def Cross (u : ℕ) (F G H : Family n) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ G, ∀ Z ∈ H, (X ∪ Y ∪ Z).card ≤ u
variable {n u : ℕ} {E F G : Family n} {x y i : Fin n} {X Y Z : Finset (Fin n)}

def sw (x y : Fin n) (X : Finset (Fin n)) := X.map (Equiv.swap x y).toEmbedding

@[simp] theorem mem_sw : i ∈ sw x y X ↔ Equiv.swap x y i ∈ X := by
  rw [sw,mem_map_equiv,Equiv.symm_swap]

@[simp] theorem sw_sw (x y : Fin n) (X : Finset (Fin n)) : sw x y (sw x y X) = X := by
  ext
  simp

@[simp] theorem card_sw (x y : Fin n) (X : Finset (Fin n)) : (sw x y X).card = X.card :=
  card_map _

theorem sw_mono (x y : Fin n) (h : X ⊆ Y) : sw x y X ⊆ sw x y Y := map_subset_map.mpr h

theorem sw_fixed (h : x ∈ X ↔ y ∈ X) : sw x y X = X := by
  ext i
  by_cases hi : i = x
  · subst i; simp [h]
  by_cases hj : i = y
  · subst i; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem sw_eq (hx : x ∈ X) (hy : y ∉ X) : sw x y X = insert y (X.erase x) := by
  ext i
  by_cases hi : i = x
  · subst i; simp [hy,show x ≠ y by rintro rfl; contradiction]
  by_cases hj : i = y
  · subst i; simp [hx]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]

def move (E : Family n) (x y : Fin n) (X : Finset (Fin n)) :=
  if x ∈ X ∧ y ∉ X ∧ sw x y X ∉ E then sw x y X else X

def compress (x y : Fin n) (E : Family n) := E.image (move E x y)

theorem move_inj (x y : Fin n) (E : Family n) : Set.InjOn (move E x y) E := by
  intro A ha B hb eq
  change A ∈ E at ha
  change B ∈ E at hb
  unfold move at eq
  split_ifs at eq with h g
  · simpa using congrArg (sw x y) eq
  · exact (h.2.2 (eq.symm ▸ hb)).elim
  · rename_i hs
    exact (hs.2.2 (eq ▸ ha)).elim
  exact eq

@[simp] theorem compress_card (x y : Fin n) (E : Family n) :
    (compress x y E).card = E.card := card_image_of_injOn (move_inj x y E)

theorem compress_mem :
    X ∈ compress x y E ↔
      (X ∈ E ∨ sw x y X ∈ E) ∧ (x ∈ X → X ∈ E ∧ sw x y X ∈ E) ∧
      (y ∉ X → X ∈ E) := by
  rw [compress,mem_image]
  constructor
  · rintro ⟨A,ha,rfl⟩
    unfold move
    split
    · next h => simp [ha,h.1,h.2.1]
    · next h =>
      refine ⟨Or.inl ha,fun hx => ⟨ha,?_⟩,fun _ => ha⟩
      by_cases hy : y ∈ A
      · rwa [sw_fixed (iff_of_true hx hy)]
      exact by_contra fun hn => h ⟨hx,hy,hn⟩
  · rintro ⟨h,hx,hy⟩
    by_cases he : X ∈ E
    · exact ⟨X,he,ite_eq_right fun ht => ht.2.2 (hx ht.1).2⟩
    have hnx : x ∉ X := fun h => he (hx h).1
    have hyy : y ∈ X := by_contra fun hn => he (hy hn)
    exact ⟨sw x y X,h.resolve_left he,by simp [move,hnx,hyy,he]⟩

variable {n a b c : ℕ} {V X Y : Finset (Fin n)}

theorem disjoint_choice (h : X ⊆ V) (le : X.card+b ≤ V.card) :
    ∃ Y ∈ V.powersetCard b, Disjoint X Y := by
  obtain ⟨Y,hy,e⟩ := exists_subset_card_eq (show b ≤ (V \ X).card by
    rw [card_sdiff_of_subset h]; omega)
  obtain ⟨hy,hd⟩ := subset_sdiff.mp hy
  exact ⟨Y,mem_powersetCard.mpr ⟨hy,e⟩,hd.symm⟩

private theorem adjacent_chain (P : Finset (Fin n) → Prop)
    (adj : ∀ X ∈ V.powersetCard a, ∀ Y ∈ V.powersetCard a,
      (X ∪ Y).card ≤ a+1 → (P X ↔ P Y))
    (hx : X ∈ V.powersetCard a) (hy : Y ∈ V.powersetCard a) : P X ↔ P Y := by
  suffices ∀ m : ℕ, ∀ A ∈ V.powersetCard a, (A \ Y).card < m → (P A ↔ P Y) from
    this _ X hx (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro A ha hm
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
    obtain ⟨ht,hf⟩ := mem_powersetCard.mp hy
    by_cases heq : A ⊆ Y
    · rw [eq_of_subset_of_card_le heq (by omega)]
    obtain ⟨i,hi,hiy⟩ := Finset.not_subset.mp heq
    obtain ⟨j,hj,hja⟩ := Finset.not_subset.mp
      (show ¬Y ⊆ A from fun h => heq (eq_of_subset_of_card_le h (by omega)).symm.subset)
    let B := insert j (A.erase i)
    have hB : B ∈ V.powersetCard a := by
      apply mem_powersetCard.mpr
      refine ⟨insert_subset (ht hj) ((erase_subset i A).trans hs),?_⟩
      unfold B
      rw [card_insert_of_notMem (by simp [hja]),card_erase_of_mem hi]
      have := card_pos.mpr ⟨_,hi⟩
      omega
    have h1 : A ∪ B ⊆ insert j A := union_subset (subset_insert _ _)
      (insert_subset_insert _ (erase_subset _ _))
    have h2 : B \ Y = (A \ Y).erase i := by
      ext x
      simp only [B,mem_insert,mem_sdiff,mem_erase]
      grind
    refine (adj A ha B hB ((card_le_card h1).trans (by
      rw [card_insert_of_notMem hja,he]))).trans (ih B hB ?_)
    have h3 := card_lt_card (erase_ssubset (mem_sdiff.mpr ⟨hi,hiy⟩))
    rw [h2]
    omega

private theorem same (P Q : Finset (Fin n) → Prop)
    (agree : ∀ X ∈ V.powersetCard a, ∀ Y ∈ V.powersetCard b, Disjoint X Y → (P X ↔ Q Y))
    (h : a+b+1 ≤ V.card) (hx : X ∈ V.powersetCard a) (hy : Y ∈ V.powersetCard a) :
    P X ↔ P Y := by
  refine adjacent_chain P ?_ hx hy
  intro A ha B hb hle
  obtain ⟨Z,hz,hd⟩ := disjoint_choice (union_subset (mem_powersetCard.mp ha).1
    (mem_powersetCard.mp hb).1) (show (A ∪ B).card+b ≤ V.card by omega)
  obtain ⟨ha',hb'⟩ := disjoint_union_left.mp hd
  exact (agree _ ha _ hz ha').trans (agree _ hb _ hz hb').symm

theorem consensus (P Q R : Finset (Fin n) → Prop) (h : a+b+c ≤ V.card)
    (agree : ∀ X ∈ V.powersetCard a, ∀ Y ∈ V.powersetCard b, ∀ Z ∈ V.powersetCard c,
      Disjoint X Y → Disjoint (X ∪ Y) Z → (P X ↔ Q Y) ∧ (P X ↔ R Z)) :
    ∃ t : Prop, (∀ X ∈ V.powersetCard a, P X ↔ t) ∧
      (∀ Y ∈ V.powersetCard b, Q Y ↔ t) ∧ (∀ Z ∈ V.powersetCard c, R Z ↔ t) := by
  have pq (A) (ha : A ∈ V.powersetCard a) (B) (hb : B ∈ V.powersetCard b) (hd : Disjoint A B) :
      P A ↔ Q B := by
    obtain ⟨sa,ea⟩ := mem_powersetCard.mp ha
    obtain ⟨sb,eb⟩ := mem_powersetCard.mp hb
    obtain ⟨C,hc,d⟩ := disjoint_choice (union_subset sa sb)
      (show (A ∪ B).card+c ≤ V.card by rw [card_union_of_disjoint hd]; omega)
    exact (agree A ha B hb C hc hd d).1
  have pr (A) (ha : A ∈ V.powersetCard a) (C) (hc : C ∈ V.powersetCard c) (hd : Disjoint A C) :
      P A ↔ R C := by
    obtain ⟨sa,ea⟩ := mem_powersetCard.mp ha
    obtain ⟨sc,ec⟩ := mem_powersetCard.mp hc
    obtain ⟨B,hb,d⟩ := disjoint_choice (union_subset sa sc)
      (show (A ∪ C).card+b ≤ V.card by rw [card_union_of_disjoint hd]; omega)
    obtain ⟨d1,d2⟩ := disjoint_union_left.mp d
    exact (agree A ha B hb C hc d1 (disjoint_union_left.mpr ⟨hd,d2.symm⟩)).2
  obtain ⟨A,ha⟩ := powersetCard_nonempty.mpr (show a ≤ V.card by omega)
  have hp (X) (hx : X ∈ V.powersetCard a) : P X ↔ P A := by
    by_cases hz : c = 0
    · subst c
      exact (pr X hx ∅ (by simp) (by simp)).trans (pr A ha ∅ (by simp) (by simp)).symm
    exact same P Q pq (by omega) hx ha
  refine ⟨P A,hp,?_,?_⟩
  · intro Y hy
    obtain ⟨s,e⟩ := mem_powersetCard.mp hy
    obtain ⟨X,hx,d⟩ := disjoint_choice s (show Y.card+a ≤ V.card by omega)
    exact (pq _ hx _ hy d.symm).symm.trans (hp _ hx)
  · intro Z hz
    obtain ⟨s,e⟩ := mem_powersetCard.mp hz
    obtain ⟨X,hx,d⟩ := disjoint_choice s (show Z.card+a ≤ V.card by omega)
    exact (pr _ hx _ hz d.symm).symm.trans (hp _ hx)

variable {n a b c u : ℕ} {x y : Fin n} {E F G : Family n} {A B C D : Finset (Fin n)}

private theorem same_card (h : compress x y E = ball C a) :
    E.card = (ball C a).card := by rw [← h,compress_card]

private theorem fixed (h : compress x y E = ball C a) (hn : ¬ (x ∈ C ∧ y ∉ C)) :
    E = ball C a := by
  apply eq_of_subset_of_card_le _ (same_card h).ge
  intro X hx
  have hm : move E x y X ∈ ball C a := h ▸ mem_image_of_mem _ hx
  unfold move at hm
  split at hm
  · next he =>
    rw [mem_ball] at hm ⊢
    by_cases hxy : x ∈ C
    · have hy : y ∈ C := by tauto
      have eq : sw x y X ∩ C = sw x y (X ∩ C) := by
        rw [show sw x y (X ∩ C) = sw x y X ∩ sw x y C from map_inter _ _,
          sw_fixed (iff_of_true hxy hy)]
      rwa [eq,card_sw] at hm
    refine (card_le_card ?_).trans hm
    intro i hi
    obtain ⟨hi,hc⟩ := mem_inter.mp hi
    have hh : i ≠ x := by rintro rfl; contradiction
    exact mem_inter.mpr ⟨by
      have ne : i ≠ y := by rintro rfl; exact he.2.1 hi
      simpa [Equiv.swap_apply_of_ne_of_ne hh ne] using hi,hc⟩
  exact hm

private def choice (E : Family n) (C : Finset (Fin n)) (A : Finset (Fin n)) :=
  A ∪ Cᶜ ∈ E

private def rep (E : Family n) (C : Finset (Fin n)) (x y : Fin n) (A : Finset (Fin n)) :=
  if A ∪ Cᶜ ∈ E then A ∪ Cᶜ else sw x y (A ∪ Cᶜ)

private theorem rep_spec (h : compress x y E = ball C a) (hx : x ∈ C) (hy : y ∉ C)
    (ha : A ∈ (C.erase x).powersetCard a) :
    rep E C x y A ∈ E ∧ A ⊆ rep E C x y A ∧ Cᶜ.erase y ⊆ rep E C x y A ∧
    (choice E C A → y ∈ rep E C x y A) ∧ (¬choice E C A → x ∈ rep E C x y A) := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
  have hb : A ∪ Cᶜ ∈ compress x y E := by
    rw [h,mem_ball,show (A ∪ Cᶜ) ∩ C = A by
      ext i
      have : i ∈ A → i ∈ C := fun h => (mem_erase.mp (hs h)).2
      simp only [mem_inter,mem_compl,mem_union]
      tauto,he]
  have hh := (compress_mem.mp hb).1
  unfold rep choice
  split
  · next h0 =>
    exact ⟨h0,subset_union_left,(erase_subset _ _).trans subset_union_right,
      fun _ => mem_union.mpr (Or.inr (mem_compl.mpr hy)),fun h' => (h' h0).elim⟩
  · next h0 =>
    refine ⟨hh.resolve_left h0,?_,?_,fun h' => (h0 h').elim,fun _ => by simp [hy]⟩
    · intro i hi
      obtain ⟨hn,hc⟩ := mem_erase.mp (hs hi)
      have hn' : i ≠ y := by rintro rfl; contradiction
      simp [Equiv.swap_apply_of_ne_of_ne hn hn',hi]
    · intro i hi
      obtain ⟨hn,hc⟩ := mem_erase.mp hi
      have hn' : i ≠ x := by rintro rfl; exact mem_compl.mp hc hx
      simp [Equiv.swap_apply_of_ne_of_ne hn' hn,mem_compl.mp hc]

private theorem agree (hc : Cross u E F G) (hx : x ∈ C) (hy : y ∉ C)
    (hu : n-C.card+a+b+c = u)
    (he : compress x y E = ball C a) (hf : compress x y F = ball C b)
    (hg : compress x y G = ball C c) (ha : A ∈ (C.erase x).powersetCard a)
    (hb : B ∈ (C.erase x).powersetCard b) (hd : D ∈ (C.erase x).powersetCard c)
    (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D) :
    (choice E C A ↔ choice F C B) ∧ (choice E C A ↔ choice G C D) := by
  obtain ⟨h1,s1,f1,y1,x1⟩ := rep_spec he hx hy ha
  obtain ⟨h2,s2,_,y2,x2⟩ := rep_spec hf hx hy hb
  obtain ⟨h3,s3,_,y3,x3⟩ := rep_spec hg hx hy hd
  let T := rep E C x y A ∪ rep F C x y B ∪ rep G C x y D
  have le : T.card ≤ u := hc _ h1 _ h2 _ h3
  have no : ¬(x ∈ T ∧ y ∈ T) := by
    rintro ⟨xt,yt⟩
    have sub : A ∪ B ∪ D ⊆ C.erase x := union_subset (union_subset
      (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1) (mem_powersetCard.mp hd).1
    have dis : Disjoint Cᶜ (A ∪ B ∪ D) := disjoint_left.mpr fun _ h h' =>
      mem_compl.mp h (mem_erase.mp (sub h')).2
    have ne : x ∉ Cᶜ ∪ (A ∪ B ∪ D) := by
      intro h
      exact (mem_union.mp h).elim (fun h' => mem_compl.mp h' hx)
        (fun h' => (mem_erase.mp (sub h')).1 rfl)
    have fs : Cᶜ ⊆ T := by
      intro i hi
      by_cases e : i = y
      · exact e.symm ▸ yt
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (f1 (mem_erase.mpr ⟨e,hi⟩)))))
    have hh := card_le_card (insert_subset xt (union_subset fs
      (union_subset_union (union_subset_union s1 s2) s3)))
    rw [card_insert_of_notMem ne,card_union_of_disjoint dis,card_union_of_disjoint hd',
      card_union_of_disjoint hab,card_compl,Fintype.card_fin,(mem_powersetCard.mp ha).2,
      (mem_powersetCard.mp hb).2,(mem_powersetCard.mp hd).2] at hh
    omega
  unfold T at no
  simp only [mem_union] at no
  grind

private theorem extend_top (hx : x ∈ C) (le : a < C.card)
    (hX : A ∈ ball C a) (hn : x ∉ A) :
    ∃ B ∈ (C.erase x).powersetCard a, A ⊆ B ∪ Cᶜ := by
  have sub : A ∩ C ⊆ C.erase x := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hc⟩
  obtain ⟨B,hb,hs,he⟩ := exists_subsuperset_card_eq sub (mem_ball.mp hX)
    (by rw [card_erase_of_mem hx]; omega)
  refine ⟨B,mem_powersetCard.mpr ⟨hs,he⟩,?_⟩
  intro i hi
  by_cases h : i ∈ C
  · exact mem_union.mpr (Or.inl (hb (mem_inter.mpr ⟨hi,h⟩)))
  exact mem_union.mpr (Or.inr (mem_compl.mpr h))

private theorem recover (h : compress x y E = ball C a) (he : Downward E)
    (hx : x ∈ C) (le : a < C.card)
    (hh : ∀ A ∈ (C.erase x).powersetCard a, choice E C A) : E = ball C a := by
  symm
  apply eq_of_subset_of_card_le _ (same_card h).le
  intro X hX
  by_cases hi : x ∈ X
  · exact ((compress_mem.mp (show X ∈ compress x y E by rwa [h])).2.1 hi).1
  obtain ⟨A,hA,hs⟩ := extend_top hx le hX hi
  exact he _ (hh A hA) X hs

private theorem recover_sw (h : compress x y E = ball C a) (he : Downward E)
    (hx : x ∈ C) (hy : y ∉ C) (le : a < C.card)
    (hh : ∀ A ∈ (C.erase x).powersetCard a, ¬choice E C A) : E = ball (sw x y C) a := by
  symm
  apply eq_of_subset_of_card_le
  · intro X hX
    have hs : sw x y X ∈ ball C a := by
      have eq : sw x y X ∩ C = sw x y (X ∩ sw x y C) := by
        rw [show sw x y (X ∩ sw x y C) = sw x y X ∩ sw x y (sw x y C) from map_inter _ _,sw_sw]
      rwa [mem_ball,eq,card_sw,← mem_ball]
    by_cases hi : x ∈ sw x y X
    · have hm := ((compress_mem.mp (show sw x y X ∈ compress x y E by rwa [h])).2.1 hi).2
      simpa using hm
    obtain ⟨A,hA,hsub⟩ := extend_top hx le hs hi
    have hm := (rep_spec h hx hy hA).1
    rw [rep,ite_eq_right (show A ∪ Cᶜ ∉ E from hh A hA)] at hm
    exact he _ hm X (by simpa using sw_mono x y hsub)
  · rw [same_card h]
    have hs : (ball C a).image (sw x y) ⊆ ball (sw x y C) a := by
      intro Y hy
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
      rw [mem_ball, ← show sw x y (X ∩ C) = sw x y X ∩ sw x y C from map_inter _ _,card_sw]
      exact mem_ball.mp hX
    have hi : Function.Injective (sw x y) :=
      Function.LeftInverse.injective (g := sw x y) (sw_sw x y)
    simpa only [card_image_of_injective _ hi] using card_le_card hs

/-- One-step rigidity with arbitrary caps. No balancing or optimality is required. -/
theorem unshift (hc : Cross u E F G) (he : Downward E) (hf : Downward F) (hg : Downward G)
    (hu : n-C.card+a+b+c = u) (hn : u < n)
    (e : compress x y E = ball C a) (f : compress x y F = ball C b)
    (g : compress x y G = ball C c) :
    ∃ V : Finset (Fin n), V.card = C.card ∧ E = ball V a ∧ F = ball V b ∧ G = ball V c := by
  by_cases h : x ∈ C ∧ y ∉ C
  · obtain ⟨hx,hy⟩ := h
    have hs : a+b+c ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨t,ht,ht',ht''⟩ := consensus (choice E C) (choice F C) (choice G C) hs
      (fun _ hA _ hB _ hD h1 h2 => agree hc hx hy hu e f g hA hB hD h1 h2)
    by_cases h0 : t
    · exact ⟨C,rfl,recover e he hx (by omega) (fun A ha => (ht A ha).mpr h0),
        recover f hf hx (by omega) (fun A ha => (ht' A ha).mpr h0),
        recover g hg hx (by omega) (fun A ha => (ht'' A ha).mpr h0)⟩
    exact ⟨sw x y C,card_sw _ _ _,recover_sw e he hx hy (by omega)
      (fun A ha => mt (ht A ha).mp h0),recover_sw f hf hx hy (by omega)
      (fun A ha => mt (ht' A ha).mp h0),recover_sw g hg hx hy (by omega)
      (fun A ha => mt (ht'' A ha).mp h0)⟩
  exact ⟨C,rfl,fixed e h,fixed f h,fixed g h⟩

end Reverse
theorem shift_eq_three (x y : Fin n) (H : Family n) :
    shift x y H = Reverse.compress x y H := by
  have eq : step x y H = Reverse.move H x y := by
    funext A
    by_cases h : x ∈ A ∧ y ∉ A
    · simp only [step,Shifts,move,Reverse.move,Reverse.sw_eq h.1 h.2]
      split <;> simp_all
    simp [step,Shifts,Reverse.move,show ¬ (x ∈ A ∧ y ∉ A ∧ move x y A ∉ H) from
      fun he => h ⟨he.1,he.2.1⟩, show ¬ (x ∈ A ∧ y ∉ A ∧ Reverse.sw x y A ∉ H) from
      fun he => h ⟨he.1,he.2.1⟩]
  rw [shift,eq,Reverse.compress]

theorem triple_union {u : ℕ} {F : Fin 3 → Family n} (hu : UnionBound u F) :
    Reverse.Cross u (F 0) (F 1) (F 2) := by
  intro X hx Y hy Z hz
  let t : Fin 3 → PointSet n := fun i => if i = 0 then X else if i = 1 then Y else Z
  have h : ∀ i, t i ∈ F i := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  apply le_trans _ (hu t h)
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · rcases mem_union.mp h with h|h
    · exact mem_biUnion.mpr ⟨0,mem_univ _,h⟩
    · exact mem_biUnion.mpr ⟨1,mem_univ _,h⟩
  exact mem_biUnion.mpr ⟨2,mem_univ _,h⟩

theorem Reachable.recover {F G : Fin 3 → Family n} {a : ℕ} (hr : Reachable F G)
    (hn : 3 ≤ n) (hu : UnionBound (n-3) F) (hd : ∀ i, Downward (F i))
    (he : ∃ C : PointSet n, C.card = 3+3*a ∧ ∀ i, G i = ball C a) :
    ∃ C : PointSet n, C.card = 3+3*a ∧ ∀ i, F i = ball C a := by
  induction hr with
  | refl => exact he
  | @next H x y h _ ih =>
    apply ih
    obtain ⟨C,hC,he⟩ := he
    simp_rw [shift_eq_three] at he
    obtain ⟨hh,hd',_⟩ := h.invariants hu hd (1 : ℕ)
    have := card_finset_fin_le C
    obtain ⟨V,hV,h0,h1,h2⟩ := Reverse.unshift (triple_union hh)
      (hd' 0) (hd' 1) (hd' 2) (by omega) (by omega) (he 0) (he 1) (he 2)
    refine ⟨V,hV.trans hC,?_⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

end TT
