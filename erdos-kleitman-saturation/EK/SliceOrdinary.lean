module
public import EK.SliceLimit
@[expose] public section
open Finset
namespace EK.SliceProof
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {P : Blocks V r} {F : Finset (Finset V)}

theorem scaled_tail_margin (C n : ℕ) (hn : 15000 + 15000*C ≤ n) :
    (C+1) * n^3 * 3^n ≤ 2^n * 2^(2*n/3) := by
  let m := n/3
  have hm : 150+30*(125*(C+1)-1) ≤ m := by omega
  have h := tail_margin (125*(C+1)-1) m hm
  rw [Nat.sub_add_cancel (by omega)] at h
  have h' := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow (2^m),← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at h'
  have h₁ : 3^n ≤ 3^(m*3)*3^2 := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide); omega
  have h₂ : (C+1) * n^3 * 3^2 ≤ (125*(C+1))^3 * m^3 := by
    have hc : C+1 ≤ (C+1)^3 := by simpa using Nat.pow_le_pow_right (n := C+1) (by omega) (show 1 ≤ 3 by decide)
    have hd : n^3 ≤ (4*m)^3 := Nat.pow_le_pow_left (by omega) _
    have hh := Nat.mul_le_mul_right (3^2) (Nat.mul_le_mul hc hd)
    rw [Nat.mul_pow,Nat.mul_left_comm _ (4^3), Nat.mul_right_comm (4^3) _ (3^2)] at hh
    refine hh.trans ?_
    rw [Nat.mul_pow,Nat.mul_assoc (125^3)]
    exact Nat.mul_le_mul_right _ (show 4^3 * 3^2 ≤ (125:ℕ)^3 by decide)
  refine (Nat.mul_le_mul_left _ h₁).trans ?_
  rw [← Nat.mul_assoc,Nat.mul_right_comm _ (3^(m*3)) (3^2)]
  refine ((Nat.mul_le_mul_right _ h₂).trans h').trans ?_
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

omit [Fintype V] in
theorem low_tail (B : Finset V) (C : ℕ) (hn : 15000 + 15000*C ≤ B.card) :
    (C+1) * B.card^3 * (B.powerset.filter (fun X => 3 * X.card < B.card)).card ≤
      B.powerset.card := by
  let T := B.powerset.filter (fun X => 2 * B.card / 3 ≤ X.card)
  have ht : (C+1) * B.card^3 * T.card ≤ B.powerset.card := by
    rw [card_powerset]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0 < 2) (n := 2 * B.card / 3))
    rw [Nat.mul_assoc,Nat.mul_comm _ (2^(2 * B.card / 3))]
    exact (Nat.mul_le_mul_left _ (powerset_tail B _)).trans (scaled_tail_margin _ _ hn)
  refine le_trans (Nat.mul_le_mul_left _ ?_) ht
  refine le_trans (b := (T.image fun X => B \ X).card) (card_le_card ?_) card_image_le
  intro X hx
  obtain ⟨hm,hc⟩ := mem_filter.mp hx
  have hs := mem_powerset.mp hm
  have he := card_sdiff_add_card_eq_card hs
  exact mem_image.mpr ⟨B \ X,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by omega⟩,
    Finset.sdiff_sdiff_eq_self hs⟩

def lowBlock (P : Blocks V r) (j i : Fin r) :=
  (slice P j).filter fun X => i ≠ j ∧ 3 * count P X i < (P.B i).card

theorem low_union (P : Blocks V r) (j : Fin r) (C : ℕ)
    (hr : 15000+15000*C ≤ r) (hl : Large P r) :
    (C+1) * r^2 * (univ.biUnion (lowBlock P j)).card ≤ (slice P j).card := by
  have h (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) :
      (C+1)*r^3*(lowBlock P j i).card ≤ (slice P j).card := by
    by_cases hi : i = j
    · simp [lowBlock,hi]
    have hs : P.B i ⊆ univ \ P.B j :=
      fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.sep hi) hx⟩
    have h' := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (C+1)
      (Nat.pow_le_pow_left (hl i) 3))).trans (low_tail (P.B i) C (hr.trans (hl i)))
    rw [← Nat.one_mul (slice P j).card]
    apply lift_relative hs (filter_subset _ _) _ (h'.trans (Nat.one_mul _).ge)
    exact fun X hx => mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,(mem_filter.mp hx).2.2⟩
  have hu := union_budget _ _ _ _ h
  rw [card_univ,Fintype.card_fin,pow_succ,← Nat.mul_assoc,Nat.mul_comm _ r,
    Nat.mul_assoc] at hu
  exact Nat.le_of_mul_le_mul_left hu (by omega)

/-- For disjoint trials with failure ratio a/(a+1) and at least r/100 trials,
the total failure probability eventually beats C times r squared. -/
theorem many_trials (a C d r : ℕ)
    (hr : 1000 * ((C+1) * 400^2 * a^3 + 1) ≤ r) (hd : r ≤ 100 * d) :
    (C+1) * r^2 * a^d ≤ (a+1)^d := by
  by_cases ha : a = 0
  · subst a
    simp [Nat.zero_pow (show 0 < d by omega)]
  let m := d/3
  let e := d-3*m
  have hem : d = m*3 + e := by omega
  have he : r ≤ 400*m := by omega
  have hh : (C+1)*400^2*a^3 ≤ m := by omega
  have hh' : (C+1)*r^2*a^3 ≤ (a+m)^3 := by
    have h₀ : (C+1)*r^2*a^3 ≤ (C+1)*400^2*a^3 * m^2 := by
      have h₀' := Nat.mul_le_mul_right (a^3) (Nat.mul_le_mul_left (C+1) (Nat.pow_le_pow_left he 2))
      rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_right_comm _ (m^2)] at h₀'
      exact h₀'
    refine h₀.trans ((Nat.mul_le_mul_right _ hh).trans ?_)
    rw [Nat.mul_comm,← pow_succ]
    exact Nat.pow_le_pow_left (by omega) _
  have hmain : (C+1)*r^2*(a^m)^3 ≤ ((a+1)^m)^3 := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by omega : 0 < a) (n := 3))
    rw [Nat.mul_right_comm _ _ (a^3),Nat.mul_comm (((a+1)^m)^3) (a^3)]
    have h := Nat.pow_le_pow_left (geometric a m) 3
    rw [Nat.mul_pow,Nat.mul_pow] at h
    exact (Nat.mul_le_mul_right _ hh').trans h
  rw [hem,pow_add,pow_add,← Nat.mul_assoc,pow_mul,pow_mul]
  exact Nat.mul_le_mul hmain (Nat.pow_le_pow_left (by omega) _)

/-- Ordinary upper-tail test on a fresh block. -/
def ordinary (P : Blocks V r) (S : Finset V) (i : Fin r) : Prop :=
  2^(P.B i).card ≤ 256 * ((P.B i).powerset.filter fun X =>
    (P.B i).card - count P S i ≤ X.card).card

omit [Fintype V] in
theorem pick_max (A : Finset (Finset V)) (h : A.Nonempty) :
    ∃ X ∈ A, ∀ Y ∈ A, Y.card ≤ X.card := by
  induction A using Finset.induction_on with
  | empty => simp at h
  | @insert X A hx ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨Z,hz,hm⟩ := ih ha
      by_cases hle : X.card ≤ Z.card
      · refine ⟨Z,mem_insert_of_mem hz,?_⟩
        intro Y hy
        exact (mem_insert.mp hy).elim (by rintro rfl; exact hle) (hm Y)
      refine ⟨X,mem_insert_self _ _,?_⟩
      intro Y hy
      exact (mem_insert.mp hy).elim (by rintro rfl; exact le_rfl)
        (fun hh => (hm Y hh).trans (le_of_not_ge hle))
    rw [not_nonempty_iff_eq_empty.mp ha]
    exact ⟨X,mem_insert_self _ _,by simp⟩

theorem rare_projection (P : Blocks V r) (i : Fin r) {A : Finset (Finset V)}
    (h : ∀ X ∈ A, ¬ ordinary P X i) :
    256 * (A.image fun X => X ∩ P.B i).card ≤ 2^(P.B i).card := by
  let B := P.B i
  let U := A.image fun X => X ∩ B
  by_cases hn : U.Nonempty
  · obtain ⟨Y,hy,hm⟩ := pick_max U hn
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
    have ht : 256 * (B.powerset.filter fun X => B.card - count P Z i ≤ X.card).card < 2^B.card :=
      lt_of_not_ge (h Z hz)
    refine le_trans ?_ ht.le
    apply Nat.mul_le_mul_left
    have hs (X : Finset V) (hx : X ∈ U) : X ⊆ B := by
      obtain ⟨T,_,rfl⟩ := mem_image.mp hx
      exact inter_subset_right
    apply card_le_card_of_injOn (fun X => B \ X)
    · intro X hx
      have hc := card_sdiff_add_card_eq_card (hs X hx)
      have hle : X.card ≤ count P Z i := hm X hx
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by change B.card - count P Z i ≤ (B \ X).card; omega⟩
    intro X hx Y hy he
    have hh := congrArg (fun W => B \ W) he
    simpa only [Finset.sdiff_sdiff_eq_self (hs X hx),Finset.sdiff_sdiff_eq_self (hs Y hy)] using hh
  change 256 * U.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp

open scoped Classical in
noncomputable def rareSlice (P : Blocks V r) (j : Fin r) (I : Finset (Fin r)) :=
  (slice P j).filter fun X => j ∉ I ∧ r ≤ 6*I.card ∧ ∀ i ∈ I, ¬ ordinary P X i

theorem rare_bound (P : Blocks V r) (j : Fin r) (I : Finset (Fin r)) :
    2^(r+r/3) * (rareSlice P j I).card ≤ (slice P j).card := by
  classical
  let A := rareSlice P j I
  by_cases hn : A.Nonempty
  · obtain ⟨X,hx⟩ := hn
    obtain ⟨_,hj,hr,_⟩ := mem_filter.mp hx
    let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥I = I.card by simp)).symm
    have hu (a : Fin I.card) : P.B (e a) ⊆ univ \ P.B j := by
      have hne : (e a).val ≠ j := by
        intro he
        exact hj (he ▸ (e a).property)
      exact fun _ ha => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.sep hne) ha⟩
    have h := disjoint_projection 1 256 (U := (univ : Finset V) \ P.B j)
      (A := A) (filter_subset _ _) (fun a => P.B (e a)) hu
      (fun _ _ hh => P.sep (fun he => hh (e.injective (Subtype.ext he))))
      (fun a => by
        rw [Nat.one_mul]
        exact rare_projection P (e a) (fun _ hy => (mem_filter.mp hy).2.2.2 _ (e a).property))
    rw [one_pow, Nat.one_mul] at h
    rw [slice,card_powerset]
    refine le_trans (Nat.mul_le_mul_right _ ?_) h
    rw [show (256:ℕ) = 2^8 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show rareSlice P j I = ∅ from not_nonempty_iff_eq_empty.mp hn]
  simp

theorem rare_union (P : Blocks V r) (j : Fin r) :
    2^(r/3) * (univ.biUnion (rareSlice P j)).card ≤ (slice P j).card := by
  have h := union_budget univ (rareSlice P j) (2^(r+r/3)) (slice P j).card
    (fun i _ => rare_bound P j i)
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,pow_add,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

def passes (P : Blocks V r) (S : Finset V) (I : Finset (Fin r)) :=
  (I.biUnion P.B).powerset.filter fun X =>
    ∀ i ∈ I, (P.B i).card - count P S i ≤ count P X i

theorem block_disjoint (P : Blocks V r) {i : Fin r} {I : Finset (Fin r)}
    (h : i ∉ I) : Disjoint (P.B i) (I.biUnion P.B) := by
  apply disjoint_left.mpr
  intro x hx hu
  obtain ⟨k,hk,hxk⟩ := mem_biUnion.mp hu
  exact disjoint_left.mp (P.sep (show i ≠ k from by rintro rfl; contradiction)) hx hxk

theorem block_sub (P : Blocks V r) {i : Fin r} {I : Finset (Fin r)}
    (h : i ∈ I) : P.B i ⊆ I.biUnion P.B :=
  fun _ hx => mem_biUnion.mpr ⟨i,h,hx⟩

theorem union_passes {S : Finset V} (P : Blocks V r) {i : Fin r} {I : Finset (Fin r)}
    (h : i ∉ I) :
    ((P.B i).powerset.filter fun X => (P.B i).card - count P S i ≤ X.card).card *
      (passes P S I).card ≤ (passes P S (insert i I)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · rintro ⟨X,Y⟩ hh
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · rw [biUnion_insert]
      exact union_subset_union (mem_powerset.mp hx) (mem_powerset.mp hy)
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact hc.trans (card_le_card (subset_inter (subset_union_left) (mem_powerset.mp hx)))
    exact (ht k hk).trans (card_le_card (inter_subset_inter subset_union_right (Subset.refl _)))
  rintro ⟨X,Y⟩ hp ⟨Z,T⟩ hq (he : X ∪ Y = Z ∪ T)
  have hX := mem_powerset.mp (mem_filter.mp (mem_product.mp hp).1).1
  have hY := mem_powerset.mp (mem_filter.mp (mem_product.mp hp).2).1
  have hZ := mem_powerset.mp (mem_filter.mp (mem_product.mp hq).1).1
  have hT := mem_powerset.mp (mem_filter.mp (mem_product.mp hq).2).1
  have aux (x : V) : (x ∈ X ↔ x ∈ Z) ∧ (x ∈ Y ↔ x ∈ T) := by
    have hh := Finset.ext_iff.mp he x
    simp only [mem_union] at hh
    have ha : x ∈ X → x ∉ T := fun ha => disjoint_left.mp (block_disjoint P h) (hX ha) ∘ @hT x
    have hb : x ∈ Z → x ∉ Y := fun hb => disjoint_left.mp (block_disjoint P h) (hZ hb) ∘ @hY x
    tauto
  exact Prod.ext (Finset.ext fun x => (aux x).1) (Finset.ext fun x => (aux x).2)

theorem passes_bound {S : Finset V} {I : Finset (Fin r)}
    (h : ∀ i ∈ I, ordinary P S i) :
    2^(I.biUnion P.B).card ≤ 256^I.card * (passes P S I).card := by
  induction I using Finset.induction_on with
  | empty => simp [passes]
  | @insert i I hi ih =>
    rw [biUnion_insert,card_union_of_disjoint (block_disjoint P hi),pow_add,
      card_insert_of_notMem hi,pow_succ,Nat.mul_comm _ 256]
    have h₁ := h i (mem_insert_self _ _)
    unfold ordinary at h₁
    have h₂ := ih (fun k hk => h k (mem_insert_of_mem hk))
    have hh := Nat.mul_le_mul h₁ h₂
    rw [Nat.mul_mul_mul_comm 256] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (union_passes P hi))

/-- A bounded group of ordinary coordinates gives one independent test. -/
theorem test_bound {S : Finset V} {I : Finset (Fin r)}
    (h : ∀ i ∈ I, ordinary P S i) (hc : I.card ≤ 12)
    {A : Finset (Finset V)} (hf : ∀ X ∈ A,
      ∃ i ∈ I, count P X i < (P.B i).card - count P S i) :
    256^12 * (A.image fun X => X ∩ I.biUnion P.B).card ≤
      (256^12-1) * 2^(I.biUnion P.B).card := by
  let U := I.biUnion P.B
  let T := A.image fun X => X ∩ U
  have hdis : Disjoint T (passes P S I) := by
    apply disjoint_left.mpr
    intro Y hy ht
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,hle⟩ := hf X hx
    have h' := (mem_filter.mp ht).2 i hi
    exact hle.not_ge (h'.trans (card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))))
  have hs : T ∪ passes P S I ⊆ U.powerset := by
    intro Y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨X,_,rfl⟩ := mem_image.mp h
      exact mem_powerset.mpr inter_subset_right
    exact (mem_filter.mp h).1
  have hh := card_le_card hs
  rw [card_union_of_disjoint hdis,card_powerset] at hh
  have hb := (passes_bound h).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc))
  change 256^12 * T.card ≤ (256^12-1) * 2^U.card
  change 2^U.card ≤ 256^12 * (passes P S I).card at hb
  omega


end EK.SliceProof
