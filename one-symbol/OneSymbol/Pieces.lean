module
public import OneSymbol.Pigeonhole

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma

/-- Numerical hypotheses for the two extractions. The parameters b and m
bound the original visible set and each of the two additions. -/
structure Plan (n : ℕ) (t ε b m : ℝ) where
  p : ℝ
  R : ℝ
  r : ℝ
  L : ℕ
  hn : 2 ≤ n
  hp : 0 ≤ p
  hp1 : p ≤ 1
  hR : 0 < R
  hr : 0 < r
  hL : 10 ≤ L
  rate : Rate n p r
  first : ∀ i : ℕ, ε ≤ (t * R)^i → (i : ℝ) ≤ m
  last : ∀ j : ℕ, (1/((n:ℝ)+1))^(L^4+1) * R^j ≤ r^j → ((L^4+j : ℕ) : ℝ) ≤ m ∧ ((L^4+j : ℕ) : ℝ) * p ≤ 1/10
  small : (b + m) * p ≤ (L : ℝ)/10

variable {n l : ℕ} {t ε b m : ℝ} {S : Sites n}
  {E : Submodule (RF n l) (Coeff (RF n l) n)}

theorem second_piece (a : Plan n t ε b m)
    (zero : ∀ f ∈ E, ∀ g ∈ E, mulCoeff f g = 0)
    (size : (S.card : ℝ) ≤ b + m) (w : Sites n → ℝ)
    (hw : IsProbW w) (hs : IsSpreadW a.R w)
    (good : ∀ X, w X ≠ 0 → Disjoint S X ∧ Witness E S (S ∪ X)) :
    ∃ P, (P.card : ℝ) ≤ m ∧ Output E a.p a.L (S ∪ P) ∧
      ∃ X, w X ≠ 0 ∧ P ⊆ X := by
  classical
  have choices (X : Sites n) : ∃ H : Sites n, w X ≠ 0 →
      H ⊆ X ∧ H.card ≤ a.L^4 ∧ Protected E a.p a.L S X H := by
    by_cases hx : w X = 0
    · exact ⟨∅,fun hn => (hn hx).elim⟩
    obtain ⟨H,hH,hsize,hp⟩ := protect zero a.hp a.hp1 a.hL (good X hx).1 (good X hx).2
    exact ⟨H,fun _ => ⟨hH,hsize,hp⟩⟩
  choose J hj using choices
  obtain ⟨H,hH⟩ := large_class w hw J (fun X hx => (hj X hx).2.1)
  let v := fun X => if J X = H then w X else 0
  let C := fun X : Sites n => X \ H
  have hv : ∀ X, 0 ≤ v X := fun X => ite_nonneg (hw.1 _) le_rfl
  have hpos : 0 < ∑ X, v X := lt_of_lt_of_le (by positivity) hH
  obtain ⟨I,hi,hi0,hprob,hsp⟩ := extract v C hv hpos a.r a.hr
  have hmass : above v C I * a.R^I.card ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_pos a.hR _).le) (spread_all hw hs I)
    apply sum_le_sum
    intro X _
    by_cases hx : I ⊆ C X
    · simp only [ite_eq_left hx,ite_eq_left (hx.trans sdiff_subset)]
      unfold v
      split
      · exact le_rfl
      · exact hw.1 _
    simp only [ite_eq_right hx]
    exact ite_nonneg (hw.1 _) le_rfl
  have hk := a.last I.card (calc
    _ ≤ (above v C I * a.r^I.card) * a.R^I.card :=
      mul_le_mul_of_nonneg_right (hH.trans hi) (pow_pos a.hR _).le
    _ = (above v C I * a.R^I.card) * a.r^I.card := by ring
    _ ≤ _ := mul_le_of_le_one_left (pow_pos a.hr _).le hmass)
  let P := H ∪ I
  have source (Y) (hy : residual v C I Y ≠ 0) :
      ∃ X, w X ≠ 0 ∧ J X = H ∧ P ⊆ X ∧ X ⊆ P ∪ Y := by
    obtain ⟨X,hx,his,rfl⟩ := residual_source hy
    have he : J X = H := by by_contra hn; exact hx (by simp [v,hn])
    have hn : w X ≠ 0 := by simpa [v,he] using hx
    have hsub := (hj X hn).1
    rw [he] at hsub
    refine ⟨X,hn,he,union_subset hsub (his.trans sdiff_subset),?_⟩
    intro i hit
    simp only [P,C,mem_union,mem_sdiff]
    tauto
  obtain ⟨Y,hy⟩ := prob_source hprob
  obtain ⟨X,hx,he,hsub,_⟩ := source Y hy
  have hcard : (P.card : ℝ) ≤ ((a.L^4+I.card : ℕ) : ℝ) := by
    have hbound := (hj X hx).2.1
    rw [he] at hbound
    exact Nat.cast_le.mpr ((card_union_le H I).trans (Nat.add_le_add_right hbound _))
  refine ⟨P,hcard.trans hk.1,?_,X,hx,hsub⟩
  refine output_of_spread a.hn a.hp a.hp1 a.hr a.rate hprob hsp
    ⟨(mul_le_mul_of_nonneg_right size a.hp).trans a.small,
      (mul_le_mul_of_nonneg_right hcard a.hp).trans hk.2⟩ ?_
  intro Z hz
  obtain ⟨U,hu,heq,_,hb⟩ := source Z hz
  refine ⟨U,hb,?_,(good U hu).2⟩
  intro T hst hpt hut
  apply (hj U hu).2.2 T hst _ hut
  rw [heq]
  exact hpt.mono_left subset_union_left

theorem first_piece (a : Plan n t ε b m)
    (ideal : ∀ I f, f ∈ E → shift I f ∈ E)
    (zero : ∀ f ∈ E, ∀ g ∈ E, mulCoeff f g = 0)
    (size : (S.card : ℝ) ≤ b) (w : Sites n → ℝ)
    (hw : ∀ X, 0 ≤ w X) (upper : ∀ X, w X ≤ biasedW t X)
    (hm : ε ≤ ∑ X, w X) (hε : 0 < ε)
    (good : ∀ X, w X ≠ 0 → Witness E S (S ∪ X)) :
    ∃ X Z, w X ≠ 0 ∧ Output E a.p a.L Z ∧ S ⊆ Z ∧ Z ⊆ S ∪ X ∧
      (Z.card : ℝ) ≤ b + 2*m ∧ ((Z \ S).card : ℝ) ≤ 2*m := by
  let C := fun X => X \ S
  obtain ⟨I,hi,_,hprob,hsp⟩ := extract w C hw (hε.trans_le hm) a.R a.hR
  have hI : (I.card : ℝ) ≤ m := by
    apply a.first
    rw [mul_pow]
    refine (hm.trans hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_pos a.hR _).le)
    rw [← sum_biasedW_superset]
    apply sum_le_sum
    intro X _
    by_cases he : I ⊆ C X
    · rw [ite_eq_left he,ite_eq_left (he.trans sdiff_subset)]
      exact upper _
    rw [ite_eq_right he]
    exact ite_nonneg ((hw X).trans (upper X)) le_rfl
  have hsize : ((S ∪ I).card : ℝ) ≤ b + m := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr (card_union_le S I)
    push_cast at hc
    linarith
  have hg (Y) (hy : residual w C I Y ≠ 0) :
      Disjoint (S ∪ I) Y ∧ Witness E (S ∪ I) (S ∪ I ∪ Y) := by
    obtain ⟨X,hx,his,rfl⟩ := residual_source hy
    have he : S ∪ I ∪ (C X \ I) = S ∪ X := by
      ext i
      have : i ∈ I → i ∈ X := fun h => (mem_sdiff.mp (his h)).1
      simp only [C,mem_union,mem_sdiff]
      tauto
    rw [he]
    refine ⟨disjoint_left.mpr ?_,shift_witness ideal (good X hx)
      ((his.trans sdiff_subset).trans subset_union_right) (disjoint_left.mpr ?_)⟩
    · intro i hi hy
      simp only [C,mem_union,mem_sdiff] at *
      tauto
    · intro i hi hj
      exact (mem_sdiff.mp (his hj)).2 hi
  obtain ⟨P,hP,hout,Y,hy,hsub⟩ := second_piece a zero hsize _ hprob hsp hg
  obtain ⟨X,hx,his,rfl⟩ := residual_source hy
  have hs : S ⊆ S ∪ I ∪ P := subset_union_left.trans subset_union_left
  have hc : ((S ∪ I ∪ P).card : ℝ) ≤ S.card + 2*m := by
    have ht : (S ∪ I ∪ P).card ≤ S.card + I.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le S I) _)
    have hh := (Nat.cast_le (α := ℝ)).mpr ht
    push_cast at hh
    linarith
  refine ⟨X,S ∪ I ∪ P,hx,hout,hs,?_,by linarith,?_⟩
  · have hiX : I ⊆ X := his.trans sdiff_subset
    have hpX : P ⊆ X := (hsub.trans sdiff_subset).trans sdiff_subset
    exact union_subset (union_subset_union_right hiX) (hpX.trans subset_union_right)
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  linarith

end OneSymbol
