module

public import TokThreshold.Structure
public import TokThreshold.Restriction
public import EF.Bias
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The two attaining families and the third competitor. -/
open Finset EF
namespace TokThreshold
variable {n t k i : ℕ} {p : ℝ} {X Y Z C : PointSet n}

theorem card_block (h : k ≤ n) : (block n k).card = k := by
  rcases h.eq_or_lt with rfl|hl
  · have he : block k k = univ := by ext x; simp [block]
    rw [he, card_univ, Fintype.card_fin]
  · have he : block n k = Iio (⟨k,hl⟩ : Fin n) := by
      ext x; simp [block, Fin.lt_def]
    rw [he, Fin.card_Iio]

theorem noStar_of_cosingletons {A : Family n} (ht : 1 ≤ t)
    (h : ∀ X : PointSet n, X.card+1 = n → X ∈ A) : ¬ InStar t A := by
  rintro ⟨C,hc,sub⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  have he : ((univ : PointSet n).erase x).card + 1 = n := by
    rw [card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
  exact notMem_erase x univ (sub _ (h _ he) hx)

theorem eligible_F (ht : 1 ≤ t) (hi : 1 ≤ i) (hn : t+3*i ≤ n) :
    Eligible t (F n t i) := by
  have hs : Shape 3 t i (F n t i) := ⟨_,card_block hn,rfl⟩
  refine ⟨hs.cross (by omega),noStar_of_cosingletons ht ?_⟩
  intro X hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have sub : block n (t+3*i) \ X ⊆ univ \ X :=
    Finset.sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  refine (card_le_card sub).trans ?_
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

private lemma lose_one (X : PointSet n) (hy : Y.card+1 = n) :
    X.card ≤ (X ∩ Y).card+1 := by
  have h := card_union_add_card_inter X Y
  have h' := card_finset_fin_le (X ∪ Y)
  omega

private lemma core_large (hc : C.card = t+1) (hx : C ⊆ X ∧ (X \ C).Nonempty) :
    t+2 ≤ X.card := by
  have h := card_pos.mpr hx.2
  rw [card_sdiff_of_subset hx.1] at h
  omega

theorem eligible_R (ht : 1 ≤ t) (hn : t+3 ≤ n) : Eligible t (R n t) := by
  refine ⟨triple_iff.mpr ?_,noStar_of_cosingletons ht
    (fun X hx => mem_filter.mpr ⟨mem_univ _, Or.inr hx⟩)⟩
  let C := block n (t+1)
  have hc : C.card = t+1 := card_block (by omega)
  have two {X Y Z : PointSet n} (hx : C ⊆ X) (hy : C ⊆ Y)
      (hz : Z ∈ R n t) : t ≤ (X ∩ Y ∩ Z).card := by
    have hl := card_le_card (subset_inter hx hy)
    rcases (mem_filter.mp hz).2 with h|h
    · have := card_le_card (subset_inter (subset_inter hx hy) h.1)
      omega
    · have := lose_one (X ∩ Y) h
      omega
  have co {X Y Z : PointSet n} (hx : X ∈ R n t) (hy : Y.card+1 = n)
      (hz : Z.card+1 = n) : t ≤ (X ∩ Y ∩ Z).card := by
    have hl : t+2 ≤ X.card := by
      rcases (mem_filter.mp hx).2 with h|h
      · exact core_large hc h
      · omega
    have h1 := lose_one X hy
    have h2 := lose_one (X ∩ Y) hz
    omega
  intro X hx Y hy Z hz
  rcases (mem_filter.mp hx).2 with a|a <;>
    rcases (mem_filter.mp hy).2 with b|b <;>
    rcases (mem_filter.mp hz).2 with c|c
  · exact two a.1 b.1 hz
  · exact two a.1 b.1 hz
  · simpa only [inter_assoc,inter_left_comm,inter_comm] using two a.1 c.1 hy
  · exact co hx b c
  · simpa only [inter_assoc,inter_left_comm,inter_comm] using two b.1 c.1 hx
  · simpa only [inter_assoc,inter_left_comm,inter_comm] using co hy a c
  · simpa only [inter_assoc,inter_left_comm,inter_comm] using co hz a b
  · exact co hx b c

theorem weight_F (hn : t+3 ≤ n) (hp : 0 < p) : μ p (F n t 1) = fMass t p := by
  have h : Shape 3 t 1 (F n t 1) := ⟨_,card_block hn,rfl⟩
  rw [h.measure hp, single, S, sum_range_succ, sum_range_one]
  simp only [Nat.mul_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat, pow_one, odds]
  rw [show 1+(1-p)/p = 1/p by field_simp; ring]
  have e : n = t+3+(n-t-3) := by omega
  conv_lhs =>
    lhs
    rw [e, pow_add]
  rw [div_pow, one_pow, fMass, show t+3 = t+2+1 from rfl, pow_succ p (t+2)]
  field_simp
  ring

theorem weight_R (hn : t+3 ≤ n) (p : ℝ) : μ p (R n t) = rMass n t p := by
  let C := block n (t+1)
  have hc : C.card = t+1 := card_block (by omega)
  let A := (univ : Family n).filter fun X => C ⊆ X
  let B := C.image fun x => (univ : PointSet n).erase x
  have hC : C ∈ A := mem_filter.mpr ⟨mem_univ _, Subset.refl _⟩
  have he (x : Fin n) : ((univ : PointSet n).erase x).card = n-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hb (X : PointSet n) : X ∈ B ↔ X.card+1 = n ∧ ¬ C ⊆ X := by
    constructor
    · intro hx
      obtain ⟨x,hm,rfl⟩ := mem_image.mp hx
      exact ⟨by rw [he]; omega,fun hs => notMem_erase _ _ (hs hm)⟩
    · rintro ⟨hx,hs⟩
      obtain ⟨x,hxC,hxX⟩ := not_subset.mp hs
      refine mem_image.mpr ⟨x,hxC,?_⟩
      exact (eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ _,hxX⟩)
        (by rw [he]; omega)).symm
  have split : R n t = A.erase C ∪ B := by
    ext X
    rw [mem_union, mem_erase, hb]
    simp only [R,A,mem_filter,mem_univ,true_and]
    change (C ⊆ X ∧ (X \ C).Nonempty ∨ _) ↔ _
    rw [sdiff_nonempty]
    constructor
    · rintro (⟨h,h'⟩|h)
      · exact Or.inl ⟨fun e => h' (e ▸ Subset.refl _),h⟩
      by_cases sub : C ⊆ X
      · exact Or.inl ⟨by rintro rfl; omega,sub⟩
      exact Or.inr ⟨h,sub⟩
    · rintro (⟨h,h'⟩|h)
      · exact Or.inl ⟨h',fun sub => h (Subset.antisymm sub h')⟩
      exact Or.inr h.1
  have disj : Disjoint (A.erase C) B := by
    rw [disjoint_left]
    exact fun X hx hy => (hb X |>.mp hy).2 (mem_filter.mp (mem_erase.mp hx).2).2
  have inj : Function.Injective (fun x : Fin n => (univ : PointSet n).erase x) := by
    intro x y h
    by_contra hxy
    have hm : x ∈ (univ : PointSet n).erase y := mem_erase.mpr ⟨hxy,mem_univ _⟩
    dsimp at h
    rw [← h] at hm
    exact notMem_erase _ _ hm
  have hA : μ p A = p^C.card := by
    simpa [μ,A,show p+(1-p) = 1 by ring] using
      aboveSum p (1-p) C univ (subset_univ _)
  rw [split, μ, sum_union disj, sum_erase_eq_sub hC,
    sum_image (Set.injOn_of_injective inj)]
  unfold μ at hA
  rw [hA]
  simp only [he,show n-(n-1) = 1 by omega,pow_one,sum_const,nsmul_eq_mul,hc,
    Nat.cast_add,Nat.cast_one,rMass,show n-(t+1) = n-t-1 by omega,
    show t+(n-t-1) = n-1 by omega]
  ring
end TokThreshold
