module

public import Joined.RankCoordinates
public import Joined.RankOdds

@[expose] public section

open Finset Window

namespace WindowRanks

/-- A union bound on the two rank coordinates. Each selected coordinate
is paired with every possible value of the other coordinate at that rank. -/
theorem rank_cross_count {a : Parameters} (b : Split a) (D : Family a.n) (j : ℕ)
    (U V : Finset (Finset ℕ))
    (hcover : ∀ X ∈ b.rank j ∩ D, insidePositions b X ∈ U ∨ outsidePositions b X ∈ V) :
    (b.rank j ∩ D).card ≤ U.card * b.N.choose (b.g - j) + b.m.choose (b.K + j) * V.card := by
  classical
  let S := b.rank j ∩ D
  let I := (range b.m).powersetCard (b.K + j)
  let O := (range b.N).powersetCard (b.g - j)
  have hpart (X : Row a.n) (hX : X ∈ S) :
      insidePositions b X ∈ I ∧ outsidePositions b X ∈ O := by
    obtain ⟨hXd, hXj⟩ := mem_filter.mp (mem_inter.mp hX).1
    have hprefix : prefixCount b.m X = b.K + j := by
      unfold Split.offset at hXj
      omega
    have hin := (insidePositions_card b X).trans hprefix
    have hout : (outsidePositions b X).card = b.g - j := by
      rw [outsidePositions_card, Window.mem_slice.mp hXd, hprefix, Split.g]
      omega
    exact ⟨mem_powersetCard.mpr ⟨insidePositions_subset b X, hin⟩,
      mem_powersetCard.mpr ⟨outsidePositions_subset b X, hout⟩⟩
  have hle : S.card ≤ ((U ×ˢ O) ∪ (I ×ˢ V)).card := by
    apply card_le_card_of_injOn (fun X => (insidePositions b X, outsidePositions b X))
    · intro X hX
      obtain ⟨hi, ho⟩ := hpart X hX
      rcases hcover X hX with h | h
      · exact mem_union_left _ (mem_product.mpr ⟨h, ho⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨hi, h⟩)
    · exact (rankCoordinates_injective b).injOn
  exact hle.trans (by simpa [I, O, card_product, card_powersetCard] using
    (card_union_le (U ×ˢ O) (I ×ˢ V)))

noncomputable def bernoulliPoint (m k : ℕ) (p : ℝ) : ℝ :=
  p^k * (1 - p)^(m - k)

/-- Multiply the rank union bound by both endpoint atoms. This retains
one free endpoint atom on each side of the union. -/
theorem rank_cross_atom_bound {a : Parameters} (b : Split a) (D : Family a.n) (j : ℕ)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hj : j ≤ b.g)
    (hin : b.K + j ≤ b.m) (hout : b.g - j ≤ b.N)
    (hp : b.a ∈ Set.Icc 0 1) (hq : b.e ∈ Set.Icc 0 1)
    (U V : Finset (Finset ℕ))
    (hcover : ∀ X ∈ b.rank j ∩ D, insidePositions b X ∈ U ∨ outsidePositions b X ∈ V) :
    b.p D j * (endpointAtom b.m (b.K + j) b.a * endpointAtom b.N (b.g - j) b.e) ≤
      ((U.card : ℝ) * bernoulliPoint b.m (b.K + j) b.a) *
        endpointAtom b.N (b.g - j) b.e +
      endpointAtom b.m (b.K + j) b.a *
        ((V.card : ℝ) * bernoulliPoint b.N (b.g - j) b.e) := by
  let ic := b.m.choose (b.K + j)
  let oc := b.N.choose (b.g - j)
  let pi := bernoulliPoint b.m (b.K + j) b.a
  let po := bernoulliPoint b.N (b.g - j) b.e
  have hil : (0 : ℝ) < ic := by exact_mod_cast Nat.choose_pos hin
  have hol : (0 : ℝ) < oc := by exact_mod_cast Nat.choose_pos hout
  have hpi : 0 ≤ pi := mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
  have hpo : 0 ≤ po := mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _)
  have hcount := rank_cross_count b D j U V hcover
  have heI : endpointAtom b.m (b.K + j) b.a = ic * pi := by unfold endpointAtom ic pi bernoulliPoint; ring
  have heO : endpointAtom b.N (b.g - j) b.e = oc * po := by unfold endpointAtom oc po bernoulliPoint; ring
  have hmass :
      b.p D j * (endpointAtom b.m (b.K + j) b.a * endpointAtom b.N (b.g - j) b.e) =
        ((b.rank j ∩ D).card : ℝ) * pi * po := by
    unfold Split.p
    rw [positive_rank_card b j hm hK hj]
    push_cast
    rw [heI, heO]
    change ((b.rank j ∩ D).card : ℝ) / (ic * oc) * ((ic * pi) * (oc * po)) = _
    field_simp
  rw [hmass, heI, heO]
  change ((b.rank j ∩ D).card : ℝ) * pi * po ≤
    ((U.card : ℝ) * pi) * (oc * po) + (ic * pi) * ((V.card : ℝ) * po)
  calc
    _ ≤ ((U.card : ℝ) * oc + ic * V.card) * pi * po :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hpi) hpo
    _ = _ := by ring

end WindowRanks
