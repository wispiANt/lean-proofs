module

public import ChanPak.GadgetCompare
public import ChanPak.Quotient

@[expose] public section


/-! Bounding the marked ratio and the size of its quotient witnesses. -/
open Order
open scoped Classical
namespace ChanPak

private theorem extension_mono {X Y : Type} [Fintype X] [Fintype Y]
    [PartialOrder X] [PartialOrder Y] (f : X ≃ Y) (h : Monotone f) :
    linearExtensionCount Y ≤ linearExtensionCount X := by
  rw [linearExtensionCount_eq_card,linearExtensionCount_eq_card]
  let g := Equiv.equivCongr (finCongr (Fintype.card_congr f).symm) f.symm
  have hg (e : Fin (Fintype.card Y) ≃ Y) (he : e.IsLinearExtension) :
      (g e).IsLinearExtension := by
    rw [Equiv.isLinearExtension_iff_monotone_symm]
    exact fun _ _ hxy => he.symm_le_of_le (h hxy)
  exact Fintype.card_le_of_injective (fun e => ⟨g e.val,hg e.val e.property⟩)
    (fun _ _ eq => Subtype.ext (g.injective (congrArg Subtype.val eq)))

theorem count_bounds (P : Marked) : deleted P ≤ count P ∧ count P ≤ size P * deleted P := by
  constructor
  · have : Nonempty P.carrier := ⟨P.mark⟩
    unfold count
    rw [linearExtensionCount_eq_sum_isMin]
    exact Finset.single_le_sum (a:=P.mark) (f:=fun r : P.carrier => linearExtensionCount {x : P.carrier // x ≠ r}) (fun _ _ => Nat.zero_le _)
      ((Set.Finite.mem_toFinset {u : P.carrier | IsMin u}.toFinite).mpr P.minimal)
  · let f : Unit ⊕ Rest P → P.carrier := Sum.elim (fun _ => P.mark) Subtype.val
    have hb : Function.Bijective f := by
      constructor
      · rintro (a|i) (b|j) h
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · exact (j.property h.symm).elim
        · exact (i.property h).elim
        · exact congrArg Sum.inr (Subtype.ext h)
      · intro x
        by_cases h : x = P.mark
        · exact ⟨.inl (),h.symm⟩
        · exact ⟨.inr ⟨x,h⟩,rfl⟩
    have hm : Monotone f := by
      rintro (a|i) (b|j) h
      · exact le_rfl
      · exact (Sum.not_inl_le_inr h).elim
      · exact (Sum.not_inr_le_inl h).elim
      · exact (show i ≤ j from Sum.inr_le_inr_iff.mp h)
    apply (extension_mono (Equiv.ofBijective f hb) hm).trans
    rw [linearExtensionCount_sum,linearExtensionCount_of_subsingleton Unit,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_unit,
      card_rest, Nat.choose_one_right, mul_one]
    have := Gadget.size_pos P
    rw [show 1 + (size P - 1) = size P by omega]
    exact le_rfl

theorem ratio_bounds (P : Marked) : 1 ≤ ratio P ∧ ratio P ≤ (size P : ℚ) := by
  have h : (0 : ℚ) < deleted P := Nat.cast_pos.mpr (linearExtensionCount_pos (Rest P))
  rw [ratio, le_div_iff₀ h, one_mul, div_le_iff₀ h]
  exact_mod_cast count_bounds P

theorem certificate (P : Marked) :
    ∃ H J : Marked, size H + size J ≤ 2 * (size P + 1) * (1 + Nat.size (count P))^2 ∧
      ratio J / ratio H = ratio P := by
  have h : 0 < deleted P := linearExtensionCount_pos (Rest P)
  obtain ⟨h₁,h₂⟩ := count_bounds P
  obtain ⟨b,hb,hb',hc⟩ := commonDenominator h h₁ h₂
  obtain ⟨H,hH,rH⟩ := realize _ b hb hb'
  obtain ⟨J,hJ,rJ⟩ := realize _ b hb (hb'.trans h₁)
  refine ⟨H,J,by rw [hH,hJ,add_comm]; exact hc,?_⟩
  have hn : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  rw [rH,rJ,div_div_div_cancel_right₀ hn,ratio]

end ChanPak
