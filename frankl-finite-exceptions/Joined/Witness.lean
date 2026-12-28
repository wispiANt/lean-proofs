module

public import Joined.Components
public import Joined.LargeK.Prefix
public import Joined.Window.Defs

@[expose] public section

open Finset
open scoped BigOperators

namespace Diffuse

theorem prefix_witness (a : Window.Parameters) (D : Window.Family a.n)
    (hShift : Window.Shifted D) (hAdm : Window.Admissible a D)
    (X : Fin a.r → Window.Row a.n) (hX : ∀ i, X i ∈ D) :
    ∃ y ≤ a.n, a.t + ∑ i, countPrefix (X i) y ≤ y := by
  have hRight : LargeK.Right D := by
    intro A hA x hx y hxy hy
    exact hShift A x y hA hx hy hxy
  have hUnion : LargeK.UnionBound (a.n - a.t) (fun _ : Fin a.r => D) := by
    intro Y hY
    have ht := hAdm.2 Y hY
    have hcompl : (univ.filter fun x => ∀ i, x ∉ Y i) = (univ.biUnion Y)ᶜ := by
      ext x
      simp
    rw [hcompl, card_compl, Fintype.card_fin] at ht
    have hcard : (univ.biUnion Y).card ≤ a.n := by
      simpa using card_le_univ (univ.biUnion Y)
    omega
  obtain ⟨h, hh, hcost⟩ := LargeK.prefix_of_right (fun _ => hRight) hUnion X hX
  have heq (i : Fin a.r) :
      X i \ LargeK.suffix a.n h = (X i).filter (fun j => j.val < a.n - h) := by
    ext j
    simp only [mem_sdiff, mem_filter, LargeK.mem_suffix]
    constructor <;> rintro ⟨hj, hp⟩ <;> exact ⟨hj, by omega⟩
  simp only [heq] at hcost
  have ht : a.t ≤ a.n := by
    have hin := hAdm.2 X hX
    have hc := card_le_univ (univ.filter fun x => ∀ i, x ∉ X i)
    rw [Fintype.card_fin] at hc
    exact hin.trans hc
  exact ⟨a.n - h, Nat.sub_le _ _, by unfold countPrefix; omega⟩

theorem window_zero_sum_obstruction (a : Window.Parameters) (D : Window.Family a.n)
    (hShift : Window.Shifted D) (hAdm : Window.Admissible a D) (hr : 0 < a.r)
    (p σ H : ℝ) (hp : 1 ≤ (a.r : ℝ) * p) (hH : H < (a.t : ℝ) / a.r)
    (E : Set (Vec a.n)) (hCarrier : ∀ g ∈ E,
      ∃ X ∈ D, ∀ y ≤ a.n, σ * inner ℝ (prefixVec a.n y) g - H ≤ centeredPrefix X p y) :
    ∀ g : Fin a.r → Vec a.n, (∀ i, g i ∈ E) → ∑ i, g i ≠ 0 := by
  apply zero_sum_obstruction D p σ H ((a.t : ℝ) / a.r) E hr hH ?_ hCarrier
  intro X hX
  obtain ⟨y, hy, hcount⟩ := prefix_witness a D hShift hAdm X hX
  refine ⟨y, hy, ?_⟩
  have hcountR : (a.t : ℝ) + ∑ i, (countPrefix (X i) y : ℝ) ≤ y := by exact_mod_cast hcount
  have hrate := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) y)
  have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [centeredPrefix, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [neg_mul, mul_div_cancel₀]
  · nlinarith
  · exact hr'

theorem G4_zero_sum_obstruction (s : Window.Sequence) (hs : s.Base) (i : ℕ)
    (σ H : ℝ) (hH : H < (s.params i).lam) (E : Set (Vec (s.params i).n))
    (hCarrier : ∀ g ∈ E,
      ∃ X ∈ s.family i, ∀ y ≤ (s.params i).n,
        σ * inner ℝ (prefixVec (s.params i).n y) g - H ≤
          centeredPrefix X (s.params i).p y) :
    ∀ g : Fin (s.params i).r → Vec (s.params i).n, (∀ j, g j ∈ E) → ∑ j, g j ≠ 0 := by
  let a := s.params i
  obtain ⟨hValid, _, hu, _, hShift, hAdm, _⟩ := hs.1 i
  have hr : 0 < a.r := by
    exact lt_of_lt_of_le (by decide : 0 < 3) hValid.1
  have hn : 0 < a.n := by
    obtain ⟨_, ht, htd⟩ := hValid
    exact lt_of_lt_of_le (Nat.zero_lt_one.trans_le ht) ((Nat.le_add_right _ _).trans htd)
  have hrp : 1 ≤ (a.r : ℝ) * a.p := by
    have hn' : 0 < (a.n : ℝ) := by exact_mod_cast hn
    have hu' : (a.n : ℤ) ≤ (a.r : ℤ) * a.d := sub_nonneg.mp hu
    have hNat : a.n ≤ a.r * a.d := by exact_mod_cast hu'
    rw [Window.Parameters.p, ← mul_div_assoc, le_div_iff₀ hn', one_mul]
    exact_mod_cast hNat
  exact window_zero_sum_obstruction a (s.family i) hShift hAdm hr a.p σ H hrp hH E hCarrier

end Diffuse
