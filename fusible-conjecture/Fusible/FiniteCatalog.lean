module

public import Fusible.GridTail

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- At each precision, the unchecked parents belong to an explicit bounded interval. -/
def FiniteCatalogChecks : Prop := ∀ (k : ℕ) (q x y : ℚ) (n : ℕ),
  717 < k → EnxLimit.Grid q k → 3073/1024 < q →
  q < 3073/1024 + ((k-717:ℕ):ℚ)/2048 →
  InIv x y q n → IsFusible q → IsFusible (partner x y q n)

theorem finite_checks_iff_catalog : FiniteCatalogChecks ↔ PartnerMembership := by
  constructor
  · intro checks x y q n iv fq
    let k := hmax q
    have g : EnxLimit.Grid q k := Splits.gridF fq le_rfl
    by_cases low : q ≤ 3073/1024
    · exact conj_7_1_first_band _ _ _ _ iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1 low fq iv.2.2.2.2
    by_cases small : k ≤ 717
    · exact conj_7_1_grid_717 iv fq (gUp g small)
    by_cases upper : q < 3073/1024 + ((k-717:ℕ):ℚ)/2048
    · exact checks k q x y n (lt_of_not_ge small) g (lt_of_not_ge low) upper iv fq
    exact conj_7_1_growing_grid iv (k-717) (by rw [show (6146/2048:ℚ)=3073/1024 by norm_num]; exact le_of_not_gt upper) g
      (by have := first_ref_height_lower; omega)
  · intro cat k q x y n _ _ _ _ iv fq
    exact cat _ _ _ _ iv fq

/-- Numerators of occupied points on the grid of exponent k. -/
def GridNumerator (k : ℕ) (i : ℤ) : Prop := IsFusible ((i:ℚ)/2^k)

/-- The dyadic rows of the true fusibles satisfy an exact integer recurrence. -/
theorem grid_numerator_succ {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    GridNumerator (k+1) j ↔ j=0 ∨ ∃ a b : ℤ, GridNumerator k a ∧ GridNumerator k b ∧
      |a-b| < (2:ℤ)^k ∧ j = a+b+2^k := by
  let z : ℚ := (j:ℚ)/2^(k+1)
  have dp : (0:ℚ)<2^k := by positivity
  have zd : 2*z = (j:ℚ)/2^k := by dsimp [z]; rw [pow_succ]; ring
  have grid : EnxLimit.Grid (2*z-1) k := gSub (u := 2*z) (zd.symm ▸ (show EnxLimit.Grid ((j:ℚ)/2^k) k from ⟨j,rfl⟩)) (gOne k)
  constructor
  · intro f
    by_cases zero : j=0
    · exact Or.inl zero
    right
    have nz : z ≠ 0 := by simpa [z] using zero
    obtain ⟨x,y,s,⟨a,ha⟩,⟨b,hb⟩⟩ := (grid_split_iff (lt_of_le_of_ne f.nonneg (Ne.symm nz)) hk grid).mp f
    refine ⟨a,b,by simpa [GridNumerator,← ha] using s.left,by simpa [GridNumerator,← hb] using s.right,?_,?_⟩
    · have leg := s.valid
      rw [ha,hb,← sub_div, abs_div,abs_of_pos dp] at leg
      have h := (div_lt_iff₀ dp).mp leg
      exact_mod_cast (show |(a:ℚ)-b| < (2:ℚ)^k by linarith)
    · have val : 2*z=x+y+1 := by linarith [s.value]
      rw [zd,ha,hb] at val
      have h : (j:ℚ)=(a:ℚ)+b+2^k := by field_simp at val; linarith
      exact_mod_cast h
  · rintro (rfl | ⟨a,b,fa,fb,leg,rfl⟩)
    · simpa [GridNumerator] using IsFusible.zero
    · have real : |(a:ℚ)-b| < (2:ℚ)^k := by exact_mod_cast leg
      have valid : |(a:ℚ)/2^k-(b:ℚ)/2^k| < 1 := by
        rw [← sub_div,abs_div,abs_of_pos dp]; exact (div_lt_iff₀ dp).mpr (by simpa using real)
      convert IsFusible.fuse _ _ fa fb valid using 1
      dsimp [GridNumerator]; push_cast; rw [pow_succ]; field_simp

/-- All nonnegative half-integers are occupied, by iterating self-fusion. -/
theorem grid_numerator_one (j : ℤ) : GridNumerator 1 j ↔ 0 ≤ j := by
  constructor
  · intro f; have := f.nonneg; unfold GridNumerator at f; change 0 ≤ (j:ℚ)/2^1 at this
    exact_mod_cast (show (0:ℚ)≤j by linarith)
  · intro h
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    clear h
    induction n with
    | zero => simpa [GridNumerator] using IsFusible.zero
    | succ m ih =>
      convert IsFusible.fuse _ _ ih ih (by simp) using 1
      dsimp [GridNumerator]; push_cast; ring

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_checks_iff_catalog
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.grid_numerator_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.grid_numerator_one
