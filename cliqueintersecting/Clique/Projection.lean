module
public import Clique.ProjBound
@[expose] public section
noncomputable section
open Finset
namespace Clique
namespace Proj
variable {E I : Type} [DecidableEq E] [Fintype E] [Fintype I] (C : I → Finset E)

def seed (m : ℕ) (S : Finset E) : ℝ := (if S = ∅ then 2^m else 0) - 1

lemma padd (x y : Finset E → ℝ) : P C (x + y) = P C x + P C y := by
  ext; simp [P, mul_add, sum_add_distrib]

def op : U C →ₗ[ℝ] U C where
  toFun y := ⟨P C y, pmem C y y.property⟩
  map_add' x y := Subtype.ext (padd C x y)
  map_smul' a x := by
    apply Subtype.ext
    change P C (a • x.val) = a • P C x.val
    ext; simp [P, mul_left_comm, mul_sum]

/-- Solve on the subspace of functions whose sums over the individual cubes vanish. -/
lemma solve [Nonempty I] (m d : ℕ) (hm : 4 ≤ m) (hc : ∀ i, (C i).card = m)
    (hd : ∀ i j, i ≠ j → m + d ≤ (C i ∪ C j).card)
    (he : 4 * (Fintype.card I)^3 * m^5 ≤ 2^d) :
    ∃ y : Finset E → ℝ, P C (seed m + y) = y ∧ ∀ R, |y R| ≤ 2 / (m : ℝ)^5 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ)^5 := by
    have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
    exact le_trans (by norm_num : (2 : ℝ) ≤ 4^5) (pow_le_pow_left₀ (by norm_num) h _)
  have hj : Function.Injective ⇑(LinearMap.id - op C : U C →ₗ[ℝ] U C) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have hy' : y.val = P C y := congrArg Subtype.val (sub_eq_zero.mp
      (show y - op C y = 0 from hy))
    obtain ⟨S, _, hs⟩ := exists_max_image univ (fun R => |y.val R|) univ_nonempty
    have h : ctrl m y.val |y.val S| := by
      intro R
      exact (hs R (mem_univ _)).trans (le_add_of_nonneg_right (by split <;> positivity))
    have ht := bound C hc hd he y y.property (abs_nonneg _) h S
    rw [← hy'] at ht
    apply Subtype.ext
    funext R
    change y.val R = 0
    apply abs_eq_zero.mp
    exact le_antisymm ((hs R (mem_univ _)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hm' (abs_nonneg (y.val S))])) (abs_nonneg _)
  have hz : seed m ∈ U C := by
    intro i
    simp [seed, sum_sub_distrib, hc]
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hj (op C ⟨_, hz⟩)
  have hy' : P C (seed m + y.val) = y.val := by
    rw [padd]
    exact (sub_eq_iff_eq_add.mp (show y.val - P C y = P C (seed m) from
      congrArg Subtype.val hy)).symm
  refine ⟨y, hy', ?_⟩
  obtain ⟨S, _, hs⟩ := exists_max_image univ (fun R => |y.val R|) univ_nonempty
  have h : ctrl m (seed m + y.val) (1 + |y.val S|) := by
    intro R
    refine (abs_add_le _ _).trans ((add_le_add le_rfl (hs R (mem_univ _))).trans ?_)
    unfold seed
    split
    · have hl := abs_sub ((2 : ℝ)^m) 1
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2^m), abs_one] at hl
      nlinarith [show 0 ≤ (2 : ℝ)^m * |y.val S| by positivity]
    · simp
  have ht := bound C hc hd he _ ((U C).add_mem hz y.property)
    (by positivity : 0 ≤ 1 + |y.val S|) h S
  rw [hy'] at ht
  intro R
  refine (hs R (mem_univ _)).trans ((le_div_iff₀ (by linarith : (0 : ℝ) < (m : ℝ)^5)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hm' (abs_nonneg (y.val S))]

end Proj
open Proj

/-- Interpolate the prescribed small coefficients while killing all Walsh sums indexed by supersets of patterns. -/
lemma finiteModel {E I : Type} [DecidableEq E] [Fintype E] [Fintype I] [Nonempty I]
    (C : I → Finset E) (m d : ℕ) (hm : 4 ≤ m) (hc : ∀ i, (C i).card = m)
    (hd : ∀ i j, i ≠ j → m + d ≤ (C i ∪ C j).card)
    (he : 4 * (Fintype.card I)^3 * m^5 ≤ 2^d) :
    ∃ f : Finset E → ℝ, (∀ S, small C S → f S = value m S.card) ∧
      (∀ S, ¬ small C S → |f S| ≤ 2 / (m : ℝ)^5) ∧
      ∀ T, (∃ i, C i ⊆ T) → walsh f T = 0 := by
  obtain ⟨y, hy, hb⟩ := solve C m d hm hc hd he
  let g := mask C (seed m + y)
  refine ⟨fun S => (g S - y S) * (-1)^S.card, ?_, ?_, ?_⟩
  · intro S hs
    simp only [g, mask, ite_eq_left ((memB C S).mpr hs), Pi.add_apply, add_sub_cancel_right,
      seed, value, card_eq_zero]
    split
    · subst S; simp
    · ring
  · intro S hs
    simpa [g, mask, (mt (memB C S).mp hs), abs_mul, abs_pow] using hb S
  · rintro T ⟨i, hi⟩
    have ht : univ \ T ∈ A C := by
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_powerset.mpr ?_⟩
      intro x hx; simp at *; grind
    have hg : walsh y (univ \ T) = walsh g (univ \ T) :=
      (congrArg (fun u => walsh u (univ \ T)) hy.symm).trans (masked C _ _ ht)
    have hchi (S : Finset E) : (-1 : ℝ)^S.card * chi T S = chi (univ \ T) S := by
      have hh : S.card = ((univ \ T) ∩ S).card + (T ∩ S).card := by
        rw [show (univ \ T) ∩ S = S \ (T ∩ S) by ext; simp; grind,
          card_sdiff_add_card_eq_card (inter_subset_right)]
      unfold chi
      rw [hh, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      _ = ∑ S, (g S - y S) * chi (univ \ T) S := by
        unfold walsh
        exact sum_congr rfl fun S _ => by rw [mul_assoc, hchi]
      _ = walsh g (univ \ T) - walsh y (univ \ T) := by
        simp [walsh, sub_mul, sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hg.symm
end Clique
