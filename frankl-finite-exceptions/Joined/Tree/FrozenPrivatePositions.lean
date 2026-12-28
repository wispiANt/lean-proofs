module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import Joined.Tree.PrivateBlockGeometry
public import Joined.Tree.PrivateThresholds

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A right recipient reads its central block from the end nearest
the other side's reflected order, then reads its own fresh reserve. -/
def privateSuffixPositionBlock (m stop fresh base count : ℕ) : Row m :=
  privatePositionBlock m (stop-min base count) fresh base count

/-- The frozen right row and the reserved private row have the same
size. Their positional discrepancy is bounded by the displacement
of the aggregate end and twice the number of fresh reads. -/
theorem private_suffix_read_distance {m : ℕ} (stop fresh base count movedEnd : ℕ)
    (hbase : base ≤ stop) (hmoved : count ≤ movedEnd)
    (hsep : stop+base ≤ fresh+min base count) (hfresh : fresh+(count-base) ≤ m)
    (hroom : stop+(count-base) ≤ m) (hmove : movedEnd ≤ m) :
    let X := privateSuffixPositionBlock m stop fresh base count
    let Y := orderInterval (Function.Embedding.refl (Fin m)) (movedEnd-count) count
    X ∈ slice m count ∧ Y ∈ slice m count ∧
      (X \ Y).card ≤ 2*(count-base)+((stop-movedEnd)+(movedEnd-stop)) := by
  intro X Y
  have h₀ : stop-min base count+base ≤ fresh := by omega
  have h₁ : stop-min base count+count ≤ m := by omega
  have h₂ : movedEnd-count+count ≤ m := by omega
  obtain ⟨hX,hY,hΔ⟩ := private_block_read_distance (stop-min base count) fresh base count (movedEnd-count)
    h₀ hfresh h₁ h₂
  refine ⟨hX,hY,hΔ.trans ?_⟩
  by_cases hbc : base ≤ count
  · rw [min_eq_left hbc]
    omega
  · rw [min_eq_right (by omega)]
    omega

/-- At a split of a frozen pair, the private right recipient can be
read in its own central suffix and reserve. The two row tests have
an explicit exchange cost for moving the aggregate end. -/
theorem private_suffix_two_part_rank_test {m N k l : ℕ}
    (s t a b s' t' K g : ℕ)
    (hK : K ≤ s) (hg : g ≤ t) (hk₁ : k ≤ s') (hl₁ : l ≤ t')
    (hsi : s+K ≤ a+min K k) (hso : t+g ≤ b+min g l)
    (hai : a+(k-K) ≤ m) (hao : b+(l-g) ≤ N)
    (hsi' : s+(k-K) ≤ m) (hso' : t+(l-g) ≤ N) (hroom₁ : s' ≤ m) (hroom₂ : t' ≤ N)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hk : 0 < k) (hl : 0 < l)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hd : ρ*m ≤ (m : ℝ)-k) (he : η*N ≤ (N : ℝ)-l)
    (f : Row m → Row N → ℝ)
    (hbound : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hshift₁ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ x ∈ X, ∀ y ∉ X, x < y →
      f X Y ≤ f (rightShift X x y) Y)
    (hshift₂ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ x ∈ Y, ∀ y ∉ Y, x < y →
      f X Y ≤ f X (rightShift Y x y)) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      |f (π.1 • privateSuffixPositionBlock m s a K k) (π.2 • privateSuffixPositionBlock N t b g l) -
        f (orderInterval π.1.toEmbedding (s'-k) k) (orderInterval π.2.toEmbedding (t'-l) l)|) ≤
      ((2*(k-K)+((s-s')+(s'-s)) : ℕ) : ℝ)*(2*Real.sqrt 2/(ρ*Real.sqrt k)) +
      ((2*(l-g)+((t-t')+(t'-t)) : ℕ) : ℝ)*(2*Real.sqrt 2/(η*Real.sqrt l)) := by
  obtain ⟨hX,hX',hI⟩ := private_suffix_read_distance s a K k s' hK hk₁ hsi hai hsi' hroom₁
  obtain ⟨hY,hY',hO⟩ := private_suffix_read_distance t b g l t' hg hl₁ hso hao hso' hroom₂
  simp only [interval_using_permutation]
  refine (permuted_product_positions_coupling _ _ _ _ hX hX' hY hY'
    hm hN hk hl (by omega) (by omega) ρ η hρ hη hd he f hbound hshift₁ hshift₂).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hO) (by positivity))

end WindowTree
