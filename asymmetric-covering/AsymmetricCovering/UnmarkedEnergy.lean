module
public import AsymmetricCovering.UnmarkedWorld
import Mathlib.Tactic.Positivity
set_option synthInstance.maxSize 4096

/-! Ye Lemma 7, O(N₀ M) initial energy. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]
variable (F : Frame I A K) (W : Finset K)

def lossBound (r : ℕ) := (r+r*r) * (r+r*r) + 1
def vertexCost (r : ℕ) := 2 * ((lossBound r:ℝ) + ((r:ℝ)+1)^2)
def energyCost (r : ℕ) := (1 + (r:ℝ)) * (vertexCost r + 1)

omit [DecidableEq A] [Fintype I] [Field K] [DecidableEq K] [Fintype K] in
theorem loss_le : loss F ≤ lossBound (Fintype.card A) := by
  have h := (Nat.div_le_self (ordered F).card 2).trans (card_le_univ _)
  rw [Fintype.card_prod] at h
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)) _

omit [Field K] [Fintype K] in
theorem target_fiber (k : K) : (univ.filter fun w : W => w.val = k).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  exact Subtype.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

omit [Field K] [DecidableEq K] in
theorem target_card : Fintype.card W ≤ Fintype.card K := by
  rw [Fintype.card_coe]
  exact card_le_univ W

theorem system_cap (s : Draw I K) (v : LV I I A K W) :
    (system F W s).deg v ≤ (Fintype.card K:ℝ) := by
  apply Nat.cast_le.mpr
  apply le_trans _ ((lineWeb F I).degree_cap (Fintype.card K) (target_card W)
    (fiber_le F) v)
  exact card_le_card fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩

theorem system_energy (a₀ : A)
    (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (l : Bool → ℝ) (hl : ∑ u, l u = 1)
    (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ u, 0 ≤ l u)
    (q : ℝ) (hq : ∀ b, p b false = q)
    {T : ℕ} (hT : ∀ a, (others F a).card + T = Fintype.card A)
    (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ Fintype.card K)
    (he : |W.card * q ^ pairs F - D| ≤ 1)
    (he' : |Fintype.card K * (l false * q ^ (pairs F + T - 1)) - D| ≤ 1) :
    (∑ s, law p l s * (system F W s).energy D) ≤
      energyCost (Fintype.card A) * Fintype.card (Pt I K) * Fintype.card K := by
  let r := Fintype.card A
  have hM : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hbig : ((r:ℝ)+1)^2 ≤ ((r:ℝ)+1)^2 * Fintype.card K :=
    le_mul_of_one_le_right (sq_nonneg _) hM
  have hv : Fintype.card W ≤ 1*Fintype.card K := by simpa using target_card W
  have hu := aggregate F (fun w : W => w.val) (system F W) (law p l)
    (nonnegative p l hn hn') (normalized p hp l hl) a₀ 1 (target_fiber W) hv
    (fun _ => filter_subset _ _) D (vertexCost r) hD (by simpa using hD')
    (by unfold vertexCost; positivity) (fun s v => by simpa using system_cap F W s v)
  simp only [Nat.cast_one,one_mul,one_pow] at hu
  apply hu
  · intro x hx
    refine (world_point F W p hp l hl hn hn' q hq x hx D he).trans ?_
    unfold vertexCost
    rw [mul_assoc,add_mul]
    have hb : (W.card:ℝ) ≤ (lossBound r:ℝ) * Fintype.card K :=
      (Nat.cast_le.mpr (card_le_univ W)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by
          exact_mod_cast (Nat.succ_pos _ : 0 < lossBound r)))
    gcongr
  · intro w a x hx hw
    refine (world_line F W p hp l hl hn hn' q hq x w a hx hw (hT a) D he').trans ?_
    unfold vertexCost
    rw [mul_assoc,add_mul,mul_comm (lossBound r:ℝ)]
    have hb := loss_le F
    gcongr

end
end AsymmetricCovering.Geometry.First
