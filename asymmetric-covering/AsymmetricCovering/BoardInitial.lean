module
public import AsymmetricCovering.BoardWorld
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096

/-! Ye Lemma 10, global O(N M) estimate, uniform in the short alphabet. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Iˣ] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) (W : Finset K)

def C₁ (m r : ℕ) :=
  (m:ℝ)^2 * (2 * ((r:ℝ)^2 + ((r:ℝ)+1)^2)) + 2 * ((lineCost r:ℝ) + ((r:ℝ)+1)^2)
def energyCost (m r : ℕ) := (1 + (m:ℝ) * r) * (C₁ m r + (m:ℝ)^2)

omit [Fintype I] [DecidableEq I] [Field K] [Fintype K] in
theorem target_fiber [DecidableEq K] (k : K) :
    (univ.filter fun u : Choice I W => u.2.val = k).card ≤ Fintype.card Iˣ := by
  apply le_trans (card_le_card_of_injOn Prod.fst (t := univ) (fun x _ => mem_univ _) ?_) card_univ.le
  intro u hu v hv he
  exact Prod.ext he (Subtype.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))

omit [Fintype I] [DecidableEq I] [Field K] in
theorem choice_card :
    Fintype.card (Choice I W) ≤ Fintype.card Iˣ * Fintype.card K := by
  rw [Fintype.card_prod,Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (card_le_univ W)

def capSize (I K : Type) [Field I] [Fintype Iˣ] [Fintype K] :=
  Fintype.card Iˣ * Fintype.card K

theorem system_cap (s : Draw F I K U) (v : Nodes F I K U (Choice I W)) :
    (T.system W (capSize I K) s).deg v ≤ (Fintype.card Iˣ:ℝ) * Fintype.card K := by
  have hk : Fintype.card K ≤ capSize I K :=
    Nat.le_mul_of_pos_left _ Fintype.card_pos
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  apply le_trans _ ((T.secondWeb U).degree_cap (capSize I K) (choice_card W (I := I))
    (fun a l => (fiber_le T.frame a l).trans hk) v)
  exact card_le_card fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩

theorem system_energy
    (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
    (l : Bool → ℝ) (hl : ∑ u, l u = 1)
    (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ b u, 0 ≤ t b u) (hn'' : ∀ u, 0 ≤ l u)
    (q β : ℝ) (hq : ∀ b, p b true = q)
    (hb : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β)
    (hd : rate (Fintype.card (Dir F I)) q β ∈ Set.Icc (0:ℝ) 1)
    (hd' : lineRate (Fintype.card (Dir F I)) q β (l true) ∈ Set.Icc (0:ℝ) 1)
    (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ Fintype.card K)
    (he : |W.card * rate (Fintype.card (Dir F I)) q β - D| ≤ 1)
    (he' : |Fintype.card K * lineRate (Fintype.card (Dir F I)) q β (l true) -
      Fintype.card Iˣ * D| ≤ 1) :
    (∑ s, world p t l s * (T.system W (capSize I K) s).energy (Fintype.card Iˣ * D)) ≤
      energyCost (Fintype.card Iˣ) (Fintype.card (Dir F I)) *
        Fintype.card (Point I K U) * Fintype.card K := by
  let r := Fintype.card (Dir F I)
  let m := Fintype.card Iˣ
  have hM : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hbig : ((r:ℝ)+1)^2 ≤ ((r:ℝ)+1)^2 * Fintype.card K :=
    le_mul_of_one_le_right (sq_nonneg _) hM
  refine aggregate T.frame (fun u : Choice I W => u.2.val) (T.system W (capSize I K))
    (world p t l) (world_nonneg p t l hn hn' hn'') (world_sum p hp t ht l hl)
    (0,1) m (target_fiber W) (choice_card W) (fun _ => filter_subset _ _) _
    (C₁ m r) (by positivity) (mul_le_mul_of_nonneg_left hD' (Nat.cast_nonneg _))
    (by unfold C₁; positivity) (T.system_cap W) ?_ ?_
  · intro x hx
    refine (T.world_point W p hp t ht l hl hn hn' hn'' q β hq hb _ x hx hd D he).trans ?_
    unfold C₁
    rw [add_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [mul_assoc,mul_assoc,add_mul,mul_comm ((r:ℝ)^2)]
    have hw := card_le_univ W
    gcongr
  · intro u a x hx hw
    refine (T.world_line W p hp t ht l hl hn hn' hn'' q β hq hb _ x u a hx hw hd' _ he').trans ?_
    unfold C₁
    rw [add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [mul_assoc,add_mul,mul_comm (lineCost r:ℝ)]
    gcongr

end
end AsymmetricCovering.Geometry.Tower
