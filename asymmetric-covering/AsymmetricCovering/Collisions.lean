module
public import AsymmetricCovering.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Duplicate losses are charged to ordered pairs of marks. This costs
at most twice the term for unordered pairs in Ye (5.26). -/
public section
namespace AsymmetricCovering
open Finset
open scoped Classical
variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem collision_charge (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (m : Ω → Finset I)
    (r : Ω → ℕ) (hr : ∀ z, r z ≤ max 1 (m z).card) (q : ℝ)
    (hq : ∀ i j : I, i ≠ j →
      (∑ z, p z * (if i ∈ m z ∧ j ∈ m z then (1:ℝ) else 0)) ≤ q^2) :
    (∑ z, p z * ((r z - 1 : ℕ):ℝ)) ≤ (Fintype.card I:ℝ)^2 * q^2 := by
  classical
  let W := fun z i j => if i ≠ j ∧ i ∈ m z ∧ j ∈ m z then (1:ℝ) else 0
  have localBound (z : Ω) : ((r z - 1 : ℕ):ℝ) ≤ ∑ i, ∑ j, W z i j := by
    by_cases h : r z ≤ 1
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold W; split <;> norm_num
    have hle : r z ≤ (m z).card := (le_max_iff.mp (hr z)).resolve_left h
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (m z).card)
    have hs : univ.filter (fun j => i ≠ j ∧ i ∈ m z ∧ j ∈ m z) = (m z).erase i := by
      ext j
      simp [hi,ne_comm]
    apply le_trans _ (single_le_sum (f := fun i => ∑ j, W z i j)
      (fun _ _ => sum_nonneg fun _ _ => by unfold W; split <;> norm_num) (mem_univ i))
    unfold W
    rw [sum_boole,hs,card_erase_of_mem hi]
    exact Nat.cast_le.mpr (by omega)
  have hpair (i j : I) : (∑ z, p z * W z i j) ≤ q^2 := by
    by_cases he : i = j
    · simpa [W,he] using sq_nonneg q
    simpa [W,he] using hq i j he
  calc
    _ ≤ ∑ z, p z * ∑ i, ∑ j, W z i j :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (localBound z) (hp z)
    _ = ∑ i, ∑ j, ∑ z, p z * W z i j := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _i : I, ∑ _j : I, q^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = _ := by rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,sq (Fintype.card I:ℝ), mul_assoc]

namespace Geometry.Tower
variable {F J K U : Type} [Field F] [Field J] [Field K] [AddCommGroup U]
  [DecidableEq J] [Fintype J] [Fintype Fˣ]
variable (T : Tower F J K)

theorem regular_excess (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (q : ℝ)
    (R : Ω → Tables F J K U) (S : Ω → Finset (Action F J K U))
    (h : J) (z : Space J K) (c : J → U) (δ : Fˣ) (out : Color J K U)
    (hz : regular T.frame z out.2.1)
    (hd : ∀ ω, ∀ e ∈ S ω, e.1.2 = δ)
    (hr : ∀ ω, ∀ e ∈ S ω, T.original (R ω) h z c e out ∨
      ∃ a, T.other (R ω) h z c e out a)
    (joint : ∀ u v : Space J K, u ≠ v →
      (∑ ω, p ω * (if (R ω).marked out.1 u ∧ (R ω).marked out.1 v then (1:ℝ) else 0)) ≤ q^2) :
    (∑ ω, p ω * (((S ω).card - 1 : ℕ) : ℝ)) ≤ (Fintype.card (Dir F J):ℝ)^2*q^2 := by
  classical
  let b := T.indicated (out.1-h) δ
  let m := fun ω => univ.filter fun a : Dir F J =>
    a.1 ≠ b.1 ∧ (R ω).marked out.1 (mark T.frame a b z out.2.1)
  refine collision_charge p hp m (fun ω => (S ω).card)
    (fun ω => records_bound (S ω) (hd ω) (hr ω)) q ?_
  intro a g hag
  by_cases ha : a.1 = b.1
  · simpa [m,ha] using sq_nonneg q
  by_cases hg : g.1 = b.1
  · simpa [m,hg] using sq_nonneg q
  have hn : mark T.frame a b z out.2.1 ≠ mark T.frame g b z out.2.1 := by
    intro he
    rcases mark_unique T.frame (a := a) (b := b) (g := g) (l := b) ha hg hz he with h1|h2
    · exact hag h1.1
    · exact ha (congrArg Prod.fst h2.1)
  simpa [m,ha,hg] using joint _ _ hn

end Geometry.Tower
end AsymmetricCovering
