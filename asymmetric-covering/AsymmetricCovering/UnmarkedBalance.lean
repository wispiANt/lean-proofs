module
public import AsymmetricCovering.UnmarkedTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096

/-! Ye (5.13) to (5.22), with no lower bound on the size of the nonempty
short alphabet. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section

theorem two_dirs (F I : Type) [Field F] [Field I] [Fintype I] [Fintype Fˣ] :
    2 ≤ Fintype.card (Dir F I) := by
  have h : 1 < Fintype.card I := Fintype.one_lt_card
  exact le_trans h
    (Fintype.card_le_of_injective (fun i : I => (i,(1:Fˣ))) (fun _ _ e => congrArg Prod.fst e))

theorem balance (r m : ℕ) (q β ρ α : ℝ) (hr : 2 ≤ r) (ha : α = m*ρ*q*β) :
    lineRate r q β α = m * (ρ * rate r q β) := by
  have hq : q * q^(r/2-1) = q^(r/2) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r/2)]
  have hb : β * β^(r-1) = β^r := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)]
  unfold lineRate rate
  rw [ha,← hq,← hb]
  ring

theorem point_size (I K U : Type) [Field I] [Field K] [DecidableEq I]
    [Fintype I] [Fintype K] [Fintype U] [Nonempty U] :
    Fintype.card K ≤ Fintype.card (Point I K U) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  exact Fintype.card_le_of_injective (fun x : K =>
    (((0:I),fun _ : I => u),fun _ : I => (x,x)))
    (fun _ _ h => congrArg (fun t => (t.2 0).1) h)

theorem reserved_matching (F I : Type) [Field F] [Field I] [DecidableEq I]
    [Fintype I] [Fintype Iˣ] [Fintype Fˣ] (q β ρ ξ : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) 1) (hρ : ρ ∈ Set.Ioc (0:ℝ) 1) (hξ : 0 < ξ) :
    ∃ s : ℕ, 0 < s ∧ ∃ threshold Q : ℝ, 0 < Q ∧
    ∀ (K U : Type) [Field K] [Fintype K] [Fintype U] [Nonempty U]
      (T : Tower F I K) (W : Finset K)
      (p : Space I K → Bool → ℝ) (_ : ∀ b, ∑ u, p b u = 1)
      (t : I × K → Set (Fˣ × U) → ℝ) (_ : ∀ b, ∑ u, t b u = 1)
      (l : Bool → ℝ) (_ : ∑ u, l u = 1)
      (_ : ∀ b u, 0 ≤ p b u) (_ : ∀ b u, 0 ≤ t b u) (_ : ∀ u, 0 ≤ l u)
      (_ : ∀ b, p b true = q)
      (_ : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β),
      let d := capSize I K
      let n := Fintype.card (Point I K U)
      let o := fun z : Draw F I K U => T.secondOffers (seed W z) U d
      let S := fun z : Draw F I K U => T.liveSet (seed W z) z.2.2
      |W.card - ρ * Fintype.card K| ≤ 1 →
      l true = Fintype.card Iˣ*ρ*q*β →
      threshold ≤ Fintype.card K →
      (∑ z, world p t l z * Board.mean univ (s*n) ((o z).unmatched (S z) z.2.2)) ≤ ξ*n ∧
      (∀ z v, Board.mean univ (s*n) (fun es => (((o z).queries es {v}).card : ℝ)) ≤ Q) ∧
      (∀ z v es u u', (∀ b ∈ (o z).queries es {v}, u b = u' b) →
          (o z).run u es v = (o z).run u' es v) := by
  let r := Fintype.card (Dir F I)
  let m := Fintype.card Iˣ
  let R := rate r q β
  let c := ρ*R
  have hr : 2 ≤ r := two_dirs F I
  have hR : 0 < R := mul_pos (pow_pos hq.1 _) (pow_pos hb.1 _)
  have hR' : R ≤ 1 := (mul_le_of_le_one_right (pow_nonneg hq.1.le _)
    (pow_le_one₀ hb.1.le hb.2)).trans (pow_le_one₀ hq.1.le hq.2)
  have hc : 0 < c := mul_pos hρ.1 hR
  have hc' : c ≤ 1 := (mul_le_of_le_one_right hρ.1.le hR').trans hρ.2
  obtain ⟨s,hs,D,Q,hQ,h⟩ := system_matching F I c ξ hc hc' hξ
  refine ⟨s,hs,max D (2*r),Q,hQ,?_⟩
  intro K U _ _ _ _ T W p hp t ht l hl hn hn' hn'' hq' hb' d n o S hw ha hd
  have hm : (Fintype.card K:ℝ) ≤ n := Nat.cast_le.mpr (point_size I K U)
  have hk : (Fintype.card K:ℝ) ≤ d :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  refine h K U T W p hp t ht l hl hn hn' hn'' q β hq' hb' ⟨hR.le,hR'⟩ ?_ ?_
    (balance _ _ _ _ _ _ hr ha) Fintype.card_pos ((le_trans (le_max_right _ _) hd).trans hm)
    ((le_trans (le_max_left _ _) hd).trans hk) ?_
  · have hl' : l true ≤ 1 := by
      simp only [Fintype.sum_bool] at hl
      linarith [hn'' false]
    refine ⟨mul_nonneg (hn'' _) (mul_nonneg (pow_nonneg hq.1.le _) (pow_nonneg hb.1.le _)),?_⟩
    exact (mul_le_of_le_one_right (hn'' _) ((mul_le_of_le_one_right
      (pow_nonneg hq.1.le _) (pow_le_one₀ hb.1.le hb.2)).trans (pow_le_one₀ hq.1.le hq.2))).trans hl'
  · rw [show c = ρ * R from rfl,mul_right_comm ρ R,← sub_mul,abs_mul,
      abs_of_nonneg hR.le]
    exact (mul_le_of_le_one_right (abs_nonneg _) hR').trans hw
  · change ((m * Fintype.card K : ℕ):ℝ) ≤ (1 + (m:ℝ)*r)*n
    rw [Nat.cast_mul]
    have hm' : (m:ℝ) ≤ 1 + (m:ℝ)*r := by
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ r))
    exact mul_le_mul hm' hm (Nat.cast_nonneg _) (by positivity)

end
end AsymmetricCovering.Geometry.Tower
