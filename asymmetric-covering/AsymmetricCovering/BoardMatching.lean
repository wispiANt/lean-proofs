module
public import AsymmetricCovering.BoardInitial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000

/-! A uniform conclusion for the second matching. The degree ratio is
fixed before either the long field or the short alphabet is chosen. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section

theorem system_matching (F I : Type) [Field F] [Field I] [DecidableEq I]
    [Fintype I] [Fintype Iˣ] [Fintype Fˣ]
    (c ξ : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (hξ : 0 < ξ) :
    ∃ s : ℕ, 0 < s ∧ ∃ threshold Q : ℝ, 0 < Q ∧
    ∀ (K U : Type) [Field K] [Fintype K] [Fintype U]
      (T : Tower F I K) (W : Finset K)
      (p : Space I K → Bool → ℝ) (_ : ∀ b, ∑ u, p b u = 1)
      (t : I × K → Set (Fˣ × U) → ℝ) (_ : ∀ b, ∑ u, t b u = 1)
      (l : Bool → ℝ) (_ : ∑ u, l u = 1)
      (_ : ∀ b u, 0 ≤ p b u) (_ : ∀ b u, 0 ≤ t b u) (_ : ∀ u, 0 ≤ l u)
      (q β : ℝ) (_ : ∀ b, p b true = q)
      (_ : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β),
      let r := Fintype.card (Dir F I)
      let m := Fintype.card Iˣ
      let d := capSize I K
      let n := Fintype.card (Point I K U)
      let o := fun z : Draw F I K U => T.secondOffers (seed W z) U d
      let S := fun z : Draw F I K U => T.liveSet (seed W z) z.2.2
      rate r q β ∈ Set.Icc (0:ℝ) 1 →
      lineRate r q β (l true) ∈ Set.Icc (0:ℝ) 1 →
      |W.card * rate r q β - c * Fintype.card K| ≤ 1 →
      lineRate r q β (l true) = m*c →
      0 < n → 2*(r:ℝ) ≤ n → threshold ≤ d → (d:ℝ) ≤ (1 + (m:ℝ)*r)*n →
      (∑ z, world p t l z * Board.mean univ (s*n) ((o z).unmatched (S z) z.2.2)) ≤ ξ*n ∧
      (∀ z v, Board.mean univ (s*n) (fun es => (((o z).queries es {v}).card : ℝ)) ≤ Q) ∧
      (∀ z v es u u', (∀ b ∈ (o z).queries es {v}, u b = u' b) →
          (o z).run u es v = (o z).run u' es v) := by
  let r := Fintype.card (Dir F I)
  let m := Fintype.card Iˣ
  let H := 1 + (m:ℝ)*r
  obtain ⟨s,hs,D,Q,hQ,h⟩ := Offers.local_matching r r Fintype.card_pos H c (energyCost m r) ξ
    (by unfold H; positivity) hc hc' hξ
  refine ⟨s,hs,D,Q,hQ,?_⟩
  intro K U _ _ _ T W p hp t ht l hl hn hn' hn'' q β hq hb _ _ d n o S hd hd' he he' hN hR hD hC
  change lineRate _ q β (l true) = (Fintype.card Iˣ:ℝ) * c at he'
  have hk : Fintype.card K ≤ d := Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hw : Fintype.card (Choice I W) ≤ d := choice_card W
  have hdpos := lt_of_lt_of_le Fintype.card_pos hk
  refine h _ _ _ _ _ univ n d (world p t l) o S (fun z => z.2.2)
    (world_nonneg p t l hn hn' hn'') (world_sum p hp t ht l hl)
    hN hR hdpos hD (Web.pool_card d hw) ?_ ?_ ?_ ?_ ?_
  · exact fun z => T.second_scale (seed W z) z.2.2 d m H hdpos hN hw hw hk hR hC le_rfl
  · have hu := T.system_energy W p hp t ht l hl hn hn' hn'' q β hq hb hd hd'
      (c * Fintype.card K) (by positivity) (mul_le_of_le_one_left (Nat.cast_nonneg _) hc') he
      (by rw [he']; ring_nf; norm_num)
    have hx : c * d = (m:ℝ) * (c * Fintype.card K) := by
      change c * ((m * Fintype.card K : ℕ):ℝ) = _
      rw [Nat.cast_mul]
      ring
    rw [hx]
    refine hu.trans ?_
    have hpos : 0 ≤ energyCost m r := by unfold energyCost C₁; positivity
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (mul_nonneg hpos (Nat.cast_nonneg _))
  · exact fun z e _ => T.reads_bound (seed W z) d e
  · intro z e _
    rcases e with ⟨x,w⟩|i
    · exact ((T.secondWeb U).size (p := Web.pad (Point I K U) (Choice I W) d) x w).le
    · exact Nat.zero_le _
  · exact fun z v => (T.secondWeb U).degree_cap d hw
      (fun a l => (fiber_le T.frame a l).trans hk) v

end
end AsymmetricCovering.Geometry.Tower
