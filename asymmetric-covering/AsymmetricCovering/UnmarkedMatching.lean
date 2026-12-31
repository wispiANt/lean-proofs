module
public import AsymmetricCovering.UnmarkedEnergy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option synthInstance.maxSize 4096

/-! The first matching uses only reservations, marks and the fresh offers.
The long field is quantified after the offer count is fixed. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]

def missed (F : Frame I A K) (W : Finset K) (s : ℕ) (z : Draw I K) : ℝ :=
  Board.mean univ (s * Fintype.card (Pt I K))
    ((offers F W z).unmatched (live F W z) (fun _ => ()))

theorem system_matching (I A : Type) [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (a₀ : A) (c ξ : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (hξ : 0 < ξ) :
    ∃ s : ℕ, 0 < s ∧ ∃ threshold : ℝ,
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (F : Frame I A K) (W : Finset K)
      (p : Space I K → Bool → ℝ) (_ : ∀ b, ∑ u, p b u = 1)
      (l : Bool → ℝ) (_ : ∑ u, l u = 1)
      (_ : ∀ b u, 0 ≤ p b u) (_ : ∀ u, 0 ≤ l u)
      (q : ℝ) (_ : ∀ b, p b false = q)
      (T : ℕ) (_ : ∀ a, (others F a).card + T = Fintype.card A),
      let r := Fintype.card A
      let d := Fintype.card K
      let n := Fintype.card (Pt I K)
      |W.card * q ^ pairs F - c * d| ≤ 1 →
      l false * q ^ (pairs F + T - 1) = c →
      0 < n → 2*(r:ℝ) ≤ n → threshold ≤ d → (d:ℝ) ≤ (1 + (r:ℝ))*n →
      (∑ z, law p l z * missed F W s z) ≤ ξ*n := by
  let r := Fintype.card A
  let H := 1 + (r:ℝ)
  have hr : 0 < r := Fintype.card_pos_iff.mpr ⟨a₀⟩
  obtain ⟨s,hs,D,Q,_,h⟩ := Offers.local_matching r 0 hr H c (energyCost r) ξ
    (by unfold H; positivity) hc hc' hξ
  refine ⟨s,hs,D,?_⟩
  intro K _ _ _ F W p hp l hl hn hn' q hq T hT _ d n he he' hN hR hD hC
  have hw : Fintype.card W ≤ d := target_card W
  have hd : 0 < d := Fintype.card_pos
  refine (h _ _ _ _ _ univ n d (law p l) (offers F W) (live F W) (fun _ _ => ())
    (nonnegative p l hn hn') (normalized p hp l hl) hN hR hd hD
    (Web.pool_card d hw) ?_ ?_ ?_ ?_ ?_).1
  · exact fun z => first_scale F (reservations z) (marks z) (fun w : W => w.val)
      d H hd hN hw le_rfl hR hC le_rfl
  · exact system_energy F W a₀ p hp l hl hn hn' q hq hT (c*d) (by positivity)
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hc') he
      (by rw [he',mul_comm]; simp [d])
  · rintro z (⟨x,w⟩|i) _ <;> exact le_rfl
  · intro z e _
    rcases e with ⟨x,w⟩|i
    · exact ((lineWeb F I).size (p := Web.pad (Pt I K) W d) x w).le
    · exact Nat.zero_le _
  · exact fun z v => (lineWeb F I).degree_cap d hw (fiber_le F) v

end
end AsymmetricCovering.Geometry.First
