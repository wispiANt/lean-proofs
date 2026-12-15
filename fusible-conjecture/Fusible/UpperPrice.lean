-- `UpperPrice`: proves the `Integration` slot UpperPrice.
module

public import Fusible.Integration
public import Fusible.ExactOmegaHeight

@[expose] public section

/-! Let E = ν(U). A strict descent of an
exact-omega U > 2 to the positive edge over 1 loses one height and one depth per step;
at the terminal edge `edge 1 n` (n > 0) the depth is e0 = 3+n ≥ 4 and the height is
2e0+3. Hence E+7 ≤ h(U) ≤ 2E+3.

The descent is the one in `ExactOmegaHeight` (private `omega_exact_tail_height`);
this module repeats its induction keeping only the heights, and uses only public lemmas:
`bottom_one_of_exact_omega` (a bottom that is exact omega and > 2 is over 1),
`edge_one_grid`, `edge_one_height`, `exact_omega_reference`, `interior_grid_step`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.L_upperprice
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section
set_option maxHeartbeats 1200000

private theorem least_unique {x : ℚ} {k m : ℕ} (a : LeastGrid x k) (b : LeastGrid x m) :
    k = m := by
  rcases lt_trichotomy k m with lt | eq | gt
  · exact (b.2 _ lt a.1).elim
  · exact eq
  · exact (a.2 _ gt b.1).elim

/-- Both height bounds for an exact-omega point in (2,P), by strict descent. -/
theorem upper_price {P : ℚ} (ih : IH P) : ∀ {U : ℚ} {E : ℕ}, 2 < U → U < P →
    ExactOmega U → LeastGrid U E → E+7 ≤ hmax U ∧ hmax U ≤ 2*E+3 := by
  suffices aux : ∀ x : {v : ℚ // IsFusible v}, ∀ d, 2 < x.val → x.val < P →
      ExactOmega x.val → LeastGrid x.val d → d+7 ≤ hmax x.val ∧ hmax x.val ≤ 2*d+3 by
    intro x d x2 xP rank grid
    exact aux ⟨x, rank.1 0⟩ d x2 xP rank grid
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro d x2 xP rx gd
    by_cases bot : Theorem6.Bottom x.val
    · -- terminal edge: x = edge 1 n with n > 0, depth 3+n ≥ 4, height 2(3+n)+3
      obtain ⟨v, n, fv, e⟩ := bot
      have one := bottom_one_of_exact_omega rx x2 fv e
      subst v
      have np : 0 < n := by
        by_contra! small
        rw [show n = 0 by omega, Theorem6.edge_zero] at e
        linarith
      rw [e] at xP gd ⊢
      have h := edge_one_height ih np xP gd
      have dn := least_unique gd (edge_one_grid n np)
      omega
    -- strict step: x ↦ r = ref x (base x) (idx x), height and depth each drop by one
    have other : ¬Bottom x.val := by
      rintro ⟨v, w, n, iv, e⟩
      have eq : w = S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
      subst w
      exact bot ⟨v, n, iv.1, by simpa [Theorem6.edge, TheoremC.edge, S] using e⟩
    obtain ⟨fv, v1, lo, hi⟩ := strict_canonical_edges x2.le bot
    let v := base x.val
    let n := idx x.val
    let r := ref x.val v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have rlt : r < x.val := (descent_value iv).2.2.2.2
    obtain ⟨rr, r2⟩ := exact_omega_reference ih fv v1 lo hi xP.le rx
    have step := interior_grid_step x2.le other gd
    have gp : LeastGrid r (d-1) := by simpa only [T_eq iv] using step.2
    have o := rec ⟨r, rr.1 0⟩ rlt (d-1) r2 (rlt.trans xP) rr gp
    change d-1+7 ≤ hmax r ∧ hmax r ≤ 2*(d-1)+3 at o
    have head := (ih x.val x.property xP _ _ _ iv).2
    change hmax x.val = hmax r + 1 at head
    have d0 := step.1
    omega

/-- The `Integration` slot `UpperPrice`, exactly as stated there. -/
theorem UpperPrice_proved : Integration.UpperPrice :=
  fun ih U2 UP rank grid => upper_price ih U2 UP rank grid

end

end FusibleNumber.TheoremC.HeightBridge.EB.L_upperprice

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_upperprice.upper_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_upperprice.UpperPrice_proved
