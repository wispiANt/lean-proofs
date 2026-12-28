module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Joined.Recover.LocalWidths
public import Joined.Recover.PrefixPrice
public import Joined.Recover.PrefixRoundingBelow

@[expose] public section

open Finset

namespace Window.Recover

/-- The grid price exists with a common lower bound on the rescaled
grid scores. Upward rounding avoids an upper bound on those scores. -/
theorem grid_prefix_price_below (a : Parameters) (D S : Family a.n) (G : Finset ℕ)
    (hS : S ⊆ D) (hne : S.Nonempty) (hShift : Shifted D) (hAdm : Admissible a D)
    (hr : 0 < a.r) (hv : 0 < a.ϑ) (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε)
    (hcard₀ : G.card+1 ≤ a.r)
    (hcard : (A+2*ε)*(G.card+1 : ℕ) < (a.r : ℝ)*ε)
    (hBound : ∀ X ∈ S, ∀ j ∈ G, -A ≤ a.ϑ*centeredAtWidth a X j)
    (hGrid : ∀ v ≤ a.n, (∀ X ∈ S, 0 < centeredAtWidth a X v) ∨
      ∃ j ∈ G, ∀ X ∈ S, -ε ≤ a.ϑ*(centeredAtWidth a X v-centeredAtWidth a X j)) :
    ∃ π : G → ℝ, (∀ j, 0 ≤ π j) ∧ (∑ j, π j)=1 ∧
      ∀ X ∈ S, ∑ j : G, π j*centeredAtWidth a X j ≤ 2*ε/a.ϑ := by
  classical
  letI : Nonempty S := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let f (X : S) (j : G) := a.ϑ*centeredAtWidth a X j
  rcases prefix_price_alternative f (2*ε) with ⟨π,hπ,hπsum,hScore⟩ | ⟨x,hx,habove⟩
  · refine ⟨π,hπ,hπsum,fun X hX => (le_div_iff₀ hv).mpr ?_⟩
    have h := hScore ⟨X,hX⟩
    convert h using 1
    simp only [f,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  · obtain ⟨rows,hrows⟩ := round_prefix_above f hx A (2*ε) hA (by positivity)
      (fun X j => hBound X X.2 j j.2) habove a.r (by simpa using hcard₀)
    have hLarge (j : G) : (a.r : ℝ)*ε < ∑ i, f (rows i) j := by
      have h := hrows j
      rw [Fintype.card_coe] at h
      nlinarith only [h,hcard]
    obtain ⟨v,hvN,hW⟩ := centered_witness a D hr hShift hAdm
      (fun i => (rows i).1) (fun i => hS (rows i).2)
    rcases hGrid v hvN with hout | ⟨j,hj,hnear⟩
    · have h : 0 < ∑ i : Fin a.r, centeredAtWidth a (rows i).1 v :=
        sum_pos (fun i _ => hout (rows i).1 (rows i).2)
          (Finset.univ_nonempty_iff.mpr ⟨⟨0,hr⟩⟩)
      exact False.elim (h.not_ge hW)
    · have hh := sum_le_sum (s := (univ : Finset (Fin a.r)))
        (fun i _ => hnear (rows i).1 (rows i).2)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sub,sum_sub_distrib,← mul_sum] at hh
      have h := hLarge ⟨j,hj⟩
      simp only [f,← mul_sum] at h
      have h0 := mul_nonpos_of_nonneg_of_nonpos hv.le hW
      exfalso
      linarith only [hh,h,h0]

end Window.Recover
