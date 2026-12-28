module

public import Joined.Recover.GridLoss
public import Joined.Recover.GridPriceBelow
public import Joined.Recover.LocalizedFamily

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 650000 in
/-- Retain rows with small oscillation on each grid interval and construct
the common price for those rows. -/
theorem filtered_grid_price {a : Parameters} {D S : Family a.n} {J : ℕ} {H ε B : ℝ}
    (loc : LocalizedAt a D S J H) (hShift : Shifted D) (hAdm : Admissible a D)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hε : 0 < ε)
    (hr : 0 < a.r) (hv : 0 < a.ϑ)
    (G : Finset ℕ) (len : ℕ → ℕ)
    (hGrid : ∀ v ≤ a.n, 0 < a.ϑ*|(v : ℝ)-width a J|/(4*a.r)-4*H/a.ϑ ∨
      ∃ j ∈ G, j ≤ v ∧ v-j ≤ len j)
    (hPref : ∀ j ∈ G, j ≤ a.n)
    (hcard₀ : G.card+1 ≤ a.r)
    (hcard : (4*H+2*ε)*(G.card+1 : ℕ) < (a.r : ℝ)*ε)
    (hB' : (G.card : ℝ)*B < S.card)
    (hLocal : ∀ j ∈ G,
      ((S.filter (fun X => ∃ y : Fin (len j+1), ε < a.ϑ*
        |centeredAtWidth a X (j+y.val)-centeredAtWidth a X j|)).card : ℝ) ≤ B) :
    ∃ F : Family a.n, F ⊆ S ∧ ((S \ F).card : ℝ) ≤ (G.card : ℝ)*B ∧
      ∃ π : G → ℝ, (∀ j, 0 ≤ π j) ∧ (∑ j, π j)=1 ∧
        ∀ X ∈ F, ∑ j : G, π j*centeredAtWidth a X j.val ≤ 2*ε/a.ϑ := by
  classical
  let P (j : ℕ) (X : Row a.n) := ∃ y : Fin (len j+1), ε < a.ϑ*
    |centeredAtWidth a X (j+y.val)-centeredAtWidth a X j|
  let R := S.filter (fun X => ∃ j ∈ G, P j X)
  let F := S \ R
  have hR : R ⊆ S := filter_subset _ _
  have hLocal' (j : ℕ) (hj : j ∈ G) :
      ((@Finset.filter (Row a.n) (P j) (Classical.decPred (P j)) S).card : ℝ) ≤ B := by
    convert hLocal j hj using 2 <;> try rfl
    apply congrArg card
    ext X
    simp only [mem_filter,P]
  have hLoss : (R.card : ℝ) ≤ (G.card : ℝ)*B := by
    convert grid_bad_rows (D := S) G P hB hLocal' using 2 <;> try rfl
    apply congrArg card
    ext X
    simp only [mem_filter,R]
  have hf : F ⊆ S := sdiff_subset
  have hfne : F.Nonempty := by
    have hh : R.card < S.card := by exact_mod_cast hLoss.trans_lt hB'
    exact sdiff_nonempty.mpr (fun h => (card_le_card h).not_gt hh)
  have hRemove : S \ F = R := by
    ext X
    simp only [mem_sdiff,F]
    constructor
    · rintro ⟨hX,hF⟩
      by_contra hp
      exact hF ⟨hX,hp⟩
    · exact fun h => ⟨hR h,fun hh => hh.2 h⟩
  have hBound : ∀ X ∈ F, ∀ j ∈ G, -(4*H) ≤ a.ϑ*centeredAtWidth a X j := by
    intro X hX j hj
    have hb := loc.barrier X (hf hX) j (hPref j hj)
    have hAbs : 0 ≤ a.ϑ*|(j : ℝ)-width a J|/(4*a.r) := by positivity
    have h := mul_le_mul_of_nonneg_left (show -(4*H/a.ϑ) ≤ centeredAtWidth a X j by
      linarith only [hb,hAbs]) hv.le
    rw [show a.ϑ* -(4*H/a.ϑ)=-(4*H) by field_simp [hv.ne']] at h
    exact h
  have hTest : ∀ v ≤ a.n, (∀ X ∈ F, 0 < centeredAtWidth a X v) ∨
      ∃ j ∈ G, ∀ X ∈ F, -ε ≤ a.ϑ*(centeredAtWidth a X v-centeredAtWidth a X j) := by
    intro v hvN
    rcases hGrid v hvN with hout | ⟨j,hj,hjv,hLen⟩
    · exact Or.inl fun X hX => hout.trans_le (loc.barrier X (hf hX) v hvN)
    · refine Or.inr ⟨j,hj,fun X hX => ?_⟩
      let y : Fin (len j+1) := ⟨v-j,by omega⟩
      have hh : ¬ P j X := fun h => (mem_sdiff.mp hX).2
        (mem_filter.mpr ⟨hf hX,j,hj,h⟩)
      have h : a.ϑ*|centeredAtWidth a X (j+y.val)-centeredAtWidth a X j| ≤ ε :=
        not_lt.mp (fun h => hh ⟨y,h⟩)
      change a.ϑ*|centeredAtWidth a X (j+(v-j))-centeredAtWidth a X j| ≤ ε at h
      rw [Nat.add_sub_of_le hjv] at h
      have h' := mul_le_mul_of_nonneg_left
        (neg_le_abs (centeredAtWidth a X v-centeredAtWidth a X j)) hv.le
      nlinarith only [h,h']
  have hPrice := grid_prefix_price_below a D F G (hf.trans loc.subset) hfne hShift hAdm hr hv
    (4*H) ε (by positivity) hε hcard₀ hcard hBound hTest
  exact ⟨F,hf,by rwa [hRemove],hPrice⟩

end Window.Recover
