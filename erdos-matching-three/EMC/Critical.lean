module

public import EMC.Trim
public import EMC.RankTwo
public import EMC.Complement
public import EMC.SwapBounds
public import EMC.Marked
public import EMC.Spectral
public import EMC.Moments
public import EMC.Square

@[expose] public section

/-! The shifted critical case and the all-rank induction. -/

open Finset UniformEMC

namespace EMC

/-- At the two-point density the first two labels cover every member.
The spectral estimates, signed swaps, and marked pair argument all use the
same function on the same uniform layer. -/
theorem exclude_outside {n k : ℕ} (hn : n = 3*k+1) (hk : 3 ≤ k)
    {i j : Fin n} (hi : i.val = 0) (hj : j.val = 1)
    (F : Finset (Finset (Fin n))) (hs : Shifted F) (hu : ∀ X ∈ F, X.card = k)
    (h : NoThree F) (hc : F.card = n.choose k - (n-2).choose k)
    (hd : (dPart F i j).Nonempty) : False := by
  have hN : Fintype.card (Fin n) = 3*k+1 := (Fintype.card_fin n).trans hn
  have hl : k < Fintype.card (Fin n) := by omega
  have hk' : 0 < k := by omega
  let A := layer k (univ : Finset (Fin n))
  let G := ind F
  let L := lin (coeff k G)
  let m := avg A (Y k G)
  let w := Cert.κ k * ∑ r, coeff k G r ^ 2
  have hA : A.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  have ha : avg A G = Cert.a k :=
    avg_ind_critical hk' hN (fun X hX => mem_powersetCard.mpr ⟨subset_univ _,hu X hX⟩)
      (by rwa [Fintype.card_fin])
  have hb : ∀ X ∈ A, G X = 0 ∨ G X = 1 := by
    intro X _
    by_cases hx : X ∈ F <;> simp [G,ind,hx]
  have hM := shiftMono_ind hs k
  have hanti := coeff_antitone hk' hl hM
  have hzero := sum_coeff k G
  have hw : avg A (fun X => L X ^ 2) = w := avg_lin_sq_critical hk hN hzero
  obtain ⟨hwl,hwh,hU,hGL,hUL,hU2,hproj⟩ := spectral_bounds hk hN G ha hb m w rfl hw
  obtain ⟨hml,hmh,hweight⟩ := swap_bounds hk' hN h hM ha i (fun _ => by omega)
  have hpair := marked_pair hn hk hu h hs ha hc hi hj hd
  have hYL := avg_Y_mul_lin_ge hk' hl hM (Z := Y k G) (d := Cert.d k)
    (fun _ _ hij => delta_Y_ge hk' hN h hM hij)
  rw [hw] at hYL
  exact square_contradiction (i := i) (j := j) (coeff := coeff k G)
    hk hA hb (Y_nonneg hk' hN h) ha hU (avg_lin hl.le hzero) hw hGL hUL rfl
    hYL hproj hU2 rfl (lin_cube_critical hk hN hzero) (lin_fourth_critical hk hN hzero)
    (hanti (by omega)) (fun r hr => hanti (by omega)) hpair hweight hml hmh hwl hwh

theorem critical (k : ℕ) (hk : 2 ≤ k) : StarBound (3*k+1) k := by
  rcases hk.eq_or_lt with rfl|h
  · exact rank_two
  let i : Fin (3*k+1) := ⟨0,by omega⟩
  let j : Fin (3*k+1) := ⟨1,by omega⟩
  have hij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  exact reduce_to_exact hk (by omega) hij (exclude_outside rfl h rfl rfl)

/-- The all-rank hypothesis of Bence-Muk's reduction. -/
theorem emc2_critical : ∀ k ≥ 1, EMC2 (3*k+1) k :=
  fun k hk => (all_of_critical critical k hk _ le_rfl).le

theorem star_bound : ∀ k ≥ 1, ∀ n ≥ 3*k+1, StarBound n k :=
  all_of_critical critical

end EMC
