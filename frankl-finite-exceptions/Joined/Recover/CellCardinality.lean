module

public import Joined.Recover.BarrierCells

@[expose] public section

open Finset

namespace Window.Recover

/-- A set with one representative per consecutive cell meets at most
the quotient of its diameter by the cell length, plus the endpoint slack. -/
theorem cell_cardinality {R : Finset ℕ} {g : ℕ} (hg : 0 < g) {T : ℝ}
    (hT : 0 ≤ T) (hinj : Set.InjOn (fun j => j/g) R)
    (hdiam : ∀ i ∈ R, ∀ j ∈ R, |(i : ℝ)-j| ≤ T) :
    (R.card : ℝ) ≤ T/(g : ℝ)+2 := by
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp only [card_empty,Nat.cast_zero]
    positivity
  let lo := R.min' hR
  let hi := R.max' hR
  have hlo : lo ∈ R := min'_mem _ _
  have hhi : hi ∈ R := max'_mem _ _
  have hlohi : lo ≤ hi := min'_le _ _ hhi
  have hsub : R.image (fun j => j/g) ⊆ Icc (lo/g) (hi/g) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le _ _ hj),
      Nat.div_le_div_right (le_max' _ _ hj)⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj,Nat.card_Icc] at hc
  have hc' : (R.card : ℝ) ≤ (hi/g : ℕ)-(lo/g : ℕ)+1 := by
    have hv : lo/g ≤ hi/g := Nat.div_le_div_right hlohi
    have h' : R.card ≤ hi/g-lo/g+1 := by omega
    exact_mod_cast h'
  have hLo : (lo : ℝ) < ((lo/g : ℕ)+1 : ℕ)*(g : ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ lo hg) : lo < (lo/g+1)*g)
  have hHi : ((hi/g : ℕ) : ℝ)*(g : ℝ) ≤ hi := by exact_mod_cast Nat.div_mul_le_self hi g
  have hD := (le_abs_self ((hi : ℝ)-lo)).trans (hdiam hi hhi lo hlo)
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg
  have hB : ((hi/g : ℕ) : ℝ)-((lo/g : ℕ) : ℝ) ≤ T/(g : ℝ)+1 := by
    have h := (le_div_iff₀ hgp).mpr (show
      (((hi/g : ℕ) : ℝ)-((lo/g : ℕ) : ℝ)-1)*(g : ℝ) ≤ T by
        push_cast at hLo
        nlinarith only [hLo,hHi,hD])
    linarith only [h]
  linarith only [hc',hB]

/-- The two-row barrier comparison bounds the number of occupied cells
at a given height. -/
theorem barrier_cell_cardinality {a : Parameters} {D : Family a.n} {R : Finset ℕ}
    {g : ℕ} (hg : 0 < g) {H : ℝ} (hH : 0 ≤ H)
    (hr : 3 ≤ a.r) (hv : 0 < a.ϑ) (hShift : Shifted D) (hAdm : Admissible a D)
    (hinj : Set.InjOn (fun j => j/g) R)
    (hR : ∀ j ∈ R, ∃ X ∈ D, barrierHeight a j X ≤ H) :
    (R.card : ℝ) ≤ (12*H/a.ϑ^2)/(g : ℝ)+2 := by
  apply cell_cardinality hg (by positivity) hinj
  intro i hi j hj
  obtain ⟨X,hX,hBX⟩ := hR i hi
  obtain ⟨Y,hY,hBY⟩ := hR j hj
  have he := width_separation a D hr hShift hAdm X Y hX hY a.ϑ H
    (width a i) (width a j) hv (fun _ hn => prefix_lower_of_barrier hv hBX hn)
    (fun _ hn => prefix_lower_of_barrier hv hBY hn)
  have hR' : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  rw [show |(width a i : ℝ)-width a j|=(a.r : ℝ)*|(i : ℝ)-j| by
    rw [width,width]
    push_cast
    rw [show (a.t : ℝ)+a.r*i-(a.t+a.r*j)=a.r*((i : ℝ)-j) by ring, abs_mul, abs_of_pos hR']] at he
  refine le_of_mul_le_mul_left (he.trans_eq ?_) hR'
  ring

end Window.Recover
