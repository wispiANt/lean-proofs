module

public import Joined.Location.CellScores
public import Joined.Location.DiffuseSmallBall

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- Replacing each coefficient with its cell mean removes exactly the
within-cell sum of squares. -/
theorem cell_score_energy_decomposition {L : ℕ} (cell : Fin L → ℕ) (v : Fin L → ℝ) :
    (∑ x, (v x)^2) =
      (∑ x, (cellAverageScore cell v x)^2)+(∑ x, (v x-cellAverageScore cell v x)^2) := by
  let R := (univ : Row L).image cell
  let u := cellAverageScore cell v
  have hR : ∀ x ∈ (univ : Row L), cell x ∈ R := fun x hx => mem_image.mpr ⟨x,hx,rfl⟩
  have hOrth : ∑ x, (v x-u x)*u x = 0 := by
    rw [← sum_fiberwise_of_maps_to hR]
    apply sum_eq_zero
    intro j _
    let I := (univ : Row L).filter (fun x => cell x = j)
    have hI (x : Fin L) (hx : x ∈ I) : u x = partMean I v := by
      unfold u cellAverageScore
      rw [(mem_filter.mp hx).2]
    change ∑ x ∈ I, (v x-u x)*u x = 0
    calc
      _ = ∑ x ∈ I, (v x-partMean I v)*partMean I v :=
        sum_congr rfl (fun x hx => by rw [hI x hx])
      _ = _ := by rw [← sum_mul,sum_sub_distrib,sum_partMean,sub_self,zero_mul]
  change ∑ x, (v x)^2 = (∑ x, (u x)^2)+(∑ x, (v x-u x)^2)
  calc
    _ = ∑ x, ((u x)^2+(v x-u x)^2+2*((v x-u x)*u x)) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,hOrth,mul_zero,add_zero]

theorem cell_score_max_bound {L : ℕ} (cell : Fin L → ℕ) (v : Fin L → ℝ) (A : ℝ)
    (_hA : 0 ≤ A) (hV : ∀ x, |v x| ≤ A) (x : Fin L) :
    |cellAverageScore cell v x| ≤ A := by
  let I := (univ : Row L).filter (fun y => cell y = cell x)
  have hx : x ∈ I := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hI : (0:ℝ) < I.card := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩)
  change |partMean I v| ≤ A
  unfold partMean
  rw [abs_div,abs_of_pos hI,div_le_iff₀ hI]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hV j).trans_eq ?_)
  simp [mul_comm]

/-- The exact mean squared score change is the finite-population
variance factor times the within-cell sum of squares. -/
theorem cell_score_change_variance {L d : ℕ} (hd : d ≤ L)
    (cell : Fin L → ℕ) (v : Fin L → ℝ) :
    expectation (slice L d) (fun X => (score v X-score (cellAverageScore cell v) X)^2) =
      vfac (univ : Row L) d*(∑ x, (v x-cellAverageScore cell v x)^2) := by
  let u (x : Fin L) := v x-cellAverageScore cell v x
  have hu : ∑ x, u x = 0 := by
    simp only [u,sum_sub_distrib,cell_average_score_centered,sub_self]
  have he (X : Row L) : score v X-score (cellAverageScore cell v) X = ∑ x ∈ X, u x := by
    rw [score,score,sum_sub_distrib]
  have hdc : d ≤ (univ : Row L).card := by simpa using hd
  simp_rw [he]
  have h := smean_sq' hdc hu
  simpa only [smean_eq,expectation,slice,card_powersetCard] using h

end Window.Location

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- The cell score perturbation tends to zero on the natural energy
scale when the cell length is at most the sampling ratio. -/
theorem cell_score_variance_limit {r d q : ℕ → ℕ}
    (v : (i : ℕ) → Fin (r i*d i) → ℝ) (B : ℕ → ℝ)
    (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 0 < r i ∧ 0 < d i ∧ 0 < q i ∧ q i ≤ r i ∧
      Monotone (v i) ∧ 0 ≤ B i ∧ ∀ x, |v i x| ≤ B i) :
    Tendsto (fun i =>
      (∑ x, (v i x-cellAverageScore (cellIndex (q i)) (v i) x)^2)/(r i:ℝ)) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun i => 2*(2*B i)^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((hB.const_mul 2).pow 2).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [h] with i hi
  obtain ⟨hr,hd,hq,hqr,hv,hB₀,hV⟩ := hi
  have hqL : q i ≤ r i*d i := hqr.trans (Nat.le_mul_of_pos_right _ hd)
  have hr' : (0:ℝ) < r i := by exact_mod_cast hr
  have hqr' : (q i:ℝ) ≤ r i := by exact_mod_cast hqr
  apply (div_le_iff₀ hr').2
  refine (cell_average_score_error hq hqL (v i) hv (B i) hB₀ hV).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hqr' (sq_nonneg (2*B i))]

/-- Cell averaging retains the diffuse halfspace approximation. Both
the energy and the score error use the homogeneous ratio. -/
theorem diffuse_cell_average_limit {r d q : ℕ → ℕ}
    (v : (i : ℕ) → Fin (r i*d i) → ℝ) (f : (i : ℕ) → Test (r i*d i)) (B : ℕ → ℝ)
    (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 2 ≤ r i ∧ 0 < d i ∧ 0 < q i ∧ q i ≤ r i ∧
      Monotone (v i) ∧ (∑ x, v i x) = 0 ∧ 0 ≤ B i ∧ (∀ x, |v i x| ≤ B i) ∧
      ∀ X ∈ slice (r i*d i) (d i), 0 ≤ f i X ∧ f i X ≤ 1)
    (hNorm : Tendsto (fun i => (∑ x, (v i x)^2)/(r i:ℝ)) atTop (𝓝 1))
    (hFit : Tendsto (fun i => expectation (slice (r i*d i) (d i))
      (fun X => |f i X-halfspaceScore (v i) X|)) atTop (𝓝 0)) :
    let u (i : ℕ) := cellAverageScore (cellIndex (q i)) (v i)
    Tendsto (fun i => (∑ x, (u i x)^2)/(r i:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun i => expectation (slice (r i*d i) (d i))
      (fun X => |cellAverageTest (cellIndex (q i)) (f i) X-halfspaceScore (u i) X|)) atTop (𝓝 0) := by
  intro u
  let L i := r i*d i
  have hD := cell_score_variance_limit v B hB
    (h.mono fun _ hi => ⟨by omega,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.1⟩)
  let D i := (∑ x, (v i x-u i x)^2)/(r i:ℝ)
  have hD' : Tendsto D atTop (𝓝 0) := hD
  constructor
  · have hEq (i : ℕ) : (∑ x, (u i x)^2)/(r i:ℝ) =
        (∑ x, (v i x)^2)/(r i:ℝ)-D i := by
      rw [cell_score_energy_decomposition (cellIndex (q i)) (v i),add_div]
      change _ = (∑ x, (u i x)^2)/(r i:ℝ)+D i-D i
      ring
    simp_rw [hEq]
    simpa only [sub_zero] using hNorm.sub hD'
  · have hEnergy : Tendsto (fun i => (d i:ℝ)/L i*(∑ x, (v i x)^2)) atTop (𝓝 1) := by
      apply hNorm.congr'
      filter_upwards [h] with i hi
      have hd : (0:ℝ) < d i := by exact_mod_cast hi.2.1
      have hr : (0:ℝ) < r i := by exact_mod_cast (show 0 < r i by have := hi.1; omega)
      unfold L
      push_cast
      field_simp
    have hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
        (.of_forall fun _ => by unfold maxAbs; positivity) ?_
      filter_upwards [h] with i hi
      have hBM := hi.2.2.2.2.2.2.1
      unfold maxAbs
      rw [← Real.coe_toNNReal _ hBM]
      exact_mod_cast (show (univ.sup (fun x => Real.toNNReal |v i x|)) ≤ Real.toNNReal (B i) from
        Finset.sup_le fun x _ => Real.toNNReal_mono (hi.2.2.2.2.2.2.2.1 x))
    have hVal : ∀ᶠ i in atTop, 2*d i ≤ L i ∧ Centered (v i) :=
      h.mono fun i hi => ⟨Nat.mul_le_mul_right _ hi.1,hi.2.2.2.2.2.1⟩
    have hMom : Tendsto (fun i => expectation (slice (L i) (d i))
        (fun X => (score (v i) X-score (u i) X)^2)) atTop (𝓝 0) := by
      have hUp : Tendsto (fun i => 2*D i) atTop (𝓝 0) := by simpa using hD'.const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
        (.of_forall fun i => by unfold expectation; exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) ?_
      filter_upwards [h] with i hi
      have hDL : d i ≤ L i := Nat.le_mul_of_pos_left _ (by omega : 0 < r i)
      have hr : (0:ℝ) < r i := by exact_mod_cast (show 0 < r i by have := hi.1; omega)
      have hd : (0:ℝ) < d i := by exact_mod_cast hi.2.1
      have hLn : 2 ≤ L i := (Nat.mul_le_mul_right (d i) hi.1).trans' (by omega : 2 ≤ 2*d i)
      have hLr : (2:ℝ) ≤ L i := by exact_mod_cast hLn
      have hfac : vfac (univ : Row (L i)) (d i) ≤ 2/(r i:ℝ) := by
        simp only [vfac,card_univ,Fintype.card_fin]
        have hL : (L i:ℝ) = (r i:ℝ)*d i := by unfold L; push_cast; rfl
        have hL₀ : 0 < (L i:ℝ) := by linarith only [hLr]
        have hfac₁ : (d i:ℝ)/(L i:ℝ) = 1/(r i:ℝ) := by rw [hL]; field_simp
        rw [show (d i:ℝ)*((L i:ℝ)-d i)/((L i:ℝ)*((L i:ℝ)-1)) =
          ((d i:ℝ)/L i)*(((L i:ℝ)-d i)/((L i:ℝ)-1)) by
            rw [div_mul_div_comm],hfac₁]
        have hfrac : ((L i:ℝ)-d i)/((L i:ℝ)-1) ≤ 2 :=
          (div_le_iff₀ (by linarith only [hLr])).2 (by linarith only [hLr,hd])
        calc
          _ ≤ (1/(r i:ℝ))*2 := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = _ := by ring
      change expectation (slice (L i) (d i))
        (fun X => (score (v i) X-score (cellAverageScore (cellIndex (q i)) (v i)) X)^2) ≤ _
      rw [cell_score_change_variance hDL]
      change vfac _ _ * (∑ x, (v i x-u i x)^2) ≤ _
      exact (mul_le_mul_of_nonneg_right hfac (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
        (by unfold D; ring)
    have hSigns := halfspace_l1_transfer_tendsto (fun i => slice (L i) (d i))
      (fun i => score (v i)) (fun i => score (u i))
      ⟨8,by norm_num,diffuse_small_ball v hVal hEnergy hMax⟩ hMom
    have hTop : Tendsto (fun i => expectation (slice (L i) (d i))
        (fun X => |f i X-halfspaceScore (v i) X|)+expectation (slice (L i) (d i))
        (fun X => |halfspaceScore (v i) X-halfspaceScore (u i) X|)) atTop (𝓝 0) := by
      simpa only [add_zero,halfspaceScore,L] using hFit.add hSigns
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop ?_ ?_
    · exact .of_forall fun _ => by
        unfold expectation
        exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    · filter_upwards [h] with i hi
      exact cell_average_halfspace_disagreement (cellIndex (q i)) (f i) hi.2.2.2.2.2.2.2.2 (v i)

end Window.Location
