module

public import Chord.PoissonCappedTrials
public import Chord.PoissonEnvelope

@[expose] public section

/-! Transfer the finite integer-quota envelope at the exact closed
cutoff, using iid pieces capped at one. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord
open IntensityApproximation

theorem poisson_integer_cutoff_le_star {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hP : PoissonSum P 1 ν id) {k : ℕ} (hx : (k : ℝ) < moment ν) :
    P.real (Iic (k : ℝ)) ≤ poissonStar k (moment ν-k) := by
  obtain ⟨ρ,hρp,hρ,hcut,hmean⟩ := exists_capped_poisson_trials hν hs hP
  let (n : ℕ) := hρp n
  let m (n : ℕ) := ∫ w, w ∂ρ n
  let a (n : ℕ) : ℝ := (n : ℝ)+1
  let x := moment ν
  let δ := x-k
  let D (n : ℕ) := a n*m n-k
  let F (j n : ℕ) := binCDF (n+1) j (((j : ℝ)+D n)/a n)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haT : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hD : Tendsto D atTop (𝓝 δ) := hmean.sub_const _
  have hb (j : ℕ) : Tendsto (F j) atTop (𝓝 (poisCDF j ((j : ℝ)+δ))) := by
    let p (d : ℕ) := ((j : ℝ)+D (d-1))/(d : ℝ)
    have hsub : Tendsto (fun d : ℕ => d-1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+1)] with d hd
      omega
    have ht : Tendsto (fun d : ℕ => (d : ℝ)*p d) atTop (𝓝 ((j : ℝ)+δ)) := by
      apply ((hD.const_add (j : ℝ)).comp hsub).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
      dsimp [p]
      exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hd : 0 < (d : ℝ)).ne' |>.symm
    have hsuc : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    simpa only [F,p,Function.comp_def,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,a] using
      (tendsto_binCDF ht j).comp hsuc
  by_contra! h
  let r := P.real (Iic (k : ℝ))
  have hr : ∀ j : Fin (k+1), ∀ᶠ n in atTop, F j n < r := by
    intro j
    exact (hb j).eventually (Iio_mem_nhds
      ((le_poissonStar (Nat.le_of_lt_succ j.isLt) δ).trans_lt h))
  have hρm : ∀ᶠ n in atTop, 0 < m n ∧ m n < 1 := by
    filter_upwards [hmean.eventually (Ioo_mem_nhds
      ((Nat.cast_nonneg (α := ℝ) k).trans_lt hx) (lt_add_one x)),
      haT.eventually_ge_atTop (x+1)] with n hmn hAn
    change a n*m n ∈ Ioo 0 (x+1) at hmn
    exact ⟨pos_of_mul_pos_right hmn.1 (ha n).le,
      by
        have hh := (div_lt_one (ha n)).mpr (hmn.2.trans_le hAn)
        rw [mul_comm, mul_div_cancel_right₀ _ (ha n).ne'] at hh
        exact hh⟩
  obtain ⟨n,hn,hδ,hm,hF⟩ := ((eventually_gt_atTop k).and
    ((hD.eventually (Ioi_mem_nhds (sub_pos.mpr hx))).and
    (hρm.and (Filter.eventually_all.2 hr)))).exists
  have htail : P.real (Iic (k : ℝ)) ≤ iidLowerTail (n+1) (ρ n) k := hcut n k
  have he (j : ℕ) :
      binCDF (n+1) j (((j : ℝ)+(((n+1 : ℕ) : ℝ)*m n-k))/((n+1 : ℕ) : ℝ)) = F j n := by
    simp only [F,D,a,Nat.cast_add,Nat.cast_one]
  have hδ' : 0 < ((n+1 : ℕ) : ℝ)*m n-k := by
    simpa only [D,a,Nat.cast_add,Nat.cast_one] using hδ
  by_cases hbig : 1 ≤ ((n+1 : ℕ) : ℝ)*m n-k
  · have hle := iidIntegerDeficitGeOne_le hn.le (ρ n) (hρ n) rfl hm.1 hm.2 hbig
    have hFk : F k n = binCDF (n+1) k (m n) := by
      dsimp only [F,D]
      rw [show (k : ℝ)+(a n*m n-k) = a n*m n by ring,
        mul_div_cancel_left₀ _ (ha n).ne']
    exact ((hF ⟨k,Nat.lt_succ_self _⟩).not_ge (hFk.symm ▸ (htail.trans hle)))
  · have hle := iidIntegerDeficitLtOne_le_star hn (ρ n) (hρ n) rfl hm.1 hm.2 hδ'
      (lt_of_not_ge hbig)
    obtain ⟨j,hjk,hj⟩ := exists_quotaStar_rank (n+1) k (((n+1 : ℕ) : ℝ)*m n-k)
    rw [hj,he] at hle
    exact (hF ⟨j,Nat.lt_succ_of_le hjk⟩).not_ge (htail.trans hle)

end Chord
