module

public import OrdinaryDiversity.MachineDensity
public import OrdinaryDiversity.DensityReplay
public import OrdinaryDiversity.LeafAdvance

@[expose] public section

open Finset
namespace FranklWang.Replay
variable {n t x w y : ℕ} {F : Family n}

noncomputable def wholeVector (F : Family n) (t : ℕ) (i : Fin n) :=
  (wholeDen F t - delDen F t i)/prob n t

noncomputable def delVector (F : Family n) (t : ℕ) (i j : Fin n) :=
  (excDen F t j i - delDen F t i)/(1-prob (n-1) t)

/-- The two projected spectral estimates required on nonempty source slices.
The deletion estimate is required separately for each deleted point. -/
structure ProjectionData (F : Family n) (t : ℕ) : Prop where
  whole : 0 < wholeDen (up F t) t →
    ∃ (a : Fin n → ℝ) (R T : ℝ), LayerInput univ (wholeVector (up F t) t) a n t
      (wholeDen (up F t) t) (wholeDen (up F (t+1)) (t+1) - wholeDen (up F t) t) R T
  deletion : ∀ i, 0 < delDen (up F t) t i →
    ∃ (a : Fin n → ℝ) (R T : ℝ), LayerInput (univ.erase i) (delVector (up F t) t i)
      a (n-1) t (delDen (up F t) t i)
      (delDen (up F (t+1)) (t+1) i - delDen (up F t) t i) R T

theorem deletion_tick_le (i : Fin n) (hx : (x : ℝ) ≤ deletionTicks F t) :
    normTick x ≤ delDen (up F t) t i :=
  ((div_le_iff₀ unit_pos).mpr hx).trans (minDel_le _ _ _)

theorem from_cutoff (hd : lt (cutoff n t) (dot x) = true) : 0 < x := by
  have g : (cutoff n t).h < x := of_decide_eq_true (Bool.and_eq_true_iff.mp hd).2
  exact Nat.zero_lt_of_lt g

theorem deletion_step (hk : 4 ≤ t) (hn : 2*t < n)
    (hf : intersecting F) (hl : large (up F t) t)
    (hfk : CommonPoint n t) (hno : ¬∃ T, #T = 3 ∧ upper (up F t) T)
    (proj : ProjectionData F t) (hx : (x : ℝ) ≤ deletionTicks F t)
    (hd : lt (cutoff n t) (dot x) = true)
    (hok : (threshold n t).ok = true) (hxT : x ≤ (threshold n t).l)
    (adv : advance (n-1) t x y ((threshold n t - dot x)*frac (n-1) (n-1-t))
      (50 ≤ n) = true) : (y : ℝ) ≤ deletionTicks F (t+1) := by
  have hxt := (normTick_mono hxT).trans ((threshold_encl hk hn).lower hok)
  have hd' := (cutoff_encl hk hn).strict (Encl.ofDot x) hd
  have hx' := from_cutoff hd
  have hxn : 0 < normTick x := div_pos (Nat.cast_pos.mpr hx') unit_pos
  have hp : 0 < 1-(t : ℝ)/(n-1) := by
    have h : (t : ℝ) < n-1 := by
      rw [lt_sub_iff_add_lt]
      exact_mod_cast (show t+1 < n by omega)
    exact sub_pos.mpr ((div_lt_one ((Nat.cast_nonneg _).trans_lt h)).mpr h)
  obtain ⟨i,hi⟩ := minDel_attained (up F (t+1)) (t+1) (by omega)
  have hxi := deletion_tick_le i hx
  obtain ⟨a,R,T,g⟩ := proj.deletion i (hxn.trans_le hxi)
  have cap : ∀ j ∈ univ.erase i, delVector (up F t) t i j ≤
      (secThreshold n t - normTick x)/(1-(t:ℝ)/(n-1)) +
      (delDen (up F t) t i - normTick x)/prob (n-1) t := by
    intro j hj
    unfold delVector prob
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    exact deletion_cap hk hn up_uniform (up_intersecting hf) hl hfk hno hd'
      (fun j => deletion_tick_le j hx) (mem_erase.mp hj).1.symm
  have g' := advance_bound hk (by omega : 2*t ≤ n-1) hx' g (deletion_encl hk hn x)
    (div_nonneg (sub_nonneg.mpr hxt) hp.le) ((div_le_iff₀ unit_pos).mp hxi) cap adv
  rw [add_sub_cancel] at g'
  rw [deletionTicks,hi]
  exact g'

theorem whole_step (hk : 4 ≤ t) (hn : 2*t < n)
    (proj : ProjectionData F t) (hx : (x : ℝ) ≤ deletionTicks F t)
    (hd : lt (cutoff n t) (dot x) = true) (hxw : x ≤ w)
    (hw : (w : ℝ) ≤ familyTicks F t)
    (adv : advance n t w y (dot (w-x)*frac n t) (50 ≤ n) = true) :
    (y : ℝ) ≤ familyTicks F (t+1) := by
  have hwp := (from_cutoff hd).trans_le hxw
  have hw' : normTick w ≤ wholeDen (up F t) t := (div_le_iff₀ unit_pos).mpr hw
  obtain ⟨a,R,T,g⟩ := proj.whole ((div_pos (Nat.cast_pos.mpr hwp) unit_pos).trans_le hw')
  have hp := (slice_params hk hn.le).hp
  have encl : Encl (dot (w-x)*frac n t) ((normTick w - normTick x)/prob n t) := by
    convert (Encl.ofDot (w-x)).mul (Encl.ofFrac n t) using 1
    rw [normTick_sub hxw,prob,div_div_eq_mul_div,← mul_div_assoc]
  have cap : ∀ i ∈ univ, wholeVector (up F t) t i ≤ (normTick w-normTick x)/prob n t +
      (wholeDen (up F t) t-normTick w)/prob n t := by
    intro i _
    rw [wholeVector,← add_div]
    exact div_le_div_of_nonneg_right (by linarith [deletion_tick_le i hx]) hp.le
  have g' := advance_bound hk hn.le hwp g encl
    (div_nonneg (sub_nonneg.mpr (normTick_mono hxw)) hp.le) hw cap adv
  rw [add_sub_cancel] at g'
  exact g'

end FranklWang.Replay
