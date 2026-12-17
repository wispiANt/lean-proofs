module
public import SeparableBalls.Body
public import SeparableBalls.Caps
public import SeparableBalls.Polar
public import SeparableBalls.Rays

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
variable {d : ℕ} (L : Frame d) {P Q H : Set (Space d)} {p q : Space d} {D : ℝ}

lemma base_radius (hP : IsCompact P) (hp : p ∈ P) {v : Space (d-1)} (hv : ‖v‖ = 1) :
    ∃ a : ℝ, 1 ≤ a ∧ p + a • flat L v ∈ body P ∧
      ∀ r : ℝ, p + r • flat L v ∈ body P → r ≤ a := by
  have h0 : 0 ∈ slice L p (body P) 0 := by
    simpa [slice] using mem_body hp (x := 0) (by simp)
  obtain ⟨a,ha⟩ := ray_max (slice_compact L p (body_compact hP) 0) h0 hv
  refine ⟨a, ha.2 ?_, ?_, fun r hr => ha.2 ?_⟩
  · simpa [slice] using mem_body hp (x := flat L v) (by simp [hv])
  · simpa [slice] using ha.1
  · simpa [slice] using hr

set_option maxHeartbeats 1000000 in
lemma paired (hd : 3 ≤ d) (hP : IsCompact P) (hQ : IsCompact Q)
    (cP : Convex ℝ P) (cQ : Convex ℝ Q) (hH : IsCompact H) (cH : Convex ℝ H)
    (iP : body P ⊆ H) (iQ : body Q ⊆ H) (hp : p ∈ P) (hq : q ∈ Q)
    (he : q = p + D • axis L) (hD : 2 ≤ D)
    (sp : ∀ x ∈ P, ⟪x-p,axis L⟫ ≤ 0) (sq : ∀ x ∈ Q, ⟪x-q,-axis L⟫ ≤ 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    area L p (body P) t + area L p (body Q) (D-t) + 2*kappa (d-1) ≤
    area L p H t + area L p H (D-t) + 2*area L 0 (disk d) t := by
  have : NeZero (d-1) := ⟨by omega⟩
  have eq : p + (D-t) • axis L = q + t • (-axis L) := by rw [he]; module
  have rev : p = q + D • (-axis L) := by rw [he]; module
  have h0 : (0 : Space (d-1)) ∈ slice L p (body P) t := by
    simpa [slice] using mem_body hp (x := t • axis L) (by simp [norm_smul,abs_of_pos ht,ht'.le])
  have h1 : (0 : Space (d-1)) ∈ slice L p (body Q) (D-t) := by
    simp only [slice, mem_ofPred_eq, flat_zero, add_zero, eq]
    exact mem_body hq (by simp [norm_smul,abs_of_pos ht,ht'.le])
  rw [(round_area L ht ht').1]
  refine polar (Real.sqrt_pos.mpr (by nlinarith : 0 < 1-t^2))
    (slice_compact L p (body_compact hP) t) (slice_compact L p (body_compact hQ) (D-t))
    (slice_compact L p hH t) (slice_compact L p hH (D-t))
    (slice_convex L p (body_convex cP) t) (slice_convex L p (body_convex cQ) (D-t))
    (slice_convex L p cH t) (slice_convex L p cH (D-t)) h0 h1 (iP h0) (iQ h1) ?_
  intro v hv c b g h hc hb hg hh
  obtain ⟨a,ha,xa,ma⟩ := base_radius L hP hp hv
  obtain ⟨z,hz,xz,mz⟩ := base_radius L hQ hq hv
  have hv' : ‖flat L v‖ = 1 := by simp [hv]
  have hD' : 0 < D := by linarith
  refine pair ha hz (hc.2 (by simpa)) (hb.2 (by simpa))
    (hg.2 (iP hc.1)) (hh.2 (iQ hb.1)) (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (by nlinarith)) (div_nonneg ht.le hD'.le)
    ((div_le_one hD').mpr (by linarith)) (ma _ ?_) (mz _ ?_) (hg.2 ?_) (hh.2 ?_)
  · apply cap (axis_norm L) hv' (flat_perp L v) sp ht ht'
    simpa only [body, disk, slice, mem_ofPred_eq, flat_smul] using hc.1
  · apply cap (by simp : ‖-axis L‖ = 1) hv' (by simp) sq ht ht'
    simpa only [body, disk, slice, mem_ofPred_eq, flat_smul, eq] using hb.1
  · simp only [slice, mem_ofPred_eq, flat_smul]
    exact interpolate cH he hD ht ht' (iP xa) (iQ xz)
  · simp only [slice, mem_ofPred_eq, flat_smul, eq]
    exact interpolate cH rev hD ht ht' (iQ xz) (iP xa)

lemma cut (hd : 3 ≤ d) (hP : IsCompact P) (hQ : IsCompact Q)
    (cP : Convex ℝ P) (cQ : Convex ℝ Q) (hH : IsCompact H) (cH : Convex ℝ H)
    (iP : body P ⊆ H) (iQ : body Q ⊆ H) (nP : P.Nonempty) (nQ : Q.Nonempty)
    (gap : ∀ x ∈ P, ∀ y ∈ Q, 2 ≤ ‖y-x‖) :
    volume.real (body P) + volume.real (body Q) + 2*kappa (d-1) ≤
    volume.real H + kappa d := by
  obtain ⟨p,hp,q,hq,e,D,eu,hD,eq,sp,sq⟩ := closest hP hQ cP cQ nP nQ gap
  obtain ⟨F,hF⟩ := frame_exists hd e eu
  change axis F = e at hF
  subst e
  have sq' : ∀ x ∈ Q, ⟪x-q,-axis F⟫ ≤ 0 := by simpa using sq
  let A := area F p (body P)
  let B := area F p (body Q)
  let C := area F p H
  have za (t : ℝ) (ht : 1 < t) : A t = 0 := by
    have hz : slice F p (body P) t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have hu := extent (axis_norm F) sp (x := p+t • axis F+flat F y) hy
      simp [inner_sub_left,inner_add_left,real_inner_smul_left] at hu
      linarith
    simp [A,area,hz]
  have zb (t : ℝ) (ht : t < D-1) : B t = 0 := by
    have hz : slice F p (body Q) t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have hu := extent (by simp : ‖-axis F‖ = 1) sq' (x := p+t • axis F+flat F y) hy
      rw [eq] at hu
      simp [inner_sub_left,inner_add_left,real_inner_smul_left] at hu
      linarith
    simp [B,area,hz]
  have ha := slice_volume F p (body_compact hP)
  have hb := slice_volume F p (body_compact hQ)
  have hc := slice_volume F p hH
  have hg := slice_volume F 0 (disk_compact d)
  have hn (t : ℝ) (ht : t ≠ 1) : 0 ≤ C t - (A t + B t) := by
    rcases lt_or_gt_of_ne ht with ht | ht
    · rw [zb t (by linarith), add_zero]
      exact sub_nonneg.mpr (measureReal_mono (show slice F p (body P) t ⊆ slice F p H t from
        fun _ h => iP h) (slice_compact F p hH t).measure_lt_top.ne)
    · rw [za t ht, zero_add]
      exact sub_nonneg.mpr (measureReal_mono (show slice F p (body Q) t ⊆ slice F p H t from
        fun _ h => iQ h) (slice_compact F p hH t).measure_lt_top.ne)
  have h := vertical (k := kappa (d-1)) hD (hc.1.sub (ha.1.add hb.1)) hg.1 hn
    (round_empty F) (by
      intro t ht
      obtain ⟨ht,ht'⟩ := ht
      change 2*kappa (d-1) ≤ C t - (A t + B t) + (C (D-t) - (A (D-t) + B (D-t))) + _
      rw [zb t (by linarith), za (D-t) (by linarith), (round_area F ht ht').2]
      have hh := paired F hd hP hQ cP cQ hH cH iP iQ hp hq eq hD sp sq' ht ht'
      unfold A B C
      linarith)
  rw [integral_sub' hc.1 (ha.1.add hb.1), integral_add' ha.1 hb.1, ha.2, hb.2, hc.2, hg.2] at h
  unfold kappa at *
  linarith

end SeparableBalls
