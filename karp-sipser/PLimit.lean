module
public import PEstimate
public import PGiant
public import PSizeIso
@[expose] public section
namespace Par
open KSRandom Finset KSAttachment Pin Filter Topology
noncomputable section
variable {n b : ℕ} {c ε a : ℝ}

theorem small_gap (hc : 0 < c) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (c/n) (fun s => |(flow n (c/n)).gap s|) * (1/(a*n)) ≤ ε := by
  filter_upwards [valid hc.le,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c^2*(5+2*c^2)/(ε*a)^2))] with n hn h
  rw [div_le_iff₀ (by positivity)] at h
  have pos := hn.1
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans (variance pos hn.2.1 hn.2.2.le)
  linarith only [mul_le_mul_of_nonneg_right h pos.le]

theorem bias (hc : Real.exp 1 < c) (hb : b < 2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |2 * avg (c/n) (bit (n:=n) b)| ≤ 4*ε := by
  have hp := (Real.exp_pos _).trans hc
  obtain ⟨δ,hd,hl⟩ := PSize.both hc
  let a := c^2*δ^3/4
  have ha : 0 < a := by unfold a; positivity
  let L := c^2/a
  have hL : 0 < L := by unfold L; positivity
  let η := ε*a/(2*c^2)
  have hη : 0 < η := by unfold η; positivity
  have good := U.Typical.both hp.le hl (giant hp hη)
  filter_upwards [valid hp.le,good (ε/(4+2*L)) (by positivity),
    small_gap hp ha he,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*c^4/(ε*a^2)))]
    with n hn g q d t
  have pos := hn.1
  rw [div_le_iff₀ hd,mul_comm] at d
  rw [div_le_iff₀ (by positivity)] at t
  rw [le_div_iff₀ (by positivity),mul_comm] at g
  have y : 2*c^2*η/a = ε := by unfold η; field_simp
  have u : 2*c^4/(a^2*n) ≤ ε := by rw [div_le_iff₀ (by positivity)]; linarith
  let bad := fun s : Board n => ¬ ((δ*n ≤ (isoV (U.net s)).card ∧ δ*n ≤ (W s).card) ∧
    ((W s).card:ℝ) ≤ big (U.net s) + η*n)
  change (4+2*L)*mass (c/n) bad ≤ ε at g
  have bound (s : Board n) : (flow n (c/n)).rate s ≤ L*(a*n) := by
    apply le_trans (cap pos s)
    unfold L
    exact le_of_eq (by field_simp)
  apply le_trans ((flow n (c/n)).cancel hn.2.1 hn.2.2.le (bit b) (bit_le b)
    (mul_pos ha pos) bad (K:=2*ε) (by positivity) bound ?_)
  · linarith only [g,q]
  intro s h
  obtain ⟨⟨hi,hw⟩,ht⟩ := not_not.mp h
  exact ⟨lower pos d hi hw,(estimate hb pos hη ha ht).trans (by linarith only [u,y])⟩

theorem fair (hc : Real.exp 1 < c) (hb : b < 2) :
    Tendsto (fun n : ℕ => U.probability n (c/n) (fun E => big E % 2 = b)) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [bias hc hb (half_pos he)] with n h
  unfold bit at h
  rw [avg_sub,avg_mul,avg_ind,avg_const,abs_le] at h
  rw [Real.dist_eq,U.probability_eq,abs_lt]
  constructor <;> linarith
#print axioms fair
