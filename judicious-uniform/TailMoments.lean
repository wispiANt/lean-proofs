module

public import Single

@[expose] public section

/-! Pointwise bounds for the separate suprema of the one-intersection terms.
The inclusive upper tail is used at j = 0 as well as at positive indices. -/
noncomputable section
open Finset Real

namespace TwoColours.Binomial

def upper (n j : ℕ) (u : ℝ) := ∑ i ∈ Ico j (n+1), prob n i u

variable {n j : ℕ} {u : ℝ}

lemma upper_eq (hj : j ≤ n) (u : ℝ) :
    upper n j u = prob n j u + tail n j u := by
  have h := sum_range_add_sum_Ico (fun i => prob n i u) (show j+1 ≤ n+1 by omega)
  rw [total] at h
  unfold upper tail
  rw [sum_eq_sum_Ico_succ_bot (show j < n+1 by omega)]
  linarith

lemma prob_le_upper (hj : j ≤ n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    prob n j u ≤ upper n j u :=
  single_le_sum (f := fun i => prob n i u) (fun i _ => nn n i hu)
    (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le hj⟩)

private lemma upper_range (n j : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Ico j (n+1), f i ≤ ∑ i ∈ range (n+1), f i := by
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => hf i)

lemma upper_one (n j : ℕ) (hu : u ∈ Set.Icc (0:ℝ) 1) : upper n j u ≤ 1 :=
  (upper_range n j _ (fun i => nn n i hu)).trans_eq (total n u)

lemma upper_exp (n j : ℕ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    upper n j u ≤ exp (n*u) / 2^j := by
  rw [le_div_iff₀ (by positivity),upper,sum_mul]
  calc
    _ ≤ ∑ i ∈ Ico j (n+1), prob n i u * 2^i := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (nn n i hu)
      exact pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hi).1
    _ ≤ ∑ i ∈ range (n+1), prob n i u * 2^i :=
      upper_range n j _ (fun i => mul_nonneg (nn _ _ hu) (by positivity))
    _ = (2*u + (1-u))^n := by
      rw [add_pow]
      refine sum_congr rfl fun i _ => ?_
      rw [prob,mul_pow]
      ring
    _ ≤ _ := by
      rw [exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [add_one_le_exp u]) _

lemma upper_factorial (hj : j ≤ n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    upper n j u ≤ (n*u)^j / j.factorial := by
  calc
    _ ≤ ∑ i ∈ Ico j (n+1), prob n i u * i.choose j := by
      refine sum_le_sum fun i hi => le_mul_of_one_le_right (nn _ _ hu) ?_
      exact_mod_cast Nat.choose_pos (mem_Ico.mp hi).1
    _ = ∑ i ∈ Ico j (n+1), (n.choose j:ℝ)*u^j * prob (n-j) (i-j) u := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
      rw [prob,prob,mul_assoc,← Nat.cast_mul,Nat.choose_mul hi₁,Nat.cast_mul,
        show n-j-(i-j) = n-i by omega]
      rw [show u^i = u^j*u^(i-j) by rw [← pow_add,Nat.add_sub_of_le hi₁]]
      ring
    _ = (n.choose j:ℝ)*u^j := by
      rw [sum_Ico_eq_sum_range,show n+1-j = n-j+1 by omega]
      simp only [Nat.add_sub_cancel_left,← mul_sum,total,mul_one]
    _ ≤ _ := by
      have h := hu.1
      refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n) (pow_nonneg h j)).trans_eq ?_
      rw [mul_pow,div_mul_eq_mul_div]

/-- The three bounds used on both the upper tail and the individual mass. -/
def moment (j : ℕ) (x : ℝ) := min 1 (min (exp x / 2^j) (x^j / j.factorial))

lemma moment_one (j : ℕ) (x : ℝ) : moment j x ≤ 1 := min_le_left _ _

lemma moment_exp (j : ℕ) (x : ℝ) : moment j x ≤ exp x / 2^j :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma moment_factorial (j : ℕ) (x : ℝ) : moment j x ≤ x^j / j.factorial :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma upper_moment {n j : ℕ} {u : ℝ} (hj : j ≤ n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    upper n j u ≤ moment j (n*u) :=
  le_min (upper_one _ _ hu) (le_min (upper_exp _ _ hu) (upper_factorial hj hu))

lemma prob_moment {n j : ℕ} {u : ℝ} (hj : j < n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    prob (n-1) j u ≤ moment j (n*u) := by
  have hj' : j ≤ n-1 := by omega
  refine ((prob_le_upper hj' hu).trans (upper_moment hj' hu)).trans ?_
  have hu0 := hu.1
  have hn : (↑(n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  unfold moment
  gcongr

end TwoColours.Binomial

namespace TwoColours
open Binomial
variable {r j : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ} {p v : ℝ}

lemma eta_unit (C : Clock r) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    eta C v ∈ Set.Icc (0:ℝ) 1 := by
  have := survival_nn C (Set.Ioo_subset_Icc_self hv)
  exact ⟨eta_nn C hv,(div_le_one (sub_pos.mpr hv.2)).mpr (by linarith)⟩

lemma SmoothClock.singleM_bound (s : SmoothClock C dh dy m)
    (hj : j < r-1) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    singleM C m j v ≤ (r:ℝ)/(↑(r-1:ℕ):ℝ) * scaleB C m 1 v * upper (r-1) j (eta C v) := by
  have hn : (0:ℝ) < ↑(r-1:ℕ) := by exact_mod_cast (show 0 < r-1 by omega)
  have hr : 1 ≤ (r:ℝ)/(↑(r-1:ℕ):ℝ) :=
    (one_le_div hn).mpr (by exact_mod_cast Nat.sub_le r 1)
  have hu := eta_unit C hv
  have hq := sub_nonneg.mpr hu.2
  have h0 := hu.1
  have h : (1-eta C v)*prob (r-1-1) j (eta C v) ≤ prob (r-1) j (eta C v) := by
    rw [prob,prob,show r-1-j = r-1-1-j+1 by omega,pow_succ]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.choose_le_choose j (Nat.sub_le (r-1) 1))) (by positivity))
    ring
  rw [singleM,mul_comm _ (scaleB C m 1 v),mul_assoc,upper_eq hj.le,mul_add ((r:ℝ)/↑(r-1:ℕ))]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (h.trans (le_mul_of_one_le_left (nn _ _ hu) hr)) _) (s.scale_nn 1 hv)

lemma Shape.speed_le_one (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hv : v ∈ Set.Ioo (0:ℝ) 1) : dh v ≤ 1 := by
  have hd := (s.y v hv).Ici_of_Ioi.mono (Set.Ico_subset_Ici_self : Set.Ico v 1 ⊆ Set.Ici v)
  have he := hd.nonpos_of_antitoneOn ((uniqueDiffOn_Ico v 1) v ⟨le_rfl,hv.2⟩).accPt
    (h.anti.mono (Set.Ico_subset_Ico hv.1.le le_rfl))
  rw [s.identity hv]
  linarith [eta_nn C hv,mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hv.2).le he]

/-- Any intermediate success probability works. Use the lower endpoint for the
factorial bound and the upper endpoint for the exponential bound. -/
lemma Shape.single_extra (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hj : j < r-1) (hv : v ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hle : v ≤ p) {u : ℝ} (hu : u ∈ Set.Icc (eta C p) (eta C v)) :
    R p * singleW C j p * singleT C dh m j v ≤
      scaleB C m 1 v * R p * prob (r-1-1) j u := by
  have hn : (0:ℝ) < ↑(r-1:ℕ) := by exact_mod_cast (show 0 < r-1 by omega)
  have hq := sub_pos.mpr hv.2
  have hq' := sub_pos.mpr hp.2
  have ht := pow_le_one₀ (div_nonneg hq'.le hq.le)
    ((div_le_one hq).mpr (sub_le_sub_left hle _)) (n := j+1)
  have hy := eta_nn C hp
  have he := sub_nonneg.mpr (eta_unit C hv).2
  have hd := s.dh_nn hv
  have hd' := h.speed_le_one s hv
  have hw : dh v * ((1-p)/(1-v))^(j+1) ≤ 1 := (mul_le_of_le_one_right hd ht).trans hd'
  have hb := s.scale_nn 1 hv
  have hr := h.nn p hp
  calc
    _ = scaleB C m 1 v * R p * (dh v * ((1-p)/(1-v))^(j+1) *
        (eta C p^j * (1-eta C v)^(r-1-1-j) * (↑((r-1-1).choose j):ℝ))) := by
      rw [singleW,singleT,mul_pow,div_pow,show r-1-j-1 = r-1-1-j by omega]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb hr)
      refine (mul_le_of_le_one_left (by positivity) hw).trans ?_
      unfold prob
      have hu0 := hy.trans hu.1
      gcongr
      · exact hu.1
      · exact hu.2

lemma singleLate_prob (C : Clock r) (R : ℝ → ℝ)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hz : z (j+1) p = 1-C.h p) :
    singleLate C R z j p =
      ratio C p / C.h p * (R p * eta C p) * prob (r-1-1) j (eta C p) := by
  have hq := sub_pos.mpr hp.2
  have hy : (1-C.h p)/(1-p) = 1-eta C p := by
    unfold eta
    field_simp
    ring
  rw [singleLate,ell,hz,hy,prob,pow_one,pow_succ,show r-1-(j+1) = r-1-1-j by omega]
  ring

lemma SmoothClock.singleM_moment (s : SmoothClock C dh dy m)
    (hj : j < r-1) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    singleM C m j v ≤ (r:ℝ)/(↑(r-1:ℕ):ℝ) * scaleB C m 1 v *
      Binomial.moment j ((↑(r-1:ℕ):ℝ)*eta C v) := by
  have hb := s.scale_nn 1 hv
  exact (s.singleM_bound hj hv).trans
    (mul_le_mul_of_nonneg_left (upper_moment hj.le (eta_unit C hv)) (by positivity))

lemma Shape.extra_moment (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hj : j < r-1) (hv : v ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hle : v ≤ p) :
    R p * singleW C j p * singleT C dh m j v ≤
      scaleB C m 1 v * R p *
        min (exp ((↑(r-1:ℕ):ℝ)*eta C v) / 2^j) (((↑(r-1:ℕ):ℝ)*eta C p)^j / j.factorial) := by
  have hη := h.anti (Set.Ioo_subset_Ico_self hv) (Set.Ioo_subset_Ico_self hp) hle
  have hb := mul_nonneg (s.scale_nn 1 hv) (h.nn _ hp)
  rw [mul_min_of_nonneg _ _ hb]
  exact le_min
    ((h.single_extra s hj hv hp hle ⟨hη,le_rfl⟩).trans (mul_le_mul_of_nonneg_left
      ((prob_moment hj (eta_unit C hv)).trans (moment_exp _ _)) hb))
    ((h.single_extra s hj hv hp hle ⟨le_rfl,hη⟩).trans (mul_le_mul_of_nonneg_left
      ((prob_moment hj (eta_unit C hp)).trans (moment_factorial _ _)) hb))

lemma Shape.late_moment (h : Shape C R z) (hj : j < r-1)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hz : z (j+1) p = 1-C.h p) :
    singleLate C R z j p ≤
      ratio C p / C.h p * (R p * eta C p) * Binomial.moment j ((↑(r-1:ℕ):ℝ)*eta C p) := by
  rw [singleLate_prob C R hp hz]
  exact mul_le_mul_of_nonneg_left (prob_moment hj (eta_unit C hp))
    (mul_nonneg (div_nonneg (ratio_nn C hp) (C.hpos (Set.Ioo_subset_Icc_self hp)).le)
      (mul_nonneg (h.nn _ hp) (eta_nn C hp)))

end TwoColours
