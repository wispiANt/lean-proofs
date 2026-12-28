module

public import Joined.WindowHomogeneous.TailBound

@[expose] public section

/-! Parts (ii) and (i) of Theorem H from the inputs, end of §18. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location
open scoped BigOperators Topology

/-- (18.4). -/
theorem mean_gain_bound {ε : ℝ} (hI : SectionInputs ε) {s : HomogeneousSequence}
    (hs : s.Valid ε) {C δ a c : ℝ} {q : ℕ} {T G : ℕ → ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hq : 0 < q) (hT : RowMean C δ q s T) (hsum : TreeSum a c s T G)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in atTop, Real.sqrt (2*Real.pi)*(s.mu i+missing s δ i)+c*G i ≤
      s.pairCubic i/2-s.cubic i/6+(C*δ+a+κ)*s.xi i := by
  have hη := cut_pos hδ hq
  have hηδ := cut_le hδ hq
  filter_upwards [eventually_good hs,hT (κ/5) (by positivity),hsum (κ/5) (by positivity),
    tail_littleO hI hs hη (κ/5) (by positivity)] with i hg h₁ h₂ h₃
  have hξ := xi_pos hg
  have ht := tail_nonneg hg (cut δ q)
  rw [abs_of_nonneg ht,abs_of_pos hξ] at h₃
  have hD := (leafDiscrepancy_le (s := s) (i := i) hη hηδ hδ₁).trans discrepancy_le_xi
  have hCD : C*δ*leafDiscrepancy s (cut δ q) δ i ≤ C*δ*s.xi i :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  rw [leafMean_eq hη hδ] at h₁
  have h₁' := (abs_le.mp h₁).1
  obtain ⟨hπ₀,hπ₁⟩ := sqrt_two_pi_bounds
  set p := Real.sqrt (2*Real.pi)
  have hpt : p*s.tail (cut δ q) i ≤ 3*(κ/5*s.xi i) := by nlinarith
  nlinarith

theorem deficit_littleO {ε : ℝ} (hI : SectionInputs ε) {s : HomogeneousSequence}
    (hs : s.Valid ε) : LittleO s.deficit s.xi := by
  intro e he
  have hI' := hI
  obtain ⟨C,c,δ₀,hC,hc,hδ₀,hδ₁,hI⟩ := hI
  let δ := min δ₀ (e/(4*C))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hCδ : C*δ ≤ e/4 := by
    calc
      _ ≤ C*(e/(4*C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = _ := by field_simp
  have hδδ : δ ≤ 1 := (min_le_left _ _).trans (hδ₁.trans (by norm_num))
  obtain ⟨a,ha,hq⟩ := (hI δ hδ (min_le_left _ _)).1
  obtain ⟨q,hq,haq,hq₀⟩ := (hq.and ((ha.eventually_le_const (by positivity : 0 < e/4)).and
    (eventually_gt_atTop 0))).exists
  obtain ⟨T,G,hG,hT,_,hsum⟩ := hq s hs
  filter_upwards [eventually_good hs,hG,
    mean_gain_bound hI' hs hC hδ hδδ hq₀ hT hsum (by positivity : 0 < e/4)] with i hg hGi h
  have hξ := xi_pos hg
  have hm := missing_nonneg (δ := δ) hg
  obtain ⟨hπ₀,_⟩ := sqrt_two_pi_bounds
  rw [abs_of_pos hξ]
  unfold HomogeneousSequence.deficit
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (by positivity) ?_
  have h2 : (1:ℝ)+1 = 2 := by norm_num
  rw [h2,show (2:ℝ)*(2+1) = 6 by norm_num]
  set p := Real.sqrt (2*Real.pi)
  have h₁ : 0 ≤ p*missing s δ i := by positivity
  have h₂ : 0 ≤ c*G i := by positivity
  have h₃ : (C*δ+a q+e/4)*s.xi i ≤ e*s.xi i :=
    mul_le_mul_of_nonneg_right (by linarith) hξ.le
  linarith

/-- The squares in the bound for `𝖯₁` are `o(ξ)`. -/
theorem leafProjection_eventually {ε : ℝ} (hI : SectionInputs ε) {s : HomogeneousSequence}
    (hs : s.Valid ε) {δ : ℝ} {q : ℕ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hq : 0 < q)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in atTop, leafProjection s (cut δ q) δ i ≤
      4*s.projection i+4*missing s δ i+κ*s.xi i := by
  obtain ⟨C,hC,hH⟩ := threshold_mean
  have hη := cut_pos hδ hq
  have hηδ := cut_le hδ hq
  let K := 2+C+1/δ
  have hK : 0 < K := by positivity
  let e := min 1 (κ/(2*(4*K^2+16)))
  have he : 0 < e := lt_min one_pos (by positivity)
  filter_upwards [eventually_good hs,tail_littleO hI hs hη (min 1 (κ/8)) (by positivity),
    (xi_tendsto hs).eventually_le_const he] with i hg ht hx
  have hξ := xi_pos hg
  have ht₀ := tail_nonneg hg (cut δ q)
  rw [abs_of_nonneg ht₀,abs_of_pos hξ] at ht
  have ht₁ : s.tail (cut δ q) i ≤ s.xi i :=
    ht.trans (mul_le_of_le_one_left hξ.le (min_le_left _ _))
  have ht₂ : s.tail (cut δ q) i ≤ κ/8*s.xi i :=
    ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hξ.le)
  have hm₀ := missing_nonneg (δ := δ) hg
  have hm : missing s δ i ≤ 1/δ*s.xi i := by
    have := (missing_le_discrepancy hg hδ hδ₁).trans discrepancy_le_xi
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hδ,mul_comm]; exact this
  have hD₀ := leafDiscrepancy_nonneg (s := s) (i := i) (η := cut δ q) (δ := δ)
  have hD := (leafDiscrepancy_le (s := s) (i := i) hη hηδ hδ₁).trans discrepancy_le_xi
  have hE : |s.average i (fun X => leaf s (cut δ q) δ i X-s.threshold i X)| ≤ K*s.xi i := by
    have h₁ : s.average i (fun X => leaf s (cut δ q) δ i X-s.threshold i X) =
        (s.mu i+missing s δ i-s.tail (cut δ q) i)-(s.average i (s.threshold i)-1/2) := by
      rw [← leafMean_eq hη hδ]
      unfold leafMean HomogeneousSequence.average
      rw [avg_sub]; ring
    have h₂ := abs_le.mp (hH s i hg)
    have h₃ := abs_le.mp (abs_mu_le_xi (s := s) (i := i))
    have h₄ : C*s.tau i ≤ C*s.xi i := mul_le_mul_of_nonneg_left tau_le_xi hC.le
    have h₅ : K*s.xi i = 2*s.xi i+C*s.xi i+1/δ*s.xi i := by simp only [K]; ring
    rw [h₁,h₅,abs_le]
    constructor <;> nlinarith
  have hE₂ : (s.average i (fun X => leaf s (cut δ q) δ i X-s.threshold i X))^2 ≤
      K^2*(s.xi i)^2 := by
    rw [← sq_abs,← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hD₂ : (leafDiscrepancy s (cut δ q) δ i)^2 ≤ (s.xi i)^2 := pow_le_pow_left₀ hD₀ hD 2
  have hsq : (4*K^2+16)*(s.xi i)^2 ≤ κ/2*s.xi i := by
    have h₁ : s.xi i ≤ κ/(2*(4*K^2+16)) := hx.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith
  have := leafProjection_le hg hη hδ
  linarith

/-- The last case distinction of (i), on the sign of `μ`. -/
private theorem final_algebra {p k m D B C : ℝ} (hk : 0 < k) (hk₁ : k ≤ 1) (hp : 2 ≤ p) (hp₃ : p ≤ 3)
    (hB : 0 ≤ B) (hCB : 0 ≤ C*B) (hD : 0 ≤ k*D)
    (h : p*m+3*k/4*D ≤ (3+4*C)*B+k/4*|m|) : m+k/8*D ≤ (8+8*C)*B := by
  have h₁ : (3+4*C)*B = 3*B+4*(C*B) := by ring
  have h₂ : (8+8*C)*B = 8*B+8*(C*B) := by ring
  have h₃ : 3*k/4*D = 3/4*(k*D) := by ring
  have h₄ : k/8*D = 1/8*(k*D) := by ring
  rw [h₁,h₃] at h
  rw [h₂,h₄]
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm] at h
    have : m ≤ (p-k/4)*m := le_mul_of_one_le_left hm (by linarith)
    linarith
  · rw [abs_of_nonpos hm] at h
    have h₅ : (4:ℝ)*(-m) ≥ 0 := by linarith
    have h₆ : k/4*(-m) ≤ 1*(-m) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h₇ : 4*m ≤ (p+k/4)*m := mul_le_mul_of_nonpos_right (by linarith) hm
    linarith

/-- The absorption of `κ` times 17.1 in (18.4), with the errors at most `κξ/4`. -/
private theorem absorb_numbers {C c k δ e a p m h D D₀ P P₁ t x g T M J : ℝ}
    (hC : 0 < C) (hk : 0 < k) (hk₁ : k ≤ 1) (hkC : k*(4*C+1) ≤ 1) (hδc : k*(C*δ) ≤ c)
    (hcoef : C*δ+a+k/16 ≤ 3*k/16) (he : e*(C+2) = 1/16) (hp : 2 ≤ p) (hp₃ : p ≤ 3)
    (hg : 0 ≤ g) (hx₀ : 0 ≤ x) (hh : 0 ≤ h) (hD₀ : 0 ≤ D) (ht : 0 ≤ t) (hP : 0 ≤ P)
    (hx : x = t+D+P+|m|) (hT : T ≤ e*x) (hM : |M| ≤ t) (hJ : J ≤ 2*t)
    (h₁ : D₀ ≤ C*(P₁+t+δ*g)+e*x) (h₂ : p*(m+h)+c*g ≤ J/2-M/6+(C*δ+a+k/16)*x)
    (h₃ : P₁ ≤ 4*P+4*h+e*x) (hD : D ≤ D₀+h+T) : m+k/8*D ≤ (8+8*C)*(t+P) := by
  have hM' := (abs_le.mp hM).1
  have hD' : D ≤ 4*C*P+(4*C+1)*h+C*t+C*δ*g+x/16 := by
    have h₄ : C*P₁ ≤ C*(4*P+4*h+e*x) := mul_le_mul_of_nonneg_left h₃ hC.le
    have h₅ : (C+2)*(e*x) = x/16 := by rw [← mul_assoc,mul_comm (C+2),he]; ring
    linarith
  have hkD : k*D ≤ k*(4*C*P+C*t)+h+c*g+k*x/16 := by
    have h₄ := mul_le_mul_of_nonneg_left hD' hk.le
    have h₅ : k*(4*C+1)*h ≤ 1*h := mul_le_mul_of_nonneg_right hkC hh
    have h₆ : k*(C*δ)*g ≤ c*g := mul_le_mul_of_nonneg_right hδc hg
    linarith
  have hkP : k*(4*C*P+C*t) ≤ 4*C*P+C*t := mul_le_of_le_one_left (by positivity) hk₁
  have hph : h ≤ p*h := le_mul_of_one_le_left hh (by linarith)
  have hcx : (C*δ+a+k/16)*x ≤ 3*k/16*x := mul_le_mul_of_nonneg_right hcoef hx₀
  have hmain : p*m+k*D ≤ 2*t+4*C*P+C*t+k/4*x := by linarith
  have hkt : k/4*(t+P) ≤ t+P := mul_le_of_le_one_left (by positivity) (by linarith)
  have hCt : 0 ≤ C*t := by positivity
  have hCP : 0 ≤ C*P := by positivity
  have hkey : p*m+3*k/4*D ≤ (3+4*C)*(t+P)+k/4*|m| := by
    rw [hx] at hmain; linarith
  exact final_algebra hk hk₁ hp hp₃ (by positivity) (by positivity) (by positivity) hkey

theorem upper_bound {ε : ℝ} (hI : SectionInputs ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : HomogeneousSequence, s.Valid ε →
      ∀ᶠ i in atTop, s.mu i+c*s.discrepancy i ≤ C*s.budget i := by
  have hI' := hI
  obtain ⟨C,c,δ₀,hC,hc,hδ₀,hδ₁,hI⟩ := hI
  -- the weight of 17.1, then `δ`, then `q`
  let k := min 1 (1/(4*C+1))
  have hk : 0 < k := lt_min one_pos (by positivity)
  have hk₁ : k ≤ 1 := min_le_left _ _
  have hkC : k*(4*C+1) ≤ 1 := by
    have := min_le_right (1:ℝ) (1/(4*C+1))
    rwa [le_div_iff₀ (by positivity)] at this
  let δ := min δ₀ (min (c/(C*k)) (k/(16*C)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by positivity) (by positivity))
  have hδδ : δ ≤ 1 := (min_le_left _ _).trans (hδ₁.trans (by norm_num))
  have hδc : k*(C*δ) ≤ c := by
    have h₁ : δ ≤ c/(C*k) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  have hδk : C*δ ≤ k/16 := by
    have h₁ : δ ≤ k/(16*C) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  obtain ⟨a,ha,hq⟩ := (hI δ hδ (min_le_left _ _)).1
  obtain ⟨q,hq,haq,hq₀⟩ := (hq.and ((ha.eventually_le_const (by positivity : 0 < k/16)).and
    (eventually_gt_atTop 0))).exists
  have hη := cut_pos hδ hq₀
  have hηδ := cut_le hδ hq₀
  let e := 1/(16*(C+2))
  have he : 0 < e := by positivity
  have heC : e*(C+2) = 1/16 := by simp only [e]; field_simp
  refine ⟨k/8,8+8*C,by positivity,by positivity,fun s hs => ?_⟩
  obtain ⟨T,G,hG,hT,hpair,hsum⟩ := hq s hs
  filter_upwards [eventually_good hs,hG,hpair e he,
    mean_gain_bound hI' hs hC hδ hδδ hq₀ hT hsum (by positivity : 0 < k/16),
    leafProjection_eventually hI' hs hδ hδδ hq₀ he,
    tail_littleO hI' hs hη e he] with i hg hGi h₁ h₂ h₃ ht
  have hξ := xi_pos hg
  have ht₀ := tail_nonneg hg (cut δ q)
  rw [abs_of_nonneg ht₀,abs_of_pos hξ] at ht
  have hm := missing_nonneg (δ := δ) hg
  have hD := discrepancy_le hg hη hδ
  have hD₀ := discrepancy_nonneg (s := s) (i := i)
  have hτ := tau_nonneg (s := s) (i := i)
  have hP := projection_nonneg (s := s) (i := i)
  obtain ⟨hπ₀,hπ₁⟩ := sqrt_two_pi_bounds
  exact absorb_numbers hC hk hk₁ hkC hδc (by linarith) heC hπ₀ hπ₁ hGi hξ.le hm hD₀ hτ hP
    rfl ht (abs_cubic_le hg) (pairCubic_le hg) h₁ h₂ h₃ hD

/-- `sum_tree`: Theorem H from the estimates of §§16 to 18 at every `ε ≤ 1/10`. -/
theorem H_of_section_inputs (hI : ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 → SectionInputs ε) : Stmt_H := by
  intro ε hε
  let ε' := min ε (1/10)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have h := hI ε' hε' (min_le_right _ _)
  obtain ⟨c,C,hc,hC,hU⟩ := upper_bound h
  refine ⟨c,C,hc,hC,fun s hs => ?_⟩
  have hs' : s.Valid ε' := valid_anti hs (min_le_left _ _)
  exact ⟨hU s hs',deficit_littleO h hs',fun b hb => tail_littleO h hs' hb⟩

end WindowHomogeneous
