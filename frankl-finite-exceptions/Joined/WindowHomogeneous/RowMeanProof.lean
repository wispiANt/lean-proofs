module

public import Joined.WindowHomogeneous.Inputs
public import Joined.WindowHomogeneous.RowCutoff

@[expose] public section

/-! (16.1) for the leaf test of a homogeneous sequence: `RowMean`. -/

namespace WindowHomogeneous

open Finset WindowMerge Filter Window Window.Location
open scoped BigOperators Topology

/-- The mean cutoff `ET` of the leaf test, on the window `±36√log(1/τ)`. -/
noncomputable def leafCutoff (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : ℝ :=
  cutoffMean (s.d i) (s.N i-2*s.d i) (s.coeff i) (winR 36 (s.tau i)) (leaf s η δ i)

section
variable {d m N : ℕ} [NeZero d]

theorem card_pool (p : RowPos d m ≃ Fin N) : (referencePool p).card = d := by
  have h := score_eq (fun _ => (1:ℝ)) p
  unfold rowScore at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [card_rowSlots] at h; exact_mod_cast h

theorem rowMean_congr (v : Fin N → ℝ) (s : ℝ) {f g : Finset (Fin N) → ℝ}
    (h : ∀ U : Finset (Fin N), U.card = d → f U = g U) :
    rowMean d m v (rowRate d) s f = rowMean d m v (rowRate d) s g := by
  rw [rowMean_repr v _ s rowRate_floor.le,rowMean_repr v _ s rowRate_floor.le]
  refine sum_congr rfl fun n _ => ?_
  congr 2; funext p; rw [h _ (card_pool p)]

theorem cutoffMean_congr (v : Fin N → ℝ) (R : ℝ) {f g : Finset (Fin N) → ℝ}
    (h : ∀ U : Finset (Fin N), U.card = d → f U = g U) :
    cutoffMean d m v R f = cutoffMean d m v R g := by
  have : (fun s => rowMean d m v (rowRate d) s f) = fun s => rowMean d m v (rowRate d) s g := by
    funext s; exact rowMean_congr v s h
  unfold cutoffMean; rw [this]

theorem setMean_eq_expectation [Nonempty (RowPos d m ≃ Fin N)] (f : Finset (Fin N) → ℝ) :
    setMean d m f = expectation (slice N d) f := by
  have h := reference_pool_uniform (K := d) (I := Fin 0) (O := Fin m) (α := Fin N) f
  simp only [Fintype.card_fin,add_zero] at h
  unfold expectation slice
  rw [← h]
  change _ = (∑ p, f (referencePool p)*(1:ℝ))/_
  simp only [mul_one]; rfl
end

theorem rowScores_of_good {s : HomogeneousSequence} {i : ℕ} (h : Good s i) (hd : 6 ≤ s.d i)
    (hτ : 8*s.tau i ≤ 1) :
    RowScores (s.d i) (s.N i-2*s.d i) (s.N i) (s.coeff i) (s.tau i) := by
  have h₂ : 2*s.d i ≤ s.N i := Nat.mul_le_mul_right _ h.two_le
  exact ⟨abs_coeff_le,h.scores.2.1,square_sum h,by omega,hd,tau_pos h,hτ⟩

theorem abs_leafMean_le {s : HomogeneousSequence} {i : ℕ} (h : Good s i) {η δ : ℝ} (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) : |leafMean s η δ i| ≤ (1+1/δ+1/η)*s.xi i := by
  have hδ₀ : 0 < δ := by linarith
  have h₁ := tail_le_discrepancy h hη (hηδ.trans hδ)
  have h₂ := missing_le_discrepancy h hδ₀ hδ
  have h₃ := tail_nonneg h η
  have h₄ := missing_nonneg (δ := δ) h
  have hD := discrepancy_nonneg (s := s) (i := i)
  have hx : s.discrepancy i ≤ s.xi i ∧ |s.mu i| ≤ s.xi i := by
    unfold HomogeneousSequence.xi
    have := tau_nonneg (s := s) (i := i); have := projection_nonneg (s := s) (i := i)
    have := abs_nonneg (s.mu i)
    constructor <;> linarith
  have h₅ : missing s δ i ≤ 1/δ*s.xi i := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hδ₀]; linarith
  have h₆ : s.tail η i ≤ 1/η*s.xi i := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hη]; linarith
  rw [leafMean_eq hη hδ₀]
  have := abs_le.mp hx.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem leaf_sub_le {s : HomogeneousSequence} {i : ℕ} {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (X : Row (s.N i)) :
    |leaf s η δ i X-s.threshold i X| ≤ |s.test i X-s.threshold i X| := by
  unfold leaf HomogeneousSequence.threshold
  split_ifs <;> first | exact le_rfl | (exfalso; linarith) | (simp)

theorem sigma_error {s : HomogeneousSequence} {i : ℕ} (h : Good s i) {m : ℕ} [NeZero (s.d i)]
    (R : RowScores (s.d i) m (s.N i) (s.coeff i) (s.tau i)) {η δ κ ω : ℝ} (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ₁ : δ ≤ 1) (hκ : 0 < κ) (hω : 0 < ω) (hratio : (s.d i:ℝ)/s.N i ≤ ω)
    (hA : ω*(4*(3*(1+1/δ+1/η))) ≤ κ) :
    |rootTau*(1-rowSigma (s.d i) (s.N i))*leafMean s η δ i| ≤ κ/4*s.xi i := by
  have hδ : 0 < δ := by linarith
  obtain ⟨r₁,r₂,r₃,r₄⟩ := rowSigma_facts R
  set ρ := rowSigma (s.d i) (s.N i)
  have hx₀ : 0 < s.xi i := (tau_pos h).trans_le tau_le_xi
  have hN₀ : (0:ℝ) < s.N i := by exact_mod_cast (by have := N_two_le h; omega : 0 < s.N i)
  have hρ : 1-ρ ≤ ω := by
    have : ρ^2 = 1-(s.d i:ℝ)/s.N i := by rw [r₃]; field_simp
    nlinarith
  have hρ' : 0 ≤ 1-ρ := by linarith
  have hrt := rootTau_pos; have hrt₁ := rootTau_le
  rw [abs_mul,abs_of_nonneg (by positivity)]
  have h₁ : rootTau*(1-ρ) ≤ 3*ω := mul_le_mul hrt₁ hρ hρ' (by norm_num)
  refine (mul_le_mul h₁ (abs_leafMean_le h hη hηδ hδ₁) (abs_nonneg _) (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_right hA hx₀.le
  linarith

theorem cubic_error {s : HomogeneousSequence} {i : ℕ} (h : Good s i) {κ : ℝ} (hκ : 0 < κ)
    (hdκ : 1+4/κ ≤ (s.d i:ℝ)) :
    |2/3*halfCubic (s.d i) (s.coeff i)-s.cubic i/3| ≤ κ/4*s.xi i := by
  have hr₀ : (0:ℝ) < s.r i := by exact_mod_cast (by have := h.two_le; omega : 0 < s.r i)
  have hd₀ : (0:ℝ) < s.d i := by exact_mod_cast h.d_pos
  have hN : (s.N i:ℝ) = s.r i*s.d i := by simp only [HomogeneousSequence.N,Nat.cast_mul]
  have hxτ := tau_le_xi (s := s) (i := i)
  have hx₀ : 0 < s.xi i := (tau_pos h).trans_le hxτ
  have hNd : (s.d i:ℝ) ≤ s.N i := by
    rw [hN]; exact le_mul_of_one_le_left hd₀.le (by
      exact_mod_cast (by have := h.two_le; omega : 1 ≤ s.r i))
  have hκ' : 0 < 4/κ := by positivity
  have hN₁ : 4/κ ≤ (s.N i:ℝ)-1 := by linarith
  have hN₂ : 0 < (s.N i:ℝ)-1 := by linarith
  have e : 2/3*halfCubic (s.d i) (s.coeff i)-s.cubic i/3 =
      s.cubic i/3*(1/((s.N i:ℝ)-1)) := by
    have : s.cubic i = s.d i*(∑ x, (s.coeff i x)^3)/s.N i := by
      unfold HomogeneousSequence.cubic; rw [hN]; field_simp
    rw [this]; unfold halfCubic; field_simp; ring
  have h₁ : 1/((s.N i:ℝ)-1) ≤ κ/4 := by
    rw [div_le_iff₀ hN₂]; rw [div_le_iff₀ hκ] at hN₁; linarith
  have h₂ : |s.cubic i/3| ≤ s.xi i := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have := abs_cubic_le h; have := abs_nonneg (s.cubic i); linarith
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < 1/((s.N i:ℝ)-1))]
  exact (mul_le_mul h₂ h₁ (by positivity) hx₀.le).trans (le_of_eq (mul_comm _ _))

/-- (16.1): the leaf cutoff satisfies `RowMean` with the absolute constant 6. -/
theorem rowMean_leafCutoff {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {q : ℕ} (hq : 0 < q) :
    RowMean 6 δ q s (leafCutoff s (cut δ q) δ) := by
  intro κ hκ
  set η := cut δ q
  have hη : 0 < η := cut_pos hδ hq
  have hηδ : η ≤ δ := cut_le hδ hq
  obtain ⟨ω,hω,hmain⟩ := row_cutoff (R₀ := 36) le_rfl (ε := κ/4) (by linarith)
  set A := 3*(1+1/δ+1/η) with hA
  have hA₀ : 0 < A := by positivity
  set ω₂ := min ω (κ/(4*A)) with hω₂
  have hω₂' : 0 < ω₂ := by positivity
  have hrR : Tendsto (fun i => (s.r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.1
  have hdR : Tendsto (fun i => (s.d i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  have hτ₀ := hs.2.2.2.1
  have hgood := eventually_good hs
  have hτin : Tendsto s.tau atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hτ₀,hgood.mono fun i h => tau_pos h⟩
  filter_upwards [hgood,hτin.eventually hmain,hs.2.1.eventually_ge_atTop 6,
    hτ₀.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    hrR.eventually_ge_atTop (1/ω₂),hdR.eventually_ge_atTop (1+4/κ),
    hs.2.2.2.2.eventually (gt_mem_nhds hω)] with i h hm hd hτ hr hdκ hdis
  have R := rowScores_of_good h hd (by linarith)
  have : NeZero (s.d i) := ⟨by omega⟩
  have := R.nonempty
  have hr₀ : (0:ℝ) < s.r i := by exact_mod_cast (by have := h.two_le; omega : 0 < s.r i)
  have hd₀ : (0:ℝ) < s.d i := by exact_mod_cast h.d_pos
  have hN : (s.N i:ℝ) = s.r i*s.d i := by simp only [HomogeneousSequence.N,Nat.cast_mul]
  have hratio : (s.d i:ℝ)/s.N i ≤ ω₂ := by
    rw [hN,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hω₂'] at hr
    nlinarith
  -- an extension of the leaf test off the slice
  let f : Finset (Fin (s.N i)) → ℝ := fun U =>
    if U.card = s.d i then leaf s η δ i U else rowHalf (s.coeff i) U
  have hslice {U : Finset (Fin (s.N i))} (hU : U.card = s.d i) :
      U ∈ slice (s.N i) (s.d i) := mem_powersetCard.mpr ⟨subset_univ _,hU⟩
  have hH (U : Finset (Fin (s.N i))) : rowHalf (s.coeff i) U = s.threshold i U := rfl
  have hf (U) : 0 ≤ f U ∧ f U ≤ 1 := by
    simp only [f]; split_ifs with hU
    · exact leaf_mem h (hslice hU)
    · rw [hH]; exact threshold_mem U
  have hfH (U : Finset (Fin (s.N i))) (hU : δ < |∑ x ∈ U, s.coeff i x|) :
      f U = rowHalf (s.coeff i) U := by
    simp only [f]; split_ifs with hc
    · have hV : s.V i U = ∑ x ∈ U, s.coeff i x := rfl
      unfold leaf rowHalf
      rw [hV]
      rcases lt_abs.mp hU with h₁ | h₁
      · rw [ite_eq_right (by linarith),ite_eq_left h₁,ite_eq_left (by linarith)]
      · rw [ite_eq_left (by linarith),ite_eq_right (by linarith)]
    · rfl
  have E₁ (F G : Finset (Fin (s.N i)) → ℝ) (hFG : ∀ U : Finset (Fin (s.N i)), U.card = s.d i →
      F U = G U) : setMean (s.d i) (s.N i-2*s.d i) F = s.average i G := by
    rw [setMean_eq_expectation]
    exact avg_congr fun U hU => hFG U (mem_powersetCard.mp hU).2
  have hfl (U : Finset (Fin (s.N i))) (hU : U.card = s.d i) : f U = leaf s η δ i U :=
    ite_eq_left hU
  have e₁ := E₁ f (leaf s η δ i) hfl
  have e₂ := E₁ (fun U => |f U-rowHalf (s.coeff i) U| *|∑ x ∈ U, s.coeff i x|)
    (fun X => |leaf s η δ i X-s.threshold i X| * |s.V i X|) fun U hU => by
      rw [hfl U hU]; rfl
  have e₃ := E₁ (fun U => |f U-rowHalf (s.coeff i) U|)
    (fun X => |leaf s η δ i X-s.threshold i X|) fun U hU => by rw [hfl U hU]; rfl
  have e₄ : cutoffMean (s.d i) (s.N i-2*s.d i) (s.coeff i) (winR 36 (s.tau i)) f =
      leafCutoff s η δ i := by
    exact cutoffMean_congr _ _ hfl
  have hdis' : s.average i (fun X => |leaf s η δ i X-s.threshold i X|) ≤ ω := by
    exact (avg_mono fun X _ => leaf_sub_le hη hδ X).trans hdis.le
  have key := hm R (hratio.trans (min_le_left _ _)) f hf δ hδ.le hδ₁ hfH (by rw [e₃]; exact hdis')
  rw [e₁,e₂,e₄] at key
  change |_-(rootTau*_*leafMean s η δ i-_)| ≤ 6*δ*leafDiscrepancy s η δ i+_ at key
  obtain ⟨r₁,r₂,r₃,r₄⟩ := rowSigma_facts R
  set ρ := rowSigma (s.d i) (s.N i)
  have hxτ := tau_le_xi (s := s) (i := i)
  have hx₀ : 0 < s.xi i := (tau_pos h).trans_le hxτ
  have hN₀ : (0:ℝ) < s.N i := by rw [hN]; positivity
  have a₁ := sigma_error h R hη hηδ hδ₁ hκ hω₂' (hratio) (by
    have := (min_le_right ω (κ/(4*A)))
    rwa [← hω₂,le_div_iff₀ (by positivity)] at this)
  have a₂ := cubic_error h hκ hdκ
  have a₃ : κ/4*s.tau i ≤ κ/4*s.xi i := mul_le_mul_of_nonneg_left hxτ (by linarith)
  have a₄ : 0 ≤ κ*s.xi i := by positivity
  change |leafCutoff s η δ i-(rootTau*leafMean s η δ i-s.cubic i/3)| ≤ _
  have b₁ := abs_le.mp key; have b₂ := abs_le.mp a₁; have b₃ := abs_le.mp a₂
  have e₅ : rootTau*(1-ρ)*leafMean s η δ i =
      rootTau*leafMean s η δ i-rootTau*ρ*leafMean s η δ i := by ring
  rw [e₅] at b₂
  rw [abs_le]; constructor <;> linarith

end WindowHomogeneous
