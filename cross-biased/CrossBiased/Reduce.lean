module

public import CrossBiased.Local

@[expose] public section
open Filter Topology Real
namespace CrossBiased
variable {L t m : ℕ} {p q : ℝ}

theorem adjust {r s : ℕ} (K : ℕ) (hk : 1 ≤ K)
    (hp : 1/4 ≤ p) (hq : q ≤ 1/2) (hpq : p ≤ q)
    (hu : (q-p)*L ≤ (K:ℝ)/8)
    (hr : r ≤ L) (hs : s ≤ L) :
    ∃ i j : ℕ, i ≤ L ∧ j ≤ L ∧ i+j = r+s ∧ i ≤ j+K ∧ j ≤ i+K ∧
      tail L p r*tail L q s ≤ tail L p i*tail L q j := by
  have a : 0 < p := by linarith
  have b : p < 1 := by linarith
  have c : 0 < q := by linarith
  have d : q < 1 := by linarith
  by_cases h : r+K < s
  · have u : (K:ℝ) ≤ ↑(s-1:ℕ)-(r:ℝ) := by
      rw [le_sub_iff_add_le]; exact_mod_cast (show K+r ≤ s-1 by omega)
    have e := improve_split a b c d (show s-1 ≤ L by omega) (show r ≤ s-1 by omega)
      (hu.trans (by
        rw [div_eq_mul_inv,mul_comm]
        exact mul_le_mul (by nlinarith) u (by positivity) (by nlinarith)))
    obtain ⟨i,j,w,x,y,z,l,o⟩ := adjust K hk hp hq hpq hu (show r+1 ≤ L by omega)
      (show s-1 ≤ L by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at e
    exact ⟨i,j,w,x,by omega,z,l,e.trans o⟩
  by_cases g : s+K < r
  · have e := improve_split c d a b (show r-1 ≤ L by omega) (show s ≤ r-1 by omega)
      (le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpq) (by positivity))
        (mul_nonneg (by have := sub_pos.mpr b; positivity)
          (sub_nonneg.mpr (by exact_mod_cast (show s ≤ r-1 by omega)))))
    obtain ⟨i,j,w,x,y,z,l,o⟩ := adjust K hk hp hq hpq hu (show r-1 ≤ L by omega)
      (show s+1 ≤ L by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r),mul_comm,mul_comm (tail L q (s+1))] at e
    exact ⟨i,j,w,x,by omega,z,l,e.trans o⟩
  exact ⟨r,s,hr,hs,rfl,by omega,by omega,le_rfl⟩
termination_by (r-s)+(s-r)
decreasing_by all_goals omega

theorem select_nat {U : Ultrafilter ℕ} {f : ℕ → ℕ} {K : ℕ}
    (h : ∀ᶠ m in U, f m ≤ K) : ∃ i, ∀ᶠ m in U, f m = i := by
  induction K with
  | zero => exact ⟨0,h.mono fun _ a => by omega⟩
  | succ K ih =>
    rcases Ultrafilter.eventually_or.mp (show ∀ᶠ m in U, f m ≤ K ∨ f m = K+1 from
      h.mono fun _ a => by omega) with e|e
    · exact ih e
    exact ⟨_,e⟩

theorem select_real {U : Ultrafilter ℕ} {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ m in U, f m ∈ Set.Icc 0 B) : ∃ z, Tendsto f U (𝓝 z) := by
  obtain ⟨z,_,e⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f)
    (le_principal_iff.mpr (show Set.Icc 0 B ∈ (U.map f : Filter ℝ) from h))
  exact ⟨z,e⟩

def Eligible (t : ℕ) (L r s : ℕ → ℕ) (m : ℕ) :=
  r m ≤ L m ∧ s m ≤ L m ∧ r m+s m = L m+t ∧ benchmark t m ≤ prodAt t L r s m

section
variable {U : Ultrafilter ℕ} {l r s : ℕ → ℕ}
  (ht : 2 ≤ t) (hm : Tendsto id (U : Filter ℕ) atTop) (hp : ∀ᶠ m in U, m%2 = (t-1)%2)
  (he : ∀ᶠ m in U, Eligible t l r s m)
include ht hm hp he

theorem length_top : Tendsto l U atTop := by
  rw [tendsto_atTop]
  intro K
  by_contra hn
  have b := (Ultrafilter.eventually_not.mpr hn).mono fun m h => le_of_not_ge h
  obtain ⟨L,hL⟩ := select_nat b
  obtain ⟨R,hR⟩ := select_nat ((he.and b).mono fun _ h => h.1.1.trans h.2)
  obtain ⟨S,hS⟩ := select_nat ((he.and b).mono fun _ h => h.1.2.1.trans h.2)
  have h := (matched_first ht hm hp).div_atTop (root_top hm)
  have u : Tendsto (benchmark t) U (𝓝 (1/4)) := by
    have a := h.add (tendsto_const_nhds (x := (1:ℝ)/4))
    rw [zero_add] at a
    refine a.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with m w
    simp only [id_eq] at *
    rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]
  have v : (1:ℝ)/4 ≤ tail L (1/2) R*tail L (1/2) S := by
    apply le_of_tendsto u
    filter_upwards [he,hL,hR,hS,hm.eventually (eventually_ge_atTop t)] with m e a b c d
    obtain ⟨i,j,k,w⟩ := e
    unfold prodAt at w
    rw [a,b,c] at w
    obtain ⟨x,y,z⟩ := bias_order ht d
    exact w.trans (mul_le_mul (tail_mono' x (by norm_num) (y.trans z).le ..)
      (tail_mono' (x.trans y) (by norm_num) z.le ..)
      (tail_nonneg' (x.trans y) (by linarith) ..) (tail_nonneg' (by norm_num) (by norm_num) ..))
  obtain ⟨m,e,a,b,c⟩ := (he.and (hL.and (hR.and hS))).exists
  obtain ⟨i,j,k,_⟩ := e
  exact (fair_strict ht (show R+S = L+t by omega) (by omega) (by omega)).not_ge v

theorem length_ratio (hl : Tendsto l U atTop) : ∃ z, Tendsto (ratio l) U (𝓝 z) := by
  let D : ℝ := 8*t
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hd : 1 ≤ D := by unfold D; linarith
  by_cases h : ∀ᶠ m in U, ratio l m ≤ 4*D
  · exact select_real (B := 4*D) (U := U) (h.mono fun _ a => ⟨by unfold ratio; positivity,a⟩)
  have hb := Ultrafilter.eventually_not.mpr h
  have hk := (((root_top hl).const_div_atTop 1).add
    ((root_top hm).const_div_atTop (2*D))).pow 2
  have hu := hk.eventually (gt_mem_nhds (show ((0:ℝ)+0)^2 < 1/16 by norm_num))
  have e : -(2*coeff t) ≤ -D*c₀/4 := by
    apply le_of_tendsto (matched_first ht hm hp)
    filter_upwards [hb,hu,he,hm.eventually (eventually_ge_atTop t),
      hl.eventually (eventually_gt_atTop 0)] with m b u a hm' hl'
    have mp : 0 < m := by change t ≤ m at hm'; omega
    obtain ⟨i,j,k,w⟩ := a
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub w (le_refl ((1:ℝ)/4))) (sqrt_nonneg _))
    apply large_length hd ht hm' k i j (le_of_not_ge b)
    simp only [id_eq] at u
    have e := mul_le_mul_of_nonneg_right u.le (Nat.cast_nonneg (α := ℝ) (l m))
    have f : (1+2*D*√(l m:ℝ)/√(m:ℝ))^2 =
        (1/√(l m:ℝ)+2*D/√(m:ℝ))^2*(l m:ℝ) := by
      conv_rhs => rhs; rw [←Real.sq_sqrt (Nat.cast_nonneg (l m))]
      rw [←mul_pow]
      congr 1
      field_simp
    rw [id_eq,f]
    linarith only [e]
  unfold D coeff at e
  nlinarith [cpos]
end
end CrossBiased
