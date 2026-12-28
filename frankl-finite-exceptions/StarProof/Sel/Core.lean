module

public import StarProof.LastStretch.Pad
public import StarProof.Sel.Small
public import StarProof.Sel.Pick
public import StarProof.Sel.Event

@[expose] public section

open Finset
namespace Sel
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {E : ι → Finset (Finset ℕ)} {d r t z m : ℕ} {i : ι}

/-- the number of `d`-sets that meet the last `t` points -/
theorem choose_drop (hd : 1 ≤ d) (hn : 1 ≤ m + t) :
    (((m+t).choose d : ℝ) - m.choose d) * (m + t) ≤ t * d * (m+t).choose d := by
  have h1 : ∀ j ≤ t, (m+j).choose d ≤ m.choose d + j * (m+t-1).choose (d-1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d-1, by omega⟩
      rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.add_sub_cancel] at *
      have h3 : (m+j).choose e ≤ (m+t-1).choose e := Nat.choose_le_choose _ (by omega)
      rw [add_mul, one_mul]; omega
  have h2 := h1 t le_rfl
  have h3 : (m+t) * (m+t-1).choose (d-1) = (m+t).choose d * d := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d-1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, m + t = q + 1 := ⟨m+t-1, by omega⟩
    rw [hq, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact Nat.add_one_mul_choose_eq q e
  have h2' : ((m+t).choose d : ℝ) ≤ m.choose d + t * (m+t-1).choose (d-1) := by exact_mod_cast h2
  have h3' : ((m:ℝ)+t) * (m+t-1).choose (d-1) = (m+t).choose d * d := by exact_mod_cast h3
  have h4 := mul_le_mul_of_nonneg_right h2' (by positivity : (0:ℝ) ≤ m + t)
  have e : ((m.choose d : ℝ) + t * (m+t-1).choose (d-1)) * (m+t) = m.choose d * (m+t) + t * (((m:ℝ)+t) * (m+t-1).choose (d-1)) := by ring
  rw [e, h3'] at h4
  linarith

theorem l_num {s l r ρ U : ℝ} (h1 : 0.51 * s ≤ U) (h2 : U ≤ ρ * r) (h3 : ρ * r ≤ 0.0136848 * r) (h4 : s + l = r)
    (h5 : 200 ≤ r) : 194 ≤ l := by norm_num at *; linarith

/-- the families as given: left-shifted `d`-sets on the old points, every transversal union small -/
structure Sys (I : Finset ι) (E : ι → Finset (Finset ℕ)) (r d t z m : ℕ) : Prop where
  ht : 2 ≤ t
  hr : 100 * t ≤ r
  hd : 2 ≤ d
  hI : I.card = r
  hM : r * d = z + m + 1
  hz : t ≤ z + 1
  hw : 100 * (r * d) ≤ 135 * (m + t)
  hw2 : t = 2 ∨ 100 * (r * d) ≤ 130 * (m + t)
  hE : ∀ i ∈ I, ∀ A ∈ E i, A ⊆ Ico z (z+m+t) ∧ A.card = d
  hLS : ∀ i ∈ I, LS z (E i)
  hUB : ∀ X : ι → Finset ℕ, (∀ i ∈ I, X i ∈ E i) → (I.biUnion X).card ≤ m

namespace Sys
variable (h : Sys I E r d t z m)
include h

theorem reals : (2:ℝ) ≤ t ∧ 100 * (t:ℝ) ≤ r ∧ (2:ℝ) ≤ d ∧ (r:ℝ) * d = z + m + 1 ∧ (t:ℝ) ≤ z + 1 ∧
    100 * ((r:ℝ) * d) ≤ 135 * (m + t) ∧ 200 * (t:ℝ) ≤ r * d ∧ 100 * ((t:ℝ) * d) ≤ r * d := by
  have h1 : (2:ℝ) ≤ t := by exact_mod_cast h.ht
  have h2 : 100 * (t:ℝ) ≤ r := by exact_mod_cast h.hr
  have h3 : (2:ℝ) ≤ d := by exact_mod_cast h.hd
  refine ⟨h1, h2, h3, by exact_mod_cast h.hM, by exact_mod_cast h.hz, by exact_mod_cast h.hw, ?_, ?_⟩
  · have := mul_le_mul h2 h3 (by norm_num) (by linarith : (0:ℝ) ≤ r); linarith
  · have := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ d); linarith

theorem dm : 3 * d + 3 * t ≤ m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.reals
  have h9 := mul_le_mul_of_nonneg_right (by linarith : (200:ℝ) ≤ r) (by linarith : (0:ℝ) ≤ d)
  have : 3 * (d:ℝ) + 3 * t ≤ m := by linarith
  exact_mod_cast this

/-- the excess `ρ`, with `q = t d / n` -/
theorem size : ∃ q ρ : ℝ, q = t * d / (m + t) ∧ q ≤ 0.0135 ∧ ρ * (1 - q) = q ∧ 0 < ρ ∧ ∀ i ∈ I, ((E i).card : ℝ) ≤
    m.choose d * (1 - xx z m d (E i) + ρ * (1 - bb z d (z+m) (E i))) := by
  have hdm := h.dm
  have hd := h.hd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.reals
  have hP : (0:ℝ) < m.choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have hn : (0:ℝ) < m + t := by positivity
  have hq : (t:ℝ) * d / (m + t) ≤ 0.0135 := by rw [div_le_iff₀ hn]; norm_num at *; linarith
  have hq0 : 0 < (t:ℝ) * d / (m + t) := by positivity
  have hq1 : 0 < 1 - (t:ℝ) * d / (m + t) := by norm_num at *; linarith
  refine ⟨_, (t:ℝ) * d / (m + t) / (1 - (t:ℝ) * d / (m + t)), rfl, hq, div_mul_cancel₀ _ hq1.ne', div_pos hq0 hq1, fun i hi => ?_⟩
  have h9 := choose_drop (m := m) (t := t) (by omega : 1 ≤ d) (by omega)
  set N : ℝ := ((m+t).choose d : ℝ)
  set M : ℝ := (m.choose d : ℝ)
  have h10 : (N - M)/M ≤ (t:ℝ) * d / (m + t) / (1 - (t:ℝ) * d / (m + t)) := by
    rw [div_le_div_iff₀ hP hq1]
    have : N - M ≤ (t:ℝ) * d / (m+t) * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      exact h9
    linarith
  have hb : 0 ≤ 1 - bb z d (z+m) (E i) := sub_nonneg.mpr (avg_le (by rw [Nat.card_Ico]; omega) fun _ _ _ => me_le _ _)
  rw [card_eq_level (h.hE i hi)]
  have h11 := count_level (m := m) (h.hLS i hi) (by omega : 1 ≤ d) (by omega) t
  have h12 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h10 hb) hP.le
  rw [← mul_assoc M, mul_div_cancel₀ _ hP.ne'] at h12
  rw [mul_add]
  exact h11.trans (add_le_add le_rfl h12)

set_option maxHeartbeats 2000000 in
/-- **Sections 2 to 4**: a family that uses the last points loses strictly -/
theorem no_top (hb : ∃ i ∈ I, bb z d (z+m) (E i) < 1) : ∏ i ∈ I, ((E i).card:ℝ) < (m.choose d:ℝ)^r := by
  classical
  by_contra hge
  push Not at hge
  have hdm := h.dm
  have hd := h.hd
  have hP : (0:ℝ) < m.choose d := by exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨htR, hrR, hdR, hMR, hzR, hwR, h200, h100⟩ := h.reals
  have hr2 : (200:ℝ) ≤ r := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hn0 : (0:ℝ) < m + t := by positivity
  obtain ⟨q, ρ, hq, hq1, hρq, hρ0, r3⟩ := h.size
  have hqpos : 0 < 1 - q := sub_pos.mpr (hq1.trans_lt (by norm_num))
  have hρ1 : ρ ≤ 0.0136848 := by
    apply le_of_mul_le_mul_right _ hqpos
    linarith only [hq1, hρq]
  set x : ι → ℝ := fun i => xx z m d (E i) with hx
  set b : ι → ℝ := fun i => 1 - bb z d (z+m) (E i) with hbd
  have hcm : (Ico z (z+m)).card = m := by rw [Nat.card_Ico]; omega
  have hx0 : ∀ i, 0 ≤ x i := fun i => avg_nonneg fun _ _ _ => me_nonneg _ _
  have hx1 : ∀ i, x i ≤ 1 := fun i => avg_le (by omega) fun _ _ _ => me_le _ _
  have hb0 : ∀ i, 0 ≤ b i := fun i => sub_nonneg.mpr (avg_le (by omega) fun _ _ _ => me_le _ _)
  have hbx : ∀ i ∈ I, b i ≤ 1 - x i := fun i hi =>
    sub_le_sub_left (xx_le_bb (h.hLS i hi) (by omega : 1 ≤ d) (by omega : d ≤ m)) _
  set w : ι → ℝ := fun i => 1 - x i + ρ * b i with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i =>
    add_nonneg (sub_nonneg.mpr (hx1 i)) (mul_nonneg hρ0.le (hb0 i))
  have hsz : ∀ i ∈ I, ((E i).card : ℝ) ≤ m.choose d * w i := r3
  have hprod : 1 ≤ ∏ i ∈ I, w i := by
    have h1 := hge.trans (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) hsz)
    rw [prod_mul_distrib, prod_const, h.hI] at h1
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hP r)
  have hwpos : ∀ i ∈ I, 0 < w i := fun i hi => lt_of_le_of_ne (hw0 i) fun e => by
    rw [prod_eq_zero hi e.symm] at hprod; norm_num at hprod
  have hlog : 0 ≤ ∑ i ∈ I, Real.log (w i) := by
    rw [← Real.log_prod fun i hi => (hwpos i hi).ne']
    exact Real.log_nonneg hprod
  have upper : ∀ i ∈ I, w i ≤ (1 - x i) * (1 + ρ) := fun i hi => by
    rw [mul_add, mul_one, mul_comm _ ρ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbx i hi) hρ0.le)
  have hx1' : ∀ i ∈ I, x i < 1 := fun i hi =>
    sub_pos.mp (pos_of_mul_pos_left ((hwpos i hi).trans_le (upper i hi)) (by positivity))
  have hw1 : ∀ i ∈ I, Real.log (w i) ≤ -x i + ρ * b i := fun i hi => by
    have := Real.log_le_sub_one_of_pos (hwpos i hi)
    simp only [hw] at this ⊢; linarith
  have hw2 : ∀ i ∈ I, Real.log (w i) ≤ Real.log (1 - x i) + ρ := fun i hi => by
    refine (Real.log_le_log (hwpos i hi) (upper i hi)).trans ?_
    rw [Real.log_mul (sub_pos.mpr (hx1' i hi)).ne' (by positivity)]
    exact add_le_add le_rfl (by simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ρ))
  -- the padded system
  set V := range (z+m+1) with hV
  have hVc : V.card = r * d := by rw [hV, card_range, h.hM]
  set D := Ds z m E with hD
  set α : ι → ℝ := fun i => 1 - ld V d (ms D i) with hαd
  have hα : ∀ i, b i ≤ α i := fun i =>
    sub_le_sub_left (ld_ds (z := z) (E := E) (i := i) (by omega : d ≤ m)) _
  have hα1 : ∀ i, α i ≤ 1 := fun i => sub_le_self _ (ld_nonneg (ms_nonneg i))
  have hVe : V.erase (z+m) = range (z+m) := range_erase (z+m)
  have hx0' : ∀ i, avg (range (z+m)) d (ms D i) ≤ x i := fun i => mean_ds (by omega)
  set a := ∑ i ∈ I, α i with ha
  have hxs : ∑ i ∈ I, x i ≤ ρ * a := by
    have h1 := hlog.trans (sum_le_sum hw1)
    rw [sum_add_distrib, sum_neg_distrib, ← mul_sum] at h1
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun i (_ : i ∈ I) => hα i) hρ0.le
    linarith
  have ha0 : 0 < a := by
    obtain ⟨j, hj, hb⟩ := hb
    refine lt_of_lt_of_le ?_ (sum_le_sum fun i (_ : i ∈ I) => hα i)
    exact sum_pos' (fun i _ => hb0 i) ⟨j, hj, by simp only [hbd]; linarith⟩
  have hinc : ∀ i ∈ I, Inc V (ms D i) := fun i hi => ds_inc (h.hLS i hi)
  have h200r : 200 ≤ r := by have := h.hr; have := h.ht; omega
  refine no_rainbow h.hI h.hM h.hUB (?_ : Rainbow d I V D)
  rcases le_or_gt (ρ * a) 0.882 with hsmall | hlarge
  · refine small_a (by omega) h200r h.hI hVc hinc hρ1 ha0 hsmall ?_
    rw [range_top, hVe]
    exact (sum_le_sum fun i _ => hx0' i).trans hxs
  -- the removed families
  set S := I.filter (fun i => 0.4 ≤ x i) with hS
  have hSI : S ⊆ I := filter_subset _ _
  obtain ⟨R, hR⟩ : ∃ R, R = I \ S := ⟨_, rfl⟩
  have hRI : R ⊆ I := hR ▸ sdiff_subset
  have hSR : S.card + R.card = r := by
    rw [hR, card_sdiff_of_subset hSI, h.hI]; have := card_le_card hSI; rw [h.hI] at this; omega
  have hSRr : (S.card:ℝ) + R.card = r := by exact_mod_cast hSR
  have hsplit : ∀ f : ι → ℝ, ∑ i ∈ S, f i + ∑ i ∈ R, f i = ∑ i ∈ I, f i := fun f => by
    rw [hR, add_comm]; exact sum_sdiff hSI
  have hS2 : ∀ i ∈ S, 0.4 ≤ x i := fun i hi => (mem_filter.mp hi).2
  have hR2 : ∀ i ∈ R, x i ≤ 0.4 := fun i hi =>
    le_of_not_gt fun hlt =>
      (mem_sdiff.mp (hR ▸ hi : i ∈ I \ S)).2 (mem_filter.mpr ⟨hRI hi, hlt.le⟩)
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ i ∈ S, -Real.log (1 - x i) := ⟨_, rfl⟩
  have hs0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have hY0 : 0 ≤ ∑ i ∈ R, x i := sum_nonneg fun i _ => hx0 i
  -- (2)
  have hbud : U + ∑ i ∈ R, x i ≤ ρ * (S.card + ∑ i ∈ R, α i) := by
    have h1 := hsplit fun i => Real.log (w i)
    have h2 := sum_le_sum fun i hi => hw2 i (hSI hi)
    have h3 := sum_le_sum fun i hi => (hw1 i (hRI hi)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hα i) hρ0.le))
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h2
    rw [sum_add_distrib, sum_neg_distrib, ← mul_sum] at h3
    rw [hU, sum_neg_distrib]
    linarith
  have hαS : ∑ i ∈ S, α i ≤ S.card := (sum_le_sum fun i _ => hα1 i).trans (by simp)
  have hαR : ∑ i ∈ R, α i ≤ R.card := (sum_le_sum fun i _ => hα1 i).trans (by simp)
  have hαs := hsplit α
  have hs1 : (S.card:ℝ) * 0.4 ≤ ρ * a := by
    have h1 := sum_le_sum hS2
    rw [sum_const, nsmul_eq_mul] at h1
    have := hsplit x
    linarith
  have hρa := mul_le_mul_of_nonneg_right hρ1 ha0.le
  have h62 : 62 ≤ ∑ i ∈ R, α i := by norm_num at *; linarith
  have hUs : 0.51 * (S.card:ℝ) ≤ U := by
    rw [hU, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [le_neg, Real.log_le_iff_le_exp (sub_pos.mpr (hx1' i (hSI hi)))]
    refine le_trans (b := 0.6) ?_ (Low.le_exp_neg 100 51 (by norm_num) (by norm_num) (by norm_num))
    linarith only [hS2 i hi]
  have hU0 : 0 ≤ U := le_trans (by positivity) hUs
  have hUr : U ≤ ρ * r := by
    have h1 : ρ * (S.card + ∑ i ∈ R, α i) ≤ ρ * r := mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    linarith
  have hρr := mul_le_mul_of_nonneg_right hρ1 hr0.le
  have hl194 : (194:ℝ) ≤ R.card := l_num hUs hUr hρr hSRr hr2
  -- the window
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = r * d / (m + t) := ⟨_, rfl⟩
  have hβn : β * (m + t) = r * d := by rw [hβd]; field_simp
  have hβ1 : 1 ≤ β := by rw [hβd, le_div_iff₀ hn0]; linarith
  have hβ2 : β ≤ 1.35 := by rw [hβd, div_le_iff₀ hn0]; norm_num at *; linarith
  have hqβ : 100 * q ≤ β := by rw [hq, hβd, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h100 hn0.le
  have hqr : q * r = t * β := by rw [hq, hβd]; ring
  have win : Win t β ρ r R.card U (z+1) := by
    refine ⟨htR, hβ1, hρ0.le, ?_, ?_, ?_, hUr, hl194, by linarith⟩
    · refine le_of_mul_le_mul_right ?_ hqpos
      have e : ρ * (100 - β) * (1 - q) = q * (100 - β) := by linear_combination (100 - β) * hρq
      rw [e]; linarith
    · refine le_of_mul_le_mul_right ?_ hqpos
      have e : ρ * r * (100 - β) * (1 - q) = (t * β) * (100 - β) := by linear_combination r * (100 - β) * hρq + (100 - β) * hqr
      rw [e]
      have := mul_le_mul_of_nonneg_left hqβ (by positivity : 0 ≤ (t:ℝ) * β)
      linarith
    · have e : ((z+1:ℕ):ℝ) = (β - 1) * (m + t) + t := by push_cast; linarith
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left h200 (by linarith : 0 ≤ β - 1)
      rw [← hβn] at h1
      linarith
  have hM399 : (399:ℝ) ≤ z + m := by linarith
  have hp : ∀ ρ0 : ℝ, ρ ≤ ρ0 → ((∑ _i ∈ S, d : ℕ):ℝ) ≤ ρ0/0.51 * (400/399) * ((z+m:ℕ):ℝ) := by
    intro ρ0 h0
    rw [sum_const, smul_eq_mul]; push_cast
    have h1 : 0.51 * ((S.card:ℝ) * d) ≤ ρ * (r * d) := by
      have := mul_le_mul_of_nonneg_right (hUs.trans hUr) (by linarith : (0:ℝ) ≤ d); linarith
    have h2 : ρ * (r * d) ≤ ρ0 * ((400/399) * (z + m)) := by
      rw [hMR]
      exact mul_le_mul h0 (by linarith) (by positivity) (hρ0.le.trans h0)
    have e : ρ0/0.51 * (400/399) * ((z:ℝ) + m) = (ρ0 * ((400/399) * (z + m)))/0.51 := by ring
    rw [e, le_div_iff₀ (by norm_num)]; linarith
  have hsub : range (z+m) ⊆ V := range_subset_range.mpr (by omega)
  have adm : Low.Adm S z m (fun _ => d) (fun i A => 1 - ms D i A) := by
    refine ⟨?_, fun i _ A => ?_, fun i hi A hA x hx y hy hyA hxy => ?_, fun i _ A B _ _ _ hAB => ?_⟩
    · have h1 := hp _ hρ1
      have h2 : (0:ℝ) ≤ ((z+m:ℕ):ℝ) := Nat.cast_nonneg _
      have h3 : ((∑ _i ∈ S, d : ℕ):ℝ) ≤ ((z+m:ℕ):ℝ) :=
        h1.trans (mul_le_of_le_one_left h2 (by norm_num))
      exact_mod_cast h3
    · by_cases hA : D i A
      · right; rw [ms_of hA]; ring
      · left; rw [ms_not hA]; ring
    · have := (hinc i (hSI hi)).mono hsub A hA x hx y hy hyA hxy
      simp only; linarith
    · exact congrArg (fun x : ℝ => 1 - x) (ds_dep A B hAB)
  have hdU : d ≤ (range (z+m)).card := by rw [card_range]; omega
  have hZ : Real.exp (-U) ≤ Low.ZZ S z m (fun _ => d) (fun i A => 1 - ms D i A) := by
    unfold Low.ZZ
    rw [hU, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
    rw [neg_neg, Real.exp_log (by linarith [hx1' i (hSI hi)]), avg_sub, avg_const hdU]
    exact sub_le_sub_left (hx0' i) _
  have hS51 : S = ∅ ∨ 0.51 ≤ U := by
    refine S.eq_empty_or_nonempty.imp_right fun e => le_trans ?_ hUs
    exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast e.card_pos)
  have hβt : (t:ℝ) = 2 ∨ β ≤ 1.3 := by
    refine h.hw2.imp (fun e => by rw [e]; norm_num) fun e => ?_
    have e' : 100 * ((r:ℝ) * d) ≤ 130 * (m + t) := by exact_mod_cast e
    rw [hβd, div_le_iff₀ hn0]; norm_num at *; linarith
  obtain ⟨lam, θ, row, hT⟩ := event win hβ2 hβt adm (by omega) hU0 hS51 hZ hp
  exact large_a (by omega) h.hI h.hM hinc hSI hR (fun i _ => hx0' i) hR2
    { hr := hr2, hsl := hSRr, hs0 := hs0, hU := hUs, hb := hbud, hY := hY0, hA1 := hαR, hA := h62
      hρ0 := hρ0.le, hρ := hρ1, row := row } hT

/-- the bound for left-shifted families, with its case of equality -/
theorem main : ∏ i ∈ I, (E i).card ≤ (m.choose d)^r ∧
    (∏ i ∈ I, (E i).card = (m.choose d)^r → ∀ i ∈ I, E i = (Ico z (z+m)).powersetCard d) := by
  have hdm := h.dm
  have hP : 0 < m.choose d := Nat.choose_pos (by omega)
  by_cases hb : ∃ i ∈ I, bb z d (z+m) (E i) < 1
  · have h1 := h.no_top hb
    have h2 : ∏ i ∈ I, (E i).card < (m.choose d)^r := by exact_mod_cast h1
    exact ⟨h2.le, fun e => absurd e h2.ne⟩
  push Not at hb
  have hPR : (0:ℝ) < m.choose d := by exact_mod_cast hP
  obtain ⟨_, ρ', _, _, _, r1, r3⟩ := h.size
  have hx0 : ∀ i, 0 ≤ xx z m d (E i) := fun i => avg_nonneg fun _ _ _ => me_nonneg _ _
  have h1 : ∀ i ∈ I, ((E i).card:ℝ) ≤ m.choose d * (1 - xx z m d (E i)) := fun i hi => by
    refine (r3 i hi).trans (mul_le_mul_of_nonneg_left ?_ hPR.le)
    have := mul_nonneg r1.le (sub_nonneg.mpr (hb i hi)); linarith
  have h2 : ∀ i ∈ I, (E i).card ≤ m.choose d := fun i hi => by
    have : ((E i).card:ℝ) ≤ m.choose d := (h1 i hi).trans (by nlinarith [hx0 i])
    exact_mod_cast this
  have h3 : ∏ i ∈ I, (E i).card ≤ (m.choose d)^r := by
    refine (prod_le_prod h2).trans ?_
    rw [prod_const, h.hI]
  refine ⟨h3, fun e i hi => ?_⟩
  have h4 : (E i).card = m.choose d := by
    have hp : ∏ j ∈ I, (E j).card ≠ 0 := by rw [e]; positivity
    refine (h2 i hi).eq_of_not_lt fun hlt => ?_
    have hlt' := prod_lt_prod₀ (fun j hj => Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hp j hj))
      h2 ⟨i, hi, hlt⟩
    simpa [prod_const, h.hI, e] using hlt'
  have h5 : xx z m d (E i) = 0 := by
    have := h1 i hi
    rw [h4] at this
    have h6 := hx0 i
    nlinarith
  have hcm : (Ico z (z+m)).card = m := by rw [Nat.card_Ico]; omega
  have h6 : ∀ A ∈ (Ico z (z+m)).powersetCard d, me (E i) A = 0 := by
    have : ∑ A ∈ (Ico z (z+m)).powersetCard d, me (E i) A = 0 := by
      unfold xx avg at h5
      rw [hcm] at h5
      exact (div_eq_zero_iff.mp h5).resolve_right hPR.ne'
    exact (sum_eq_zero_iff_of_nonneg fun A _ => me_nonneg _ _).mp this
  symm
  refine eq_of_subset_of_card_le (fun A hA => ?_) (by rw [h4, card_powersetCard, hcm])
  simpa [me] using h6 A hA

end Sys
end Sel
