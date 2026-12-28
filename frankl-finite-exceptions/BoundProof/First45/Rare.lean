module

public import BoundProof.First45.Classes
public import BoundProof.First45.Rows
public import Joined.First45.Hyper
public import BoundProof.First45.CaseZ

@[expose] public section

open Finset LastStretch One31
namespace First45

/-- the parameters of Section 5: `N = n - t`, `T = r d / N`, and `w` is the final small number -/
structure Par (w T : ℝ) (r t n N d : ℕ) : Prop where
  w0 : 0 < w
  w1 : w ≤ 1/28
  hT : T * N = r * d
  T5 : 5 ≤ T
  c1 : 2 * Real.exp (1 - T/2) ≤ w^14
  c2 : Real.exp (-(2*T/35)) ≤ w
  c3 : 2 * Real.exp 3 * T * Real.exp (-(T/2)) ≤ w
  c4 : 6 * T * Real.exp (-(T/2)) ≤ 1
  hN : N + t = n
  hr : 3 ≤ r
  N0 : 0 < N
  t0 : 0 < t
  d2 : 2*d < N
  hn : n ≤ r*d

variable {n d P a g : ℕ}

theorem frac_in (hP : P ≤ n) (ha : a ≤ n - P) (hg : g ≤ P) (Q : Finset ℕ → Prop) [DecidablePred Q] :
    (((rk n (a+g) P a).filter fun X => Q (X \ range P)).card : ℝ) =
      (rk n (a+g) P a).card * avg (Ico P n) a fun A => ind (Q A) := by
  rw [card_filter_ind, sum_rk_avg hP ha hg, card_rk hP]
  push_cast; congr 1
  rw [← avg_const (V := range P) (a := g) (by rwa [card_range]) (avg (Ico P n) a fun A => ind (Q A))]
  refine avg_congr fun G hG _ => avg_congr fun A hA _ => ?_
  rw [un_sdiff hA hG]

theorem frac_out (hP : P ≤ n) (ha : a ≤ n - P) (hg : g ≤ P) (Q : Finset ℕ → Prop) [DecidablePred Q] :
    (((rk n (a+g) P a).filter fun X => Q (X ∩ range P)).card : ℝ) =
      (rk n (a+g) P a).card * avg (range P) g fun G => ind (Q G) := by
  rw [card_filter_ind, sum_rk_avg hP ha hg, card_rk hP]
  push_cast; congr 1
  refine avg_congr fun G hG _ => ?_
  rw [← avg_const (V := Ico P n) (a := a) (by rwa [Nat.card_Ico]) (ind (Q G))]
  refine avg_congr fun A hA _ => ?_
  rw [un_inter hA hG]

/-- many labels in a window at the start of the block -/
theorem many_in {i y : ℕ} {x : ℝ} (hP : P ≤ n) (ha : a ≤ n - P) (hg : g ≤ P) (hi : i ≤ a) (hx : 0 ≤ x)
    (h : (a:ℝ) * y ≤ i * x * (n - P : ℕ)) :
    (((rk n (a+g) P a).filter fun X => i ≤ ((X \ range P) ∩ Ico P (P+y)).card).card : ℝ) ≤
      (rk n (a+g) P a).card * (Real.exp 1 * x)^i := by
  classical
  rw [frac_in hP ha hg (fun A => i ≤ (A ∩ Ico P (P+y)).card)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hc : (Ico P n).card = n - P := Nat.card_Ico _ _
  have hpos := choose_pos' (V := Ico P n) (a := a) (by rwa [hc])
  have h1 := prob_many (S := Ico P n) (T := Ico P (P+y) ∩ Ico P n) inter_subset_right (a := a) (by rwa [hc]) hi
  have h2 : avg (Ico P n) a (fun A => ind (i ≤ (A ∩ Ico P (P+y)).card)) =
      (((Ico P n).powersetCard a).filter fun A => i ≤ (A ∩ (Ico P (P+y) ∩ Ico P n)).card).card / (Ico P n).card.choose a := by
    unfold avg
    congr 1
    rw [card_filter_ind]
    refine sum_congr rfl fun A hA => ?_
    rw [inter_comm (Ico P (P+y)), ← inter_assoc, inter_eq_left.mpr (mem_powersetCard.mp hA).1]
  rw [h2, div_le_iff₀ hpos, mul_comm]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
  refine le_trans ?_ (pow_div_fac x hx i)
  gcongr
  have h3 : ((Ico P (P+y) ∩ Ico P n).card : ℝ) ≤ y := by
    have := card_le_card (inter_subset_left (s₁ := Ico P (P+y)) (s₂ := Ico P n))
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  rw [hc]
  rcases Nat.eq_zero_or_pos (n-P) with h0 | h0
  · rw [h0]; simp; positivity
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    refine le_trans ?_ h
    gcongr

/-- few labels in a window at the end of the exterior -/
theorem few_out {i y : ℕ} {q : ℝ} (hP : P ≤ n) (ha : a ≤ n - P) (hg : g ≤ P) (hy : y ≤ P) (hP0 : 0 < P)
    (h : q ≤ (g:ℝ) * y / P) :
    (((rk n (a+g) P a).filter fun X => ((X ∩ range P) ∩ Ico (P-y) P).card ≤ i).card : ℝ) ≤
      (rk n (a+g) P a).card * Real.exp (i - 3/5*q) := by
  classical
  rw [frac_out hP ha hg (fun G => (G ∩ Ico (P-y) P).card ≤ i)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have e1 : Real.exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.exp_one_gt_d9; norm_num; linarith
  have hT : Ico (P-y) P ⊆ range P := fun x hx => mem_range.mpr (mem_Ico.mp hx).2
  have h1 := mgf_exp (S := range P) hT (a := g) (by rwa [card_range]) (Real.exp_pos (-1))
  rw [Nat.card_Ico, card_range, Nat.sub_sub_self hy] at h1
  have h2 : avg (range P) g (fun G => ind ((G ∩ Ico (P-y) P).card ≤ i)) ≤
      avg (range P) g fun G => Real.exp i * Real.exp (-1)^(G ∩ Ico (P-y) P).card := by
    refine avg_mono fun G _ _ => ?_
    by_cases hc : (G ∩ Ico (P-y) P).card ≤ i
    · rw [ind_of hc, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.one_le_exp
      have : ((G ∩ Ico (P-y) P).card : ℝ) ≤ i := by exact_mod_cast hc
      linarith
    · rw [ind_not hc]; positivity
  refine h2.trans ?_
  rw [avg_mul_left]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h3 : (0:ℝ) ≤ (g:ℝ) * y / P := by positivity
  nlinarith

namespace Par
variable {w T : ℝ} {r t N : ℕ}
section
variable (H : Par w T r t n N d)
include H

theorem tTN : (t:ℝ) ≤ T * N := by
  rw [H.hT]; exact_mod_cast (show t ≤ n by have := H.hN; omega).trans H.hn

/-- the sizes of the block and the exterior of a class with few labels in the block -/
theorem small {j : ℕ} (hj : (r:ℝ)*j ≤ t*Real.exp (-(T/2))) : (r:ℝ)*j ≤ N/6 := by
  have h1 := H.tTN; have h2 := H.c4
  have h3 : (t:ℝ) * Real.exp (-(T/2)) ≤ T * N * Real.exp (-(T/2)) := by gcongr
  have h4 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

theorem small' {j : ℕ} (hj : (r:ℝ)*j ≤ t*Real.exp (-(T/2))) : 6*(r*j) ≤ N := by
  have := H.small hj
  exact_mod_cast (show 6*((r:ℝ)*j) ≤ N by linarith)

theorem dens {j : ℕ} : T * ((N:ℝ) - r*j) ≤ r * (d - j) := by
  have h1 := H.hT; have h2 := H.T5
  have : (0:ℝ) ≤ r*j := by positivity
  nlinarith

end

open Classical in
/-- **Lemma 4.3**, in the form of Section 5 -/
theorem rare (H : Par w T r t n N d) {j l : ℕ} (hjd : j ≤ d) (hj : (r:ℝ)*j ≤ t*Real.exp (-(T/2))) :
    (((rk n d (N-r*j) j).filter fun X => ¬ Good r n N (N-r*j) (l/7) X).card : ℝ) ≤ 3*w^l * (rk n d (N-r*j) j).card := by
  classical
  have hsm := H.small' hj
  have w0 := H.w0; have w1 := H.w1; have T5 := H.T5; have hr := H.hr; have N0 := H.N0; have hN := H.hN; have d2 := H.d2
  have hden := H.dens (j := j)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hjd
  obtain ⟨P, hP⟩ : ∃ P, N = r*j + P := Nat.exists_eq_add_of_le (by omega)
  have hP' : N - r*j = P := by omega
  rw [hP']
  have hPn : P ≤ n := by omega
  have hnP : n - P = t + r*j := by omega
  have hgP : g ≤ P := by omega
  have hP0 : 0 < P := by omega
  have ha : j ≤ n - P := by rw [hnP]; have := Nat.le_mul_of_pos_left j (show 0 < r by omega); omega
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hPR : (0:ℝ) < P := by exact_mod_cast hP0
  have hNR : (N:ℝ) = r*j + P := by rw [hP]; push_cast; ring
  have hden : T * P ≤ r * g := by rw [hNR] at hden; push_cast at hden; linarith
  set R := rk n (j+g) P j with hR
  let Y : ℕ → ℕ := fun i => ⌈2*(r:ℝ)/3*(i + l/7)⌉₊
  let A : ℕ → Finset (Finset ℕ) := fun i => R.filter fun X => i ≤ ((X \ range P) ∩ Ico P (P+2*r*i)).card
  let B : ℕ → Finset (Finset ℕ) := fun i => R.filter fun X => ((X ∩ range P) ∩ Ico (P-Y i) P).card ≤ i
  have hcov : (R.filter fun X => ¬ Good r n N P (l/7) X) ⊆
      (((Icc 1 j).filter fun i => l < 7*i).biUnion A) ∪ (((range (j+g+1)).filter fun i => Y i ≤ P).biUnion B) := by
    intro X hX
    obtain ⟨hX, hb⟩ := mem_filter.mp hX
    unfold Good at hb; push Not at hb
    obtain ⟨h, hh, hb⟩ := hb
    obtain ⟨x1, x2, x3⟩ := mem_rk.mp hX
    rcases le_total P h with hc | hc
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hc
      have h1 := cut_high (P := P) y X
      rw [x3] at h1
      have h2 : X ∩ Ico P (P+y) = (X \ range P) ∩ Ico P (P+y) := by
        ext x; simp only [mem_inter, mem_sdiff, mem_range, mem_Ico]
        constructor
        · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b⟩
        · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      set i := (X ∩ Ico P (P+y)).card with hi
      have h1' : ((X \ range (P+y)).card : ℝ) + i = j := by exact_mod_cast h1
      have h3 : (y:ℝ)/r/2 + l/7 < i := by
        have e : |((P+y:ℕ):ℝ) - P|/(2*r) = (y:ℝ)/r/2 := by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; field_simp
        have e2 : ((N:ℝ) - (P+y:ℕ))/r = j - y/r := by rw [hNR]; push_cast; field_simp; ring
        rw [e, e2] at hb; linarith
      have h4 : (0:ℝ) ≤ y/r := by positivity
      have h4' : (0:ℝ) ≤ (l:ℝ)/7 := by positivity
      have h5 : (l:ℝ) < 7*i := by linarith
      have h5' : l < 7*i := by exact_mod_cast h5
      have h6 : (y:ℝ) ≤ 2*r*i := by
        have : (y:ℝ)/r ≤ 2*i := by linarith
        rw [div_le_iff₀ hr0] at this; linarith
      have h6' : y ≤ 2*r*i := by exact_mod_cast h6
      refine mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h5'⟩, mem_filter.mpr ⟨hX, ?_⟩⟩)
      rw [hi, h2]
      exact card_le_card (inter_subset_inter_left (Ico_subset_Ico_right (Nat.add_le_add_left (by rwa [← h2]) P)))
    · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hc
      have h1 := cut_low hc X
      rw [x3] at h1
      set i := (X ∩ Ico h P).card with hi
      have h1' : ((X \ range h).card : ℝ) = j + i := by exact_mod_cast h1
      have hhR : (P:ℝ) = h + y := by exact_mod_cast hy
      have h3 : 2*(r:ℝ)/3*(i + l/7) < y := by
        have e : |(h:ℝ) - P|/(2*r) = (y:ℝ)/r/2 := by
          rw [hhR, show (h:ℝ) - (h+y) = -y by ring, abs_neg, abs_of_nonneg (by positivity)]; field_simp
        have e2 : ((N:ℝ) - h)/r = j + y/r := by rw [hNR, hhR]; field_simp; ring
        rw [e, e2, h1'] at hb
        have : (2:ℝ)/3*(i + l/7) < y/r := by linarith
        rw [lt_div_iff₀ hr0] at this; linarith
      have h4 : Y i ≤ y := Nat.ceil_le.mpr h3.le
      have h5 : i ≤ j + g := by rw [← x2]; exact card_le_card inter_subset_left
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, mem_filter.mpr ⟨hX, ?_⟩⟩)
      refine card_le_card fun x hx => ?_
      simp only [mem_inter, mem_range, mem_Ico] at hx ⊢
      exact ⟨hx.1.1, by omega, hx.2.2⟩
  have hA : ∀ i ∈ (Icc 1 j).filter (fun i => l < 7*i), ((A i).card : ℝ) ≤ R.card * (w^l * (1/8)^i) := by
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    have hi2 := (mem_Icc.mp hi).2
    have h1 := many_in (i := i) (y := 2*r*i) (x := 2*Real.exp (-(T/2))) hPn ha hgP hi2 (by positivity) (by
      rw [hnP]; push_cast
      have h2 : (0:ℝ) ≤ r*j := by positivity
      have h3 : (r:ℝ)*j ≤ (t + r*j)*Real.exp (-(T/2)) := by
        have := Real.exp_pos (-(T/2)); nlinarith
      have h4 : (0:ℝ) ≤ 2*i := by positivity
      nlinarith)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h2 : Real.exp 1 * (2*Real.exp (-(T/2))) ≤ w^14 := by
      have := H.c1
      rwa [sub_eq_add_neg, Real.exp_add, mul_left_comm] at this
    have h3 : w^7 ≤ 1/8 := by
      calc w^7 ≤ (1/28)^7 := by gcongr
        _ ≤ _ := by norm_num
    calc _ ≤ (w^14)^i := by gcongr
      _ = w^(7*i) * (w^7)^i := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ _ := by
        refine mul_le_mul (pow_le_pow_of_le_one w0.le (by linarith) (by omega)) (by gcongr) (by positivity) (by positivity)
  have hB : ∀ i ∈ (range (j+g+1)).filter (fun i => Y i ≤ P), ((B i).card : ℝ) ≤ R.card * (w^l * (1/2)^i) := by
    intro i hi
    have hi := (mem_filter.mp hi).2
    have h1 := few_out (i := i) (y := Y i) (q := 2*T/3*(i + l/7)) hPn ha hgP hi hP0 (by
      rw [le_div_iff₀ hPR]
      have h2 : 2*(r:ℝ)/3*(i + l/7) ≤ Y i := Nat.le_ceil _
      have h3 : (0:ℝ) ≤ 2/3*(i + l/7) := by positivity
      calc 2*T/3*(i + l/7) * P = (T*P) * (2/3*(i + l/7)) := by ring
        _ ≤ (r*g) * (2/3*(i + l/7)) := by gcongr
        _ = g * (2*(r:ℝ)/3*(i + l/7)) := by ring
        _ ≤ _ := by gcongr)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have e1 : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num; linarith
    calc _ ≤ Real.exp (l * (-(2*T/35)) + i * (-1)) := by
          apply Real.exp_le_exp.mpr
          have : (0:ℝ) ≤ i := Nat.cast_nonneg _
          nlinarith
      _ = Real.exp (-(2*T/35))^l * Real.exp (-1)^i := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
      _ ≤ _ := by have := H.c2; gcongr
  have h1 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)))
  push_cast at h1
  refine h1.trans ((add_le_add (sum_le_sum hA) (sum_le_sum hB)).trans ?_)
  rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have s1 : ∑ i ∈ (Icc 1 j).filter (fun i => l < 7*i), (1/8:ℝ)^i ≤ 1/4 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
    have := geom_tail (q := 1/8) (by norm_num) le_rfl 1 j
    linarith
  have s2 : ∑ i ∈ (range (j+g+1)).filter (fun i => Y i ≤ P), (1/2:ℝ)^i ≤ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
    exact sum_geometric_two_le _
  have h2 : (0:ℝ) ≤ R.card * w^l := by positivity
  nlinarith

end Par
end First45
