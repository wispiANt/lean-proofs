module

public import StarProof.Part.CaseA

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V U P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w a : ℕ} {F : Finset ℕ → ℝ} {i : ι} {q τ : ℝ}

theorem sq_pos_part (a δ : ℝ) : (max (a + δ) 0) ^ 2 ≤ (max a 0) ^ 2 + 2 * max a 0 * δ + δ ^ 2 := by
  have h1 := le_max_left a 0
  have h2 := le_max_right a 0
  rcases le_total (a + δ) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (max a 0 + δ)]
  · rw [max_eq_left h]; nlinarith

section
variable (h : Inv D (l+1) u I V τ) (r : Rate l q) (hi : i ∈ I) (g : Gr V (l+1) u v w)
include h r hi g

/-- the new barrier terms, summed over the event -/
theorem Inv.barrier {A : Finset ℕ → Prop} {b : ℝ} (hb : 0 ≤ b) (hz : (avg V u (fun P => ind (A P)) -
      avg V u (fun P => ind (A P)) ^ 2) / 4 ≤ avg V u (fun P => ind (A P)) ^ 2 * b ^ 2) :
    avg V u (fun P => ind (A P) *
      ∑ j ∈ I.erase i, (max (avg (V \ P) u (ms D j) - (τ + b * q)) 0) ^ 2) ≤
    avg V u (fun P => ind (A P)) * ∑ j ∈ I.erase i, (max (avg V u (ms D j) - τ) 0) ^ 2 +
      q * avg V u (mn D (I.erase i)) := by
  have hbig := g.big
  set S : Finset ℕ → ℝ := fun P => ind (A P) with hS
  set z := avg V u S with hzdef
  have hS0 : ∀ P, 0 ≤ S P := fun P => ind_nonneg _
  have hS1 : ∀ P, S P ≤ 1 := fun P => ind_le _
  have hz0 : 0 ≤ z := avg_nonneg fun P _ _ => hS0 P
  have hq := r.q0
  have e1 : q * avg V u (mn D (I.erase i)) = ∑ j ∈ I.erase i, q ^ 2 * avg V u (ms D j) := by
    rw [← mul_sum, sum_erase_mn r hi h.hI]
    linear_combination (- q * avg V u (mn D (I.erase i))) * r.lq
  rw [e1, mul_sum, ← sum_add_distrib]
  simp only [mul_sum]
  rw [avg_sum]
  refine sum_le_sum fun j _ => ?_
  set x := avg V u (ms D j) with hx
  set δ : Finset ℕ → ℝ := fun P => avg (V \ P) u (ms D j) - x with hδ
  have hdev : avg V u (fun P => δ P ^ 2) ≤ q ^ 2 * (x - x ^ 2) := dev0 r g (ms_bounds j)
  have hmean : avg V u δ = 0 := by
    rw [hδ, avg_sub, avg_const (by omega), avg_disj (by omega), hx]; ring
  have hcov := cov (V := V) (by omega) hS0 hS1 hmean
  rw [← hzdef] at hcov
  have hz1 : z ≤ 1 := avg_le (by omega) fun P _ _ => hS1 P
  have hSδ : avg V u (fun P => S P * δ P) ≤ z * (b * q) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine hcov.trans ?_
    have h1 : avg V u (fun P => δ P ^ 2) ≤ q ^ 2 / 4 := by
      nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg (x - 1/2))]
    have h2 : 0 ≤ z - z ^ 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_left h1 h2).trans ?_
    have := mul_le_mul_of_nonneg_left hz (sq_nonneg q)
    nlinarith
  set y := max (x - (τ + b * q)) 0 with hy
  have hy0 : 0 ≤ y := le_max_right _ _
  have hle : avg V u (fun P => S P * (max (avg (V \ P) u (ms D j) - (τ + b * q)) 0) ^ 2) ≤
      avg V u (fun P => S P * y ^ 2 + 2 * y * (S P * δ P) + δ P ^ 2) := by
    refine avg_mono fun P _ _ => ?_
    have a1 := sq_pos_part (x - (τ + b * q)) (δ P)
    have e2 : x - (τ + b * q) + δ P = avg (V \ P) u (ms D j) - (τ + b * q) := by simp only [hδ]; ring
    rw [e2, ← hy] at a1
    have := mul_le_mul_of_nonneg_left a1 (hS0 P)
    nlinarith [mul_le_mul_of_nonneg_right (hS1 P) (sq_nonneg (δ P))]
  refine hle.trans ?_
  rw [avg_add, avg_add, avg_mul_right, avg_mul_left]
  have h4 : y ^ 2 + 2 * y * (b * q) ≤ (max (x - τ) 0) ^ 2 := by
    have hbq : 0 ≤ b * q := by positivity
    rcases le_total (x - (τ + b * q)) 0 with h5 | h5
    · rw [hy, max_eq_right h5]; nlinarith [sq_nonneg (max (x - τ) 0)]
    · rw [hy, max_eq_left h5]
      have : x - τ ≤ max (x - τ) 0 := le_max_left _ _
      have h6 : 0 ≤ x - τ := by linarith
      have := pow_le_pow_left₀ h6 this 2
      nlinarith [sq_nonneg (b * q)]
  have h7 := mul_le_mul_of_nonneg_left hSδ (mul_nonneg zero_le_two hy0)
  have h8 := mul_le_mul_of_nonneg_left h4 hz0
  rw [← hzdef]
  nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg x)]

/-- the last point without row `i`: mean and tail for uniform removal -/
theorem Inv.last_fail {b c C : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hC : 0.25 * (1 - C) ≤ C * c ^ 2)
    (hx : ld V u (mn D (I.erase i)) ≤ b) :
    avg V u (fun P => ind (b + c * q < ld (V \ P) u (mn D (I.erase i)))) ≤ C :=
  last_quarter r g.hu mn_bounds hc hC0 hC1 hC le_rfl (by rw [g.hV]; ring)
    (mn_inc fun j hj => h.inc j (mem_of_mem_erase hj)) hx

omit g in
theorem Inv.ld_erase_le (g : Gr V (l+1) u v w) : ld V u (mn D (I.erase i)) ≤ ld V u (mn D I) + (1 - avg V u (ms D i)) * q := by
  rw [ld_erase r hi h.hI]
  have h1 := ld_ge r hi g (h.inc i hi)
  have h2 : ld V u (mn D I) ≤ 1 := by
    have := h.twenty; have : 0 ≤ avg V u (mn D I) := mn_avg0; linarith
  have := mul_le_mul_of_nonneg_left (by linarith : ld V u (mn D I) - ld V u (ms D i) ≤ 1 - avg V u (ms D i)) r.q0.le
  linarith

/-- **Case A**, `x > .4` -/
theorem Inv.caseA1 (hx : 0.4 < avg V u (ms D i)) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
  have hbig := g.big; have hq := r.q0
  set x := avg V u (ms D i) with hxd
  set β := ld V u (mn D I) with hβ
  set H := avg V u (mn D I) with hH
  have hx' := h.row_lt hi
  have hH1 := h.mean_lt r
  set A : Finset ℕ → Prop := fun P => D i P ∧ ld (V \ P) u (mn D (I.erase i)) ≤ β + 3.76 * q with hA
  set z := avg V u (fun P => ind (A P)) with hz
  have hz1 : z ≤ 1 := avg_le (by omega) fun P _ _ => ind_le _
  have hzl : 0.975 - x ≤ z := by
    have h1 : 1 ≤ avg V u (fun P => ind (A P) + ms D i P + ind (β + 0.6 * q + 3.16 * q < ld (V \ P) u (mn D (I.erase i)))) := by
      refine le_avg (by omega) fun P _ _ => ?_
      have a1 := ind_nonneg (A P)
      have a2 := ms_nonneg (D := D) i P
      have a4 := ind_nonneg (β + 0.6 * q + 3.16 * q < ld (V \ P) u (mn D (I.erase i)))
      by_cases b1 : D i P
      · by_cases b3 : β + 0.6 * q + 3.16 * q < ld (V \ P) u (mn D (I.erase i))
        · rw [ind_of b3]; linarith
        · rw [ind_of (show A P from ⟨b1, by have := not_lt.mp b3; norm_num at *; linarith⟩)]; linarith
      · rw [ms_not b1]; linarith
    rw [avg_add, avg_add] at h1
    have h2 := h.last_fail r hi g (b := β + 0.6 * q) (c := 3.16) (C := 0.025) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((h.ld_erase_le r hi g).trans (by
        have := mul_le_mul_of_nonneg_right (by norm_num at *; linarith : 1 - x ≤ 0.6) hq.le
        linarith))
    change 1 ≤ z + x + _ at h1
    norm_num at *; linarith
  have hz0 : 0 < z := by norm_num at *; linarith
  obtain ⟨k, hk0, hk⟩ := exists_k hz0 hz1
  have hxi : H ≤ x := by norm_num at *; linarith
  have hsel := sel_mean r hi g h.hI hH1 (A := A) hz hz0.le hk0 hk hxi
  obtain ⟨n1, n2⟩ := numA1 hx hx' hzl hz1 hk
  set Δ := x - 0.027 - 0.165 * k - 0.0243 / z with hΔ
  have hbar := h.barrier r hi g (A := A) (b := k/2) (by linarith) (by
    rw [← hz]; have : z - z ^ 2 = k ^ 2 * z ^ 2 := by linear_combination -z * hk
    rw [this]; exact le_of_eq (by ring))
  rw [← hz] at hbar
  set τ' := τ + k/2 * q with hτ'
  have hHi1 : avg V u (mn D (I.erase i)) ≤ 0.027 := by
    rw [avg_mn_erase r hi h.hI]
    have : q * (H - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
    linarith
  have key : ∃ P ⊆ V, P.card = u ∧ A P ∧ pot D (I.erase i) (V \ P) u τ' ≤ pot D I V u τ - 0.999 * Δ * q := by
    have hΔ0 : 0 < Δ := by norm_num at *; linarith
    have hpos : 0 < avg V u (fun P => ind (A P) * (pot D I V u τ - 0.999 * Δ * q - pot D (I.erase i) (V \ P) u τ')) := by
      have e1 : ∀ P, ind (A P) * (pot D I V u τ - 0.999 * Δ * q - pot D (I.erase i) (V \ P) u τ') =
          ind (A P) * (pot D I V u τ - 0.999 * Δ * q) - ind (A P) * avg (V \ P) u (mn D (I.erase i)) - 0.9 * (ind (A P) * ∑ j ∈ I.erase i,
            (max (avg (V \ P) u (ms D j) - τ') 0) ^ 2) := by
        intro P; unfold pot Gam; ring
      simp only [e1]
      rw [avg_sub, avg_sub, avg_mul_right, avg_mul_left, ← hz]
      have e2 : pot D I V u τ = H + 0.9 * ((max (x - τ) 0) ^ 2 + ∑ j ∈ I.erase i, (max (avg V u (ms D j) - τ) 0) ^ 2) := by
        unfold pot Gam; rw [← add_sum_erase _ _ hi]
      rw [e2]
      have h6 : 0 ≤ z * (max (x - τ) 0) ^ 2 := by positivity
      have h7 := mul_le_mul_of_nonneg_left hHi1 hq.le
      have h8 : z * (q * Δ) = z * (q * (x - 0.027 - 0.165 * k)) - 0.0243 * q := by rw [hΔ]; field_simp
      have h9 : 0 < z * (q * Δ) := by positivity
      norm_num at *; nlinarith
    obtain ⟨P, hP, hPc, h1⟩ := exists_pos hpos
    have hSP : 0 < ind (A P) := by
      rcases (ind_nonneg (A P)).lt_or_eq with h2 | h2
      · exact h2
      · rw [← h2, zero_mul] at h1; exact absurd h1 (lt_irrefl _)
    exact ⟨P, hP, hPc, of_ind hSP, by have := (mul_pos_iff_of_pos_left hSP).mp h1; linarith⟩
  obtain ⟨P, hP, hPc, ⟨g1, g2⟩, hpot⟩ := key
  have c1 := mul_le_mul_of_nonneg_right n1 hq.le
  have c2 := mul_le_mul_of_nonneg_right n2 hq.le
  have c3 : 0 ≤ k / 2 * q := by positivity
  refine h.next hi hP hPc g1 (τ' := τ') (by have := h.tau; linarith) (h.i1_next r ?_) ?_ ?_
  · norm_num at *; nlinarith [sq_nonneg q]
  · have h2 := h.I2
    norm_num at *; linarith
  · have h2 := h.I3
    norm_num at *; linarith

/-- the probability of passing the tests -/
theorem Inv.pass {y b c C C' : ℝ} (hx : ∀ j ∈ I, avg V u (ms D j) ≤ y) (hy : y < 0.60)
    (hxi : avg V u (mn D I) ≤ avg V u (ms D i)) (hC' : 0.00073 / (0.60 - y) ^ 2 ≤ C')
    (hc : 0 < c) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hC : 0.25 * (1 - C) ≤ C * c ^ 2) (hb : ld V u (mn D (I.erase i)) ≤ b) :
    1 - avg V u (ms D i) - C' - C ≤ avg V u (fun P => ind (D i P ∧ (∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60) ∧
      ld (V \ P) u (mn D (I.erase i)) ≤ b + c * q)) := by
  have hbig := g.big
  set A : Finset ℕ → Prop := fun P => D i P ∧ (∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60) ∧
      ld (V \ P) u (mn D (I.erase i)) ≤ b + c * q with hA
  have h1 : 1 ≤ avg V u (fun P => ind (A P) + ms D i P + ∑ j ∈ I.erase i, ind (0.60 < avg (V \ P) u (ms D j)) +
      ind (b + c * q < ld (V \ P) u (mn D (I.erase i)))) := by
    refine le_avg (by omega) fun P _ _ => ?_
    have a1 := ind_nonneg (A P)
    have a2 := ms_nonneg (D := D) i P
    have a3 : ∀ j ∈ I.erase i, 0 ≤ ind (0.60 < avg (V \ P) u (ms D j)) := fun j _ => ind_nonneg _
    have a3' := sum_nonneg a3
    have a4 := ind_nonneg (b + c * q < ld (V \ P) u (mn D (I.erase i)))
    by_cases b1 : D i P
    · by_cases b3 : b + c * q < ld (V \ P) u (mn D (I.erase i))
      · rw [ind_of b3]; linarith
      by_cases b2 : ∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60
      · rw [ind_of (show A P from ⟨b1, b2, not_lt.mp b3⟩)]; linarith
      · push Not at b2
        obtain ⟨j, hj, h2⟩ := b2
        have := single_le_sum a3 hj
        rw [ind_of h2] at this; linarith
    · rw [ms_not b1]; linarith
  rw [avg_add, avg_add, avg_add] at h1
  have h2 := (h.new_shares r hi g hx hy hxi).trans hC'
  have h3 := h.last_fail r hi g hc hC0 hC1 hC hb
  change _ ≤ avg V u (fun P => ind (A P))
  change 1 ≤ _ + avg V u (ms D i) + _ + _ at h1
  linarith

/-- **Case A**, `.30 < x ≤ .4` -/
theorem Inv.caseA2 (hx : 0.30 < avg V u (ms D i)) (hx' : ∀ j ∈ I, avg V u (ms D j) ≤ 0.4) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
  have hbig := g.big; have hq := r.q0
  have hH1 := h.mean_lt r
  have hxi : avg V u (mn D I) ≤ avg V u (ms D i) := by norm_num at *; linarith
  have hp := h.pass r hi g hx' (by norm_num) hxi (C' := 0.0185) (by norm_num) (b := ld V u (mn D I) + 0.7 * q) (c := 1.3) (C := 0.13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((h.ld_erase_le r hi g).trans (by
        have := mul_le_mul_of_nonneg_right (by norm_num at *; linarith : 1 - avg V u (ms D i) ≤ 0.7) hq.le
        linarith))
  set A : Finset ℕ → Prop := fun P => D i P ∧ (∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60) ∧
      ld (V \ P) u (mn D (I.erase i)) ≤ ld V u (mn D I) + 0.7 * q + 1.3 * q
  have hxi' := hx' i hi
  set z := avg V u (fun P => ind (A P)) with hz
  have hz1 : z ≤ 1 := avg_le (by omega) fun P _ _ => ind_le _
  have hz0 : 0 < z := by norm_num at *; linarith
  obtain ⟨k, hk0, hk⟩ := exists_k hz0 hz1
  refine h.pick r hi g (A := A) (e := 0.1) (fun P hA => ⟨hA.1, hA.2.1, fun h' hh => ?_⟩) hz hz0 hk0 hk hxi (by norm_num)
    (numA2 hx hxi' (by norm_num at *; linarith) hz1 hk)
  have := hA.2.2; have := h.twenty
  norm_num at *; linarith

/-- **Case A**, `.145 < x ≤ .30` with `α ≥ .72` -/
theorem Inv.caseA3 (hx : 0.145 < avg V u (ms D i)) (hx' : ∀ j ∈ I, avg V u (ms D j) ≤ 0.30) (hβ : ld V u (mn D I) ≤ 0.28) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
  have hbig := g.big; have hq := r.q0; have hqs := r.q_small
  have hH1 := h.mean_lt r
  have hxi : avg V u (mn D I) ≤ avg V u (ms D i) := by norm_num at *; linarith
  have hb : ld V u (mn D (I.erase i)) ≤ 0.2876 := by
    rw [ld_erase r hi h.hI]
    have h1 : 0 ≤ ld V u (ms D i) := ld_nonneg fun A => ms_nonneg i A
    have := mul_le_mul_of_nonneg_left (by linarith : ld V u (mn D I) - ld V u (ms D i) ≤ 0.28) hq.le
    norm_num at *; linarith
  have hp := h.pass r hi g hx' (by norm_num) hxi (C' := 0.0082) (by norm_num) (c := 6.37) (C := 0.007)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb
  set A : Finset ℕ → Prop := fun P => D i P ∧ (∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60) ∧
      ld (V \ P) u (mn D (I.erase i)) ≤ 0.2876 + 6.37 * q
  have hxi' := hx' i hi
  set z := avg V u (fun P => ind (A P)) with hz
  have hz1 : z ≤ 1 := avg_le (by omega) fun P _ _ => ind_le _
  have hz0 : 0.68 ≤ z := by norm_num at *; linarith
  have hz0' : 0 < z := by norm_num at *; linarith
  obtain ⟨k, hk0, hk⟩ := exists_k hz0' hz1
  refine h.pick r hi g (A := A) (e := 0) (fun P hA => ⟨hA.1, hA.2.1, fun h' hh => ?_⟩) hz hz0' hk0 hk hxi le_rfl
    (numA3 hx hz0 hk)
  have := hA.2.2
  norm_num at *; linarith
end
end Parts
