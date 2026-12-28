module

public import StarProof.Part.CaseCRow
public import StarProof.Part.CaseA2

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V U P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w a : ℕ} {f F : Finset ℕ → ℝ} {i : ι} {q τ : ℝ}

/-- the good event of Case C -/
def Good (D : ι → Finset ℕ → Prop) (I : Finset ι) (V : Finset ℕ) (u : ℕ) (i : ι) (P : Finset ℕ) : Prop :=
  (∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60) ∧ ld (V \ P) u (mn D (I.erase i)) ≤ 0.46

/-- indicator of the bad event, for blocks of size `u` -/
noncomputable def bad (D : ι → Finset ℕ → Prop) (I : Finset ι) (V : Finset ℕ) (u : ℕ) (i : ι) (P : Finset ℕ) : ℝ :=
  ind (P.card = u ∧ ¬ Good D I V u i P)

theorem numG {H σ κ : ℝ} (hH0 : 0 ≤ H) (hH : H ≤ 0.027) (hσ0 : 0 ≤ σ) (hσ : σ ≤ H)
    (hκ : κ = 1.0271 * (1.0271 * (0.28 - H)) ^ 2 + 3.165 * σ) (h : σ ≤ 0.36225 * H + κ * σ * 2.2188) :
    κ ≤ 0.335 ^ 2 := by
  have hA : ∀ c : ℝ, 1.0271 * (1.0271 * (0.28 - H)) ^ 2 + c * H ≤ max 0.085 (0.06936 + 0.027 * c) := by
    intro c
    have h1 : 1.0271 * (1.0271 * (0.28 - H)) ^ 2 ≤ 0.08495 - 0.5775 * H := by norm_num at *; nlinarith
    rcases le_total c 0.5775 with h2 | h2
    · refine le_max_of_le_left ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) hH0]
    · refine le_max_of_le_right ?_
      nlinarith [mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr h2)]
  have a1 : κ ≤ 0.155 := by
    refine le_trans ?_ ((hA 3.165).trans (by norm_num))
    rw [hκ]; norm_num at *; linarith
  have a2 : σ ≤ 0.5523 * H := by
    have := mul_le_mul_of_nonneg_right a1 hσ0
    norm_num at *; linarith
  have a3 : κ ≤ 0.1167 := by
    refine le_trans ?_ ((hA (3.165 * 0.5523)).trans (by norm_num))
    rw [hκ]; norm_num at *; linarith
  have a4 : σ ≤ 0.489 * H := by
    have := mul_le_mul_of_nonneg_right a3 hσ0
    norm_num at *; linarith
  refine le_trans ?_ ((hA (3.165 * 0.489)).trans (by norm_num))
  rw [hκ]; norm_num at *; linarith

section
variable (h : Inv D (l+1) u I V τ) (r : Rate l q) (g : Gr V (l+1) u v w)

include h r g in
/-- the bad event is rare -/
theorem Inv.bad_le (hi : i ∈ I) (hx : ∀ i ∈ I, avg V u (ms D i) ≤ 0.145) (hβ : ld V u (mn D I) ≤ 0.28) :
    avg V u (bad D I V u i) ≤ 0.011 := by
  have huV := uV r g; have hq := r.q0; have hqs := r.q_small
  have k1 : avg V u (fun P => ∑ j ∈ I.erase i, ind (0.60 < avg (V \ P) u (ms D j))) ≤ 0.0037 := by
    rw [avg_sum]
    have h1 : ∀ j ∈ I.erase i, avg V u (fun P => ind (0.60 < avg (V \ P) u (ms D j))) ≤
        (q ^ 2 / 0.455 ^ 2) * avg V u (ms D j) := by
      intro j hj
      have hxj := hx j (mem_of_mem_erase hj)
      have hc := cheb (V := V) (A := fun P => 0.60 < avg (V \ P) u (ms D j)) (t := 0.455) (by norm_num)
        (fun P _ _ hA => ?_) (dev0 r g (F := ms D j) (ms_bounds j))
      · refine hc.trans ?_
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (avg V u (ms D j))]) (sq_nonneg q)
      · refine le_trans ?_ (le_abs_self _)
        norm_num at *; linarith
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have hs : ∑ j ∈ I.erase i, avg V u (ms D j) ≤ (l + 1) * avg V u (mn D I) := by
      rw [← sum_mn r h.hI]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => avg_nonneg fun A _ _ => ms_nonneg j A
    have hH := h.mean_lt r
    have hH0 : 0 ≤ avg V u (mn D I) := mn_avg0
    set H := avg V u (mn D I)
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    have e : q ^ 2 / 0.455 ^ 2 * ((l + 1) * H) = (q * (l * q) + q ^ 2) * H / 0.455 ^ 2 := by ring
    rw [e, r.lq, div_le_iff₀ (by norm_num)]
    have : q * 1 + q ^ 2 ≤ 0.0278 := by nlinarith
    have := mul_le_mul this hH hH0 (by norm_num)
    norm_num at *; linarith
  have hb : ld V u (mn D (I.erase i)) ≤ 0.2876 := by
    rw [ld_erase r hi h.hI]
    have h1 : 0 ≤ ld V u (ms D i) := ld_nonneg fun A => ms_nonneg i A
    have := mul_le_mul_of_nonneg_left (by linarith : ld V u (mn D I) - ld V u (ms D i) ≤ 0.28) hq.le
    norm_num at *; linarith
  have k2 := h.last_fail r hi g (b := 0.2876) (c := 6.37) (C := 0.007) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb
  have h1 : avg V u (bad D I V u i) ≤ avg V u (fun P =>
      ∑ j ∈ I.erase i, ind (0.60 < avg (V \ P) u (ms D j)) + ind (0.2876 + 6.37 * q < ld (V \ P) u (mn D (I.erase i)))) := by
    refine avg_mono fun P _ _ => ?_
    have n2 : ∀ j ∈ I.erase i, 0 ≤ ind (0.60 < avg (V \ P) u (ms D j)) := fun j _ => ind_nonneg _
    have n3 := ind_nonneg (0.2876 + 6.37 * q < ld (V \ P) u (mn D (I.erase i)))
    unfold bad
    by_cases hg : P.card = u ∧ ¬ Good D I V u i P
    · rw [ind_of hg]
      by_cases h2 : 0.2876 + 6.37 * q < ld (V \ P) u (mn D (I.erase i))
      · rw [ind_of h2]; linarith [sum_nonneg n2]
      · have : ∃ j ∈ I.erase i, 0.60 < avg (V \ P) u (ms D j) := by
          by_contra hn; push Not at hn
          exact hg.2 ⟨hn, (not_lt.mp h2).trans (by norm_num at *; linarith)⟩
        obtain ⟨j, hj, h3⟩ := this
        have := single_le_sum (f := fun j => ind (0.60 < avg (V \ P) u (ms D j))) n2 hj
        rw [ind_of h3] at this
        linarith
    · rw [ind_not hg]; exact add_nonneg (sum_nonneg n2) n3
  rw [avg_add] at h1
  norm_num at *; linarith

include h g in
/-- the bad event is decreasing -/
theorem Inv.bad_anti : Inc V (fun P => -bad D I V u i P) := by
  intro P hP x hx y hy hyP hxy
  have hbig := g.big
  refine neg_le_neg ?_
  by_cases h1 : (insert y (P.erase x)).card = u ∧ ¬ Good D I V u i (insert y (P.erase x))
  · have hc : (insert y (P.erase x)).card = P.card := by
      rw [card_insert_of_notMem fun e => hyP (mem_of_mem_erase e), card_erase_add_one hx]
    have hPc : P.card = u := hc ▸ h1.1
    have h2 : P.card = u ∧ ¬ Good D I V u i P := by
      refine ⟨hPc, fun hG => h1.2 ⟨fun j hj => ?_, ?_⟩⟩
      · exact ((anti (u := u) (h.inc j (mem_of_mem_erase hj)) hP hx hy hyP hxy (by omega)).1).trans (hG.1 j hj)
      · exact ((anti (u := u) (mn_inc fun j hj => h.inc j (mem_of_mem_erase hj)) hP hx hy hyP hxy (by omega)).2).trans hG.2
    unfold bad; rw [ind_of h1, ind_of h2]
  · unfold bad; rw [ind_not h1]; exact ind_nonneg _

include h r g in
/-- the coefficients of the averaged linear part -/
theorem Inv.coef_le (hβ : ld V u (mn D I) ≤ 0.28) {x : ℕ} (hx : x ∈ V) :
    |coef V u (mn D I) x| ≤ 1.0271 * (0.28 - avg V u (mn D I)) := by
  have huV := uV' r g; have hu := g.hu; have hl := r.lR
  have hH := h.mean_lt r
  have h0 : 0 ≤ deg V u (mn D I) x := avg_nonneg fun _ _ _ => mn_nonneg _
  have h1 : deg V u (mn D I) x ≤ 0.28 := by
    refine le_trans ?_ hβ
    unfold deg ld
    rcases (le_top hx).eq_or_lt with e | e
    · rw [← e]
    · exact deg_mono (mn_inc h.inc) hx (top_mem ⟨x, hx⟩) e (by omega)
  have h2 : 0 ≤ avg V u (mn D I) := mn_avg0
  have hU := g.uR
  have h3 : ((V.card:ℝ) - 1) / (V.card - u) ≤ 1.0271 := by
    rw [g.cR]; push_cast
    have h5 := mul_le_mul_of_nonneg_right hl (by linarith : (0:ℝ) ≤ u)
    rw [div_le_iff₀ (by nlinarith)]
    norm_num at *; linarith
  have h4 : 0 ≤ ((V.card:ℝ) - 1) / (V.card - u) := by
    rw [g.cR]; push_cast
    exact div_nonneg (by nlinarith) (by nlinarith)
  unfold coef
  rw [abs_mul, abs_of_nonneg h4]
  have h5 : |deg V u (mn D I) x - avg V u (mn D I)| ≤ 0.28 - avg V u (mn D I) :=
    abs_le.mpr ⟨by norm_num at *; linarith, by linarith⟩
  exact mul_le_mul h3 h5 (abs_nonneg _) (by norm_num)

include h r g in
/-- the positive part of the averaged linear part -/
theorem Inv.gain (hβ : ld V u (mn D I) ≤ 0.28) :
    1.49 * avg V u (fun P => part V u (mn D I) P ^ 2) ≤ avg V u (fun P => max (part V u (mn D I) P) 0) := by
  have huV := uV r g; have hu := g.hu; have hl := r.lR
  have hbig := g.big
  have hH := h.mean_lt r
  have hH0 : 0 ≤ avg V u (mn D I) := mn_avg0
  have hσH : avg V u (fun P => part V u (mn D I) P ^ 2) ≤ avg V u (mn D I) :=
    (part_sq_le r g).trans (avg_sq_le mn_bounds)
  have hs := coef_sum hu huV (mn D I)
  have hf := fourth (by omega : 2 * u ≤ V.card) (by omega) hs fun x hx => h.coef_le r g hβ hx
  have hσ0 : 0 ≤ avg V u (fun P => part V u (mn D I) P ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h4F0 : 0 ≤ avg V u (fun P => part V u (mn D I) P ^ 4) := avg_nonneg fun _ _ _ => by positivity
  have hp : pi1 u V.card ≤ 1/38 := by
    unfold pi1
    rw [g.cR, div_le_iff₀ (by have := g.uR; have := g.lR; nlinarith)]
    push_cast; have := g.uR; nlinarith
  have hp0 : 0 ≤ pi1 u V.card := by unfold pi1; positivity
  change _ * avg V u (fun P => part V u (mn D I) P ^ 4) ≤ (_ + 3 * avg V u (fun P => part V u (mn D I) P ^ 2)) *
      avg V u (fun P => part V u (mn D I) P ^ 2) at hf
  have hhold : avg V u (fun P => part V u (mn D I) P ^ 2) ≤ 0.36225 * avg V u (mn D I) +
      2.2188 * avg V u (fun P => part V u (mn D I) P ^ 4) := by
    have e := avg_mul_part r g (mn D I) (mn D I)
    have e' : avg V u (fun P => part V u (mn D I) P * part V u (mn D I) P) = avg V u (fun P => part V u (mn D I) P ^ 2) :=
      avg_congr fun _ _ _ => by ring
    rw [← e', ← e, ← avg_mul_left, ← avg_mul_left, ← avg_add]
    refine avg_mono fun P _ _ => ?_
    have a1 := mn_nonneg (D := D) (I := I) P
    have a2 := mn_le (D := D) (I := I) P
    set y := part V u (mn D I) P
    set F := mn D I P
    have b1 : y ≤ 0.36225 + 2.2188 * y ^ 4 := by
      have : 0 ≤ (y - 0.483)^2 * ((y + 0.483)^2 + 2 * 0.483^2) := by positivity
      have : 0 ≤ y ^ 4 := by positivity
      norm_num at *; nlinarith
    have b2 := mul_le_mul_of_nonneg_left b1 a1
    have b3 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ 2.2188 * y^4)
    linarith
  set σ := avg V u (fun P => part V u (mn D I) P ^ 2) with hσ
  set H := avg V u (mn D I)
  set E4 := avg V u (fun P => part V u (mn D I) P ^ 4) with hE4
  set κ := 1.0271 * (1.0271 * (0.28 - H)) ^ 2 + 3.165 * σ with hκ
  have hE : E4 ≤ κ * σ := by
    set s := 1 - pi1 u V.card with hs'
    have s0 : 37/38 ≤ s := by linarith
    have s1 : s ≤ 1 := by linarith
    have hs2 : 0 < s ^ 2 := by positivity
    refine le_of_mul_le_mul_left (hf.trans ?_) hs2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hσ0
    have t1 : s ≤ s ^ 2 * 1.0271 := by nlinarith
    have t2 : 3 ≤ s ^ 2 * 3.165 := by nlinarith
    have := mul_le_mul_of_nonneg_right t1 (sq_nonneg (1.0271 * (0.28 - H)))
    have := mul_le_mul_of_nonneg_right t2 hσ0
    rw [hκ]; linarith
  have hκ1 := numG hH0 hH hσ0 hσH hκ (by linarith)
  have h4 := pos_part (c := coef V u (mn D I)) huV hs (y := 0.335) (by norm_num)
    (show E4 ≤ 0.335 ^ 2 * σ from hE.trans (mul_le_mul_of_nonneg_right hκ1 hσ0))
  change σ ≤ _ * avg V u (fun P => max (part V u (mn D I) P) 0) at h4
  norm_num at *; linarith
end
end Parts
