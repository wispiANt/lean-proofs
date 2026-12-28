module

public import Joined.WindowRepairs.Certificate
public import Joined.WindowRepairs.Pairs

@[expose] public section

/-! Lemma 18.5 in finite form: the probability that a uniform pool of `m` rows has a score
in `[δ/2,C₀m]` and is not repaired by `J` exchanges. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous WindowSlices
open scoped BigOperators

variable {N : ℕ} {v : Fin N → ℝ} {d k : ℕ} {β β₁ τ C w : ℝ}

/-- Steps 1 to 4: a pool that is not repaired has many interior failing rows, or two failing
rows, or an unusual row. -/
theorem bad_pool_row {A : Family N} {j J : ℕ} {U : Row N}
    (hs : Small v d (k+2) β β₁ τ C w) (hτ : 0 ≤ τ) (hd : 0 < d) (hK : 0 ≤ Km β₁ τ w)
    (hK₁ : Km β₁ τ w ≤ 1) (hj : 2*j*τ ≤ w) (hjJ : j ≤ J)
    (hU : U.card = (k+2)*d) (hsq : |sq v U-(k+2:ℕ)| ≤ β*(k+2:ℕ))
    (hlo : 5*w*(k+2:ℕ) ≤ score v U) (hhi : score v U ≤ C*(k+2:ℕ))
    (hrep : ¬Repairable A d (k+2) U J) :
    (Km β₁ τ w)^(k+1) ≤
      (k+2)*((Kp β₁ τ w)^k*√(k+1))*rowAvg d U (fun X => ind (Inner A v d j β C w X))+
      (seqAvg d (k+2) U (pairSum fun X => ind (X ∈ failing A v d w))+
        seqAvg d (k+2) U (fun t => (t.map fun X => ind (¬RowOk v β X)).sum)) := by
  classical
  have hm₀ : (0:ℝ) < (k+2:ℕ) := by exact_mod_cast (by omega : 0 < k+2)
  let μ : ℝ := score v U/(k+2:ℕ)
  have hμ₁ : 5*w ≤ μ := (le_div_iff₀ hm₀).mpr hlo
  have hμ₂ : μ ≤ C := (div_le_iff₀ hm₀).mpr hhi
  have hμ : |μ| ≤ C := by rw [abs_of_nonneg (by linarith [hs.w_pos])]; exact hμ₂
  have hnear : score v U-(k+2:ℕ)*μ = 0 := by simp only [μ]; field_simp; ring
  have hR : Rest v d (k+2) β μ w (k+2) U := by
    refine ⟨hU,le_rfl,?_,?_⟩
    · convert hsq using 2; ring
    · rw [hnear,abs_zero]; exact hs.w_pos.le
  refine (chain_lower hs hμ hK hK₁ hR).trans ?_
  refine le_trans ?_ (add_le_add (hit_count hs hμ hτ hd (inner_mild A v d j β C w) hR) le_rfl)
  rw [← seqAvg_add,← seqAvg_add]
  refine seqAvg_mono fun t ht => ?_
  have h₁ : 0 ≤ (t.map fun X => ind (Inner A v d j β C w X)).sum := List.sum_nonneg fun x hx => by
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _
  have h₂ : 0 ≤ (t.map fun X => ind (¬RowOk v β X)).sum := List.sum_nonneg fun x hx => by
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _
  have h₃ := pairSum_nonneg (φ := fun X => ind (X ∈ failing A v d w)) (fun _ => ind_nonneg _) t
  have h₄ := mul_nonneg (ind_nonneg (Hit v β μ w (k+2) U t)) h₁
  by_cases hbad : ∃ X ∈ t, ¬RowOk v β X
  · obtain ⟨X,hX,hh⟩ := hbad
    have := one_le_sum (φ := fun X => ind (¬RowOk v β X)) (fun _ => ind_nonneg _) hX
      (ind_true hh).ge
    linarith [ind_le_one (Chain v μ w (k+1+1) U t ∨ ∃ X ∈ t, ¬RowOk v β X)]
  by_cases hc : Chain v μ w (k+2) U t
  swap
  · rw [ind_false (fun hh => hh.elim hc hbad)]; positivity
  have hok : ∀ X ∈ t, RowOk v β X := by push Not at hbad; exact hbad
  have hn := chain_near (k := k+1) hs.w_pos hU (by
    have : (((k+1:ℕ):ℝ)+1) = (k+2:ℕ) := by push_cast; ring
    rw [this,hnear,abs_zero]; exact hs.w_pos.le) ht hc
  have := certificate (A := A) (j := j) (k := J) hs.w_pos (by linarith [hs.w_le]) hs.tau hτ hj hjJ
    hμ₁ hμ₂ ht hU hn hok hrep
  have hH : Hit v β μ w (k+2) U t := ⟨hc,hok⟩
  rw [ind_true (Or.inl hc),ind_true hH,one_mul]
  linarith

theorem square_split {L Q p a : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (h : L ≤ Q*p+a) : 1 ≤ 4*(Q/L)^2*p^2+2/L*a := by
  by_cases h₁ : L ≤ 2*a
  · have : 1 ≤ 2/L*a := by rw [div_mul_eq_mul_div,le_div_iff₀ hL]; linarith
    nlinarith [sq_nonneg (Q/L*p)]
  · have h₂ : 1 ≤ 2*(Q/L*p) := by
      rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hL]; linarith
    have h₃ : 0 ≤ 2/L*a := by positivity
    nlinarith

/-- Lemma 18.5 before the choice of the constants. `ρ` is the density of the failing rows. -/
theorem first_pool_mean (j : ℕ) (hj₀ : 0 < j) : ∃ (B c : ℝ) (k₀ : ℕ), 0 < B ∧ 0 < c ∧
    ∀ {N r d k J : ℕ} {v : Fin N → ℝ} {β β₁ τ C w : ℝ} (A : Family N), Scores r d v τ →
      Small v d (k+2) β β₁ τ C w → k₀ ≤ d → 18432 ≤ N → 5 ≤ r → k+2 ≤ r → 0 < β → β ≤ 1 →
      2 ≤ β*N → 0 < Km β₁ τ w → Km β₁ τ w ≤ 1 → 2*j*τ ≤ w → j ≤ J →
      let ρ := dens d (failing A v d w)
      let L := (Km β₁ τ w)^(k+1)
      let Q := (k+2)*((Kp β₁ τ w)^k*√(k+1))
      rowAvg ((k+2)*d) univ (fun U : Row N => ind ((5*w*(k+2:ℕ) ≤ score v U ∧
        score v U ≤ C*(k+2:ℕ)) ∧ ¬Repairable A d (k+2) U J)) ≤
        4*(Q/L)^2*(B*ρ^(1+c)+((1:ℝ)/(k+2:ℕ))^(j+1)*ρ)+
        2/L*((k+2).choose 2*(2*ρ^(3/4:ℝ)*ρ^(1/2:ℝ))+
          (k+2:ℕ)*(2*Real.exp (-(β^2/16*(1/τ^2)))))+
        2*Real.exp (-(β^2/16*((k+2:ℕ)/τ^2))) := by
  classical
  obtain ⟨B,c,k₀,hB,hc,hlink⟩ := link_square j hj₀
  refine ⟨B,c,k₀,hB,hc,?_⟩
  intro N r d k J v β β₁ τ C w A h hs hk₀ hN₀ hr₅ hkr hβ hβ₁ hβN hK hK₁ hj hjJ ρ L Q
  have hτ := h.tau_nonneg
  have hd := h.d_pos
  have hKp : 0 ≤ Kp β₁ τ w := Kp_pos_le hτ hs
  have hL : 0 < L := pow_pos hK _
  have hQ : 0 ≤ Q := by positivity
  have hmd : (k+2)*d ≤ (univ : Row N).card := by
    rw [card_univ,Fintype.card_fin,h.card]; exact Nat.mul_le_mul_right _ hkr
  have hdN : 5*d ≤ N := by rw [h.card]; exact Nat.mul_le_mul_right _ hr₅
  let fail : Row N → ℝ := fun X => ind (X ∈ failing A v d w)
  let I : Family N := (slice N d).filter fun X => Inner A v d j β C w X
  have hI : I ⊆ sliceInterior (univ : Row N) d j (failing A v d w) := fun X hX =>
    (mem_filter.mp hX).2.1
  have hIf : dens d I ≤ ρ := rowAvg_mono fun X hX hXc => ind_mono fun hh => by
    have := hI hh
    simp only [sliceInterior,mem_filter,mem_powersetCard] at this
    exact this.2 X ⟨hX,hXc⟩ (by simp)
  have h₁ := hlink N d (k+2) hk₀ hd (by omega) (by omega) (by simpa using hmd) I
    (failing A v d w) (failing_subset A v d w) hI
  have h₂ := sq_tail h (m := k+2) (by omega) hkr hβ hβ₁ hβN
  have h₃ := sq_tail h (m := 1) le_rfl (by omega) hβ hβ₁ hβN
  -- the two mean values over the pool
  have h₄ : rowAvg ((k+2)*d) univ (fun U => seqAvg d (k+2) U (pairSum fail)) ≤
      (k+2).choose 2*(2*ρ^(3/4:ℝ)*ρ^(1/2:ℝ)) := by
    rw [seqAvg_pool hmd,seqAvg_pairSum _ hmd]
    exact mul_le_mul_of_nonneg_left (two_exclusive hdN hN₀ (φ := fail) (ψ := fail)
      (fun X => ⟨ind_nonneg _,ind_le_one _⟩) (fun X => ⟨ind_nonneg _,ind_le_one _⟩))
      (Nat.cast_nonneg _)
  have h₅ : rowAvg ((k+2)*d) univ (fun U => seqAvg d (k+2) U
      (fun t => (t.map fun X => ind (¬RowOk v β X)).sum)) ≤
      (k+2:ℕ)*(2*Real.exp (-(β^2/16*(1/τ^2)))) := by
    rw [seqAvg_pool hmd,seqAvg_sum _ hmd]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [one_mul] at h₃
    simp only [Nat.cast_one,mul_one] at h₃
    refine (rowAvg_mono fun X _ _ => ind_mono fun hh => ?_).trans h₃
    exact not_le.mp hh
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIf (by positivity))))
      (by positivity : 0 ≤ 4*(Q/L)^2))
    (mul_le_mul_of_nonneg_left (add_le_add h₄ h₅) (by positivity : 0 ≤ 2/L))) h₂)
  rw [← rowAvg_add,← rowAvg_mul,← rowAvg_mul,← rowAvg_add,← rowAvg_add]
  refine rowAvg_mono fun U hU hUc => ?_
  have hcU : (k+2)*d ≤ U.card := hUc.ge
  have ha₁ : 0 ≤ seqAvg d (k+2) U (pairSum fail) :=
    seqAvg_nonneg hcU fun t _ => pairSum_nonneg (fun _ => ind_nonneg _) t
  have ha₂ : 0 ≤ seqAvg d (k+2) U (fun t => (t.map fun X => ind (¬RowOk v β X)).sum) :=
    seqAvg_nonneg hcU fun t _ => List.sum_nonneg fun x hx => by
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _
  by_cases hE : (5*w*(k+2:ℕ) ≤ score v U ∧ score v U ≤ C*(k+2:ℕ)) ∧ ¬Repairable A d (k+2) U J
  swap
  · rw [ind_false hE]
    exact add_nonneg (add_nonneg (by positivity) (by positivity)) (ind_nonneg _)
  rw [ind_true hE]
  by_cases hsq : β*(k+2:ℕ) < |sq v U-(k+2:ℕ)|
  · rw [ind_true hsq]
    have : 0 ≤ 4*(Q/L)^2*(rowAvg d U fun X => ind (X ∈ I))^2 := by positivity
    have : 0 ≤ 2/L*(seqAvg d (k+2) U (pairSum fail)+
      seqAvg d (k+2) U (fun t => (t.map fun X => ind (¬RowOk v β X)).sum)) := by positivity
    linarith
  rw [ind_false hsq,add_zero]
  have h₆ := bad_pool_row (A := A) (j := j) (J := J) hs hτ hd hK.le hK₁ hj hjJ hUc
    (not_lt.mp hsq) hE.1.1 hE.1.2 hE.2
  have h₇ : rowAvg d U (fun X => ind (Inner A v d j β C w X)) =
      rowAvg d U (fun X => ind (X ∈ I)) := rowAvg_congr fun X _ hXc => ind_congr
    ⟨fun hh => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hXc⟩,hh⟩,
      fun hh => (mem_filter.mp hh).2⟩
  rw [h₇] at h₆
  exact square_split hL (add_nonneg ha₁ ha₂) h₆

end WindowRepairs
