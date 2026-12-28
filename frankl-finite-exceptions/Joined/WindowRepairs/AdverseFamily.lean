module

public import Joined.WindowRepairs.Band
public import Joined.WindowRepairs.Certificate
public import Joined.WindowRepairs.Links

@[expose] public section

/-! 18.6, steps 1 and 2: the family `F` and its second moment. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous Window.Location WindowSlices
open scoped BigOperators Topology

/-- The family `F` of 18.6 for exchanges of at most `j` labels. -/
structure AdverseRows (s : HomogeneousSequence) (i j : ℕ) (b C : ℝ) (F : Family (s.N i)) :
    Prop where
  card : ∀ X ∈ F, X.card = s.d i
  target : ∀ X ∈ F, ∃ Y ∈ support s i, Y.card = s.d i ∧ (X \ Y).card ≤ j
  lower : ∀ X ∈ F, -C ≤ score (s.coeff i) X
  upper : ∀ X ∈ F, score (s.coeff i) X ≤ -b+2*j*s.tau i

theorem card_sdiff_eq {N : ℕ} {X Y : Row N} (h : X.card = Y.card) :
    (X \ Y).card = (Y \ X).card := by
  have h₁ := card_sdiff_add_card_inter X Y
  have h₂ := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at h₂; omega

/-- Step 1: rows of `supp f` with moderate negative scores have density `≥ c₁ξ/2`. -/
theorem band_rows {s : HomogeneousSequence} {i : ℕ} (hi : Good s i) {b c₁ : ℝ} (hc₁ : 0 < c₁)
    (hτ : s.tau i ≤ 1) (h : c₁*s.xi i ≤ s.tail b i) :
    c₁/2*s.xi i ≤ dens (s.d i) ((slice (s.N i) (s.d i)).filter fun X => 0 < s.test i X ∧
      -(60/c₁+2) < score (s.coeff i) X ∧ score (s.coeff i) X < -b) := by
  classical
  have hS := scores_of_good hi
  have hτ₀ := hS.tau_pos
  let x₀ := 60/c₁+2
  have hx₀ : 2 ≤ x₀ := by have : 0 < 60/c₁ := by positivity
                          simp only [x₀]; linarith
  have hsl {X : Row (s.N i)} (hX : X.card = s.d i) : X ∈ slice (s.N i) (s.d i) :=
    mem_powersetCard.mpr ⟨subset_univ _,hX⟩
  have h₁ := band hS (f := s.test i) (fun X hX => hi.test_mem (hsl hX))
    (fun X hX x hx y hy hxy => hi.shifted.2 X (hsl hX) x hx y hy hxy) hx₀
  have h₂ : rowAvg (s.d i) univ (fun X => s.test i X*ind (score (s.coeff i) X ≤ -1)) ≤
      s.xi i := by
    refine le_trans (rowAvg_mono fun X _ hX => ?_) discrepancy_le_xi
    have h0 := hi.test_mem (hsl hX)
    change _ ≤ |s.test i X-s.threshold i X| * min 1 |score (s.coeff i) X|
    have hm : 0 ≤ min 1 |score (s.coeff i) X| := le_min zero_le_one (abs_nonneg _)
    by_cases hV : score (s.coeff i) X ≤ -1
    · have h₃ : s.threshold i X = 0 := by
        change (if 0 ≤ score (s.coeff i) X then (1:ℝ) else 0) = 0
        rw [ite_eq_right (by linarith)]
      rw [ind_true hV,h₃,sub_zero,abs_of_nonneg h0.1,abs_of_neg (by linarith),
        min_eq_left (by linarith)]
    · rw [ind_false hV,mul_zero]; positivity
  have hξ := tau_le_xi (s := s) (i := i)
  have h₃ : rowAvg (s.d i) univ (fun X => s.test i X*ind (score (s.coeff i) X ≤ -x₀)) ≤
      c₁/2*s.xi i := by
    have h₄ : x₀*rowAvg (s.d i) univ (fun X => s.test i X*ind (score (s.coeff i) X ≤ -x₀)) ≤
        30*s.xi i := by nlinarith
    have h₅ : 30*s.xi i ≤ x₀*(c₁/2*s.xi i) := by
      have h₆ : 30 ≤ x₀*(c₁/2) := by
        simp only [x₀]; rw [add_mul]
        have : 60/c₁*(c₁/2) = 30 := by field_simp; norm_num
        rw [this]; linarith
      have := mul_le_mul_of_nonneg_right h₆ (hτ₀.le.trans hξ)
      linarith
    exact le_of_mul_le_mul_left (h₄.trans h₅) (by linarith)
  have h₄ : s.tail b i ≤ rowAvg (s.d i) univ (fun X =>
      s.test i X*ind (score (s.coeff i) X ≤ -x₀)+ind (X ∈ (slice (s.N i) (s.d i)).filter
        fun X => 0 < s.test i X ∧ -x₀ < score (s.coeff i) X ∧ score (s.coeff i) X < -b)) := by
    refine rowAvg_mono fun X _ hX => ?_
    have h0 := hi.test_mem (hsl hX)
    change (if score (s.coeff i) X < -b then s.test i X else 0) ≤ _
    split_ifs with hV
    · by_cases hV' : score (s.coeff i) X ≤ -x₀
      · rw [ind_true hV',mul_one]; exact le_add_of_nonneg_right (ind_nonneg _)
      · rw [ind_false hV',mul_zero,zero_add]
        rcases h0.1.eq_or_lt with hf | hf
        · rw [← hf]; exact ind_nonneg _
        · rw [ind_true (mem_filter.mpr ⟨hsl hX,hf,not_le.mp hV',hV⟩)]; exact h0.2
    · exact add_nonneg (mul_nonneg h0.1 (ind_nonneg _)) (ind_nonneg _)
  rw [rowAvg_add] at h₄
  unfold dens
  linarith

/-- Step 2: a family `F` whose density in a pool of `m` rows has a small second moment. -/
theorem adverse_family {b c₁ : ℝ} (hc₁ : 0 < c₁) {m j : ℕ} (hm : 1 ≤ m) (hj : 0 < j)
    {ε : ℝ} {s : HomogeneousSequence} (hs : s.Valid ε) : ∀ᶠ i in atTop,
    c₁*s.xi i ≤ s.tail b i → ∃ F : Family (s.N i), AdverseRows s i j b (60/c₁+3) F ∧
      c₁/2*s.xi i ≤ dens (s.d i) F ∧
      rowAvg (m*s.d i) univ (fun U => (rowAvg (s.d i) U fun X => ind (X ∈ F))^2)*
        ((m:ℝ)^j*s.xi i) ≤ (1+3/c₁)*(dens (s.d i) F)^2 := by
  classical
  obtain ⟨B,c,k₀,hB,hc,hlink⟩ := link_square j hj
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx := xi_tendsto hs
  let G := B*((m:ℝ)^j)^(1+c)*(m:ℝ)^j
  have hG : 0 < G := by positivity
  have hsm : ∀ᶠ i in atTop, G*(s.xi i)^c ≤ c₁/4 := by
    have := (hx.rpow_const (Or.inr hc.le) (p := c)).const_mul G
    rw [Real.zero_rpow hc.ne',mul_zero] at this
    exact this.eventually_le_const (by positivity)
  have hτs : ∀ᶠ i in atTop, 2*j*s.tau i ≤ 1 := by
    have := hs.2.2.2.1.const_mul (2*(j:ℝ))
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [eventually_good hs,hsm,hτs,hs.1.eventually_ge_atTop (m+2),
    hs.2.1.eventually_ge_atTop k₀,hs.2.2.2.1.eventually_le_const one_pos]
    with i hi h₁ h₂ hr hd h₃
  intro ht
  have hS := scores_of_good hi
  have hτ := hS.tau_pos
  have hξ : 0 < s.xi i := xi_pos hi
  have hp := band_rows hi hc₁ h₃ ht
  set A := (slice (s.N i) (s.d i)).filter fun X => 0 < s.test i X ∧
      -(60/c₁+2) < score (s.coeff i) X ∧ score (s.coeff i) X < -b with hA
  let D := (slice (s.N i) (s.d i)).filter fun X => ∃ Y ∈ A, (X \ Y).card ≤ j
  have hcA {X} (hX : X ∈ A) : X.card = s.d i := (mem_powersetCard.mp (mem_filter.mp hX).1).2
  have hAD : A ⊆ D := fun X hX => mem_filter.mpr ⟨(mem_filter.mp hX).1,X,hX,by simp⟩
  have hD : AdverseRows s i j b (60/c₁+3) D := by
    have hx {X} (hX : X ∈ D) : X.card = s.d i ∧ ∃ Y ∈ A, (X \ Y).card ≤ j :=
      ⟨(mem_powersetCard.mp (mem_filter.mp hX).1).2,(mem_filter.mp hX).2⟩
    refine ⟨fun X hX => (hx hX).1,fun X hX => ?_,fun X hX => ?_,fun X hX => ?_⟩
    · obtain ⟨hXc,Y,hY,hXY⟩ := hx hX
      exact ⟨Y,mem_support.mpr (mem_filter.mp hY).2.1,hcA hY,hXY⟩
    · obtain ⟨hXc,Y,hY,hXY⟩ := hx hX
      have hc' : X.card = Y.card := hXc.trans (hcA hY).symm
      have := score_exchange hS.bound hτ.le hc'.symm (j := j) (by rwa [← card_sdiff_eq hc'])
      linarith [(mem_filter.mp hY).2.2.1]
    · obtain ⟨hXc,Y,hY,hXY⟩ := hx hX
      have := score_exchange hS.bound hτ.le (hXc.trans (hcA hY).symm) hXY
      linarith [(mem_filter.mp hY).2.2.2]
  have hNd : m*s.d i ≤ (univ : Row (s.N i)).card := by
    rw [card_univ,Fintype.card_fin]; exact Nat.mul_le_mul_right _ (by omega)
  have hpA : 0 ≤ dens (s.d i) A := rowAvg_nonneg fun _ _ _ => ind_nonneg _
  have hAle : dens (s.d i) A ≤ dens (s.d i) D := rowAvg_mono fun X _ _ => ind_mono (@hAD X)
  rcases le_total ((m:ℝ)^j*s.xi i) (dens (s.d i) D) with hbig | hsmall
  · refine ⟨D,hD,hp.trans hAle,?_⟩
    have h₄ : rowAvg (m*s.d i) univ (fun U => (rowAvg (s.d i) U fun X => ind (X ∈ D))^2) ≤
        dens (s.d i) D := by
      rw [dens,← rowAvg_pool (Nat.le_mul_of_pos_left (s.d i) hm) hNd]
      refine rowAvg_mono fun U _ hU => ?_
      have h₅ : 0 ≤ rowAvg (s.d i) U fun X => ind (X ∈ D) :=
        rowAvg_nonneg fun _ _ _ => ind_nonneg _
      have h₆ : (rowAvg (s.d i) U fun X => ind (X ∈ D)) ≤ 1 :=
        rowAvg_le (by rw [hU]; exact Nat.le_mul_of_pos_left _ hm) fun _ _ _ => ind_le_one _
      nlinarith
    have hD₀ : 0 ≤ dens (s.d i) D := hpA.trans hAle
    calc
      _ ≤ dens (s.d i) D*dens (s.d i) D := mul_le_mul h₄ hbig (by positivity) hD₀
      _ = 1*(dens (s.d i) D)^2 := by ring
      _ ≤ _ := by gcongr; have : 0 < 3/c₁ := by positivity
                  linarith
  · refine ⟨A,⟨fun X hX => hcA hX,fun X hX => hD.target X (hAD hX),fun X hX =>
      hD.lower X (hAD hX),fun X hX => hD.upper X (hAD hX)⟩,hp,?_⟩
    have h₄ := hlink (s.N i) (s.d i) m hd hi.d_pos
      (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)) hm
      (by simpa using hNd) A D (filter_subset _ _) (fun X hX => by
        simp only [sliceInterior,mem_filter,mem_powersetCard,subset_univ,true_and]
        refine ⟨hcA hX,fun Y hY hXY => mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _,hY⟩,X,hX,?_⟩⟩
        rwa [card_sdiff_eq (hY.trans (hcA hX).symm)])
    set p := dens (s.d i) A
    set x := s.xi i
    have h₅ : B*(dens (s.d i) D)^(1+c)*((m:ℝ)^j*x) ≤ c₁/4*x^2 := by
      calc
        _ ≤ B*((m:ℝ)^j*x)^(1+c)*((m:ℝ)^j*x) := by
          have := hpA.trans hAle
          gcongr
        _ = G*x^c*x^2 := by
          rw [Real.mul_rpow (by positivity) hξ.le,Real.rpow_add hξ,Real.rpow_one]
          simp only [G]; ring
        _ ≤ _ := by gcongr
    have h₆ : ((1:ℝ)/m)^(j+1)*p*((m:ℝ)^j*x) ≤ p*x := by
      have e : ((1:ℝ)/m)^(j+1)*(m:ℝ)^j = 1/m := by
        rw [pow_succ,mul_right_comm,← mul_pow,one_div_mul_cancel hm₀.ne',one_pow,one_mul]
      calc
        _ = ((1:ℝ)/m)^(j+1)*(m:ℝ)^j*(p*x) := by ring
        _ = 1/m*(p*x) := by rw [e]
        _ ≤ 1*(p*x) := by gcongr; rw [div_le_one hm₀]; exact hm₁
        _ = _ := one_mul _
    have h₇ : x ≤ 2/c₁*p := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc₁]; linarith
    calc
      _ ≤ (B*(dens (s.d i) D)^(1+c)+((1:ℝ)/m)^(j+1)*p)*((m:ℝ)^j*x) := by gcongr
      _ ≤ c₁/4*x^2+p*x := by rw [add_mul]; linarith
      _ ≤ c₁/4*(2/c₁*p)^2+p*(2/c₁*p) := by gcongr
      _ = 3/c₁*p^2 := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

end WindowRepairs
