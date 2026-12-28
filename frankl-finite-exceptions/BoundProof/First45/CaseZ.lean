module

public import BoundProof.First45.Tail
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Finset LastStretch One31
namespace First45

theorem geom_tail {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/8) (a N : ℕ) : ∑ y ∈ Icc a N, q^y ≤ 2 * (1/8)^a := by
  have h2 : ∑ y ∈ Icc a N, q^y ≤ ∑ i ∈ range (N+1-a), (1/8:ℝ)^a * (1/8)^i := by
    have : Icc a N = Ico a (N+1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [this, sum_Ico_eq_sum_range]
    refine sum_le_sum fun i _ => ?_
    rw [← pow_add]; exact pow_le_pow_left₀ h0 h1 _
  refine h2.trans ?_
  rw [← mul_sum]
  have h3 := geom_part (x := 1/8) (by norm_num) (by norm_num) (N+1-a)
  have : (0:ℝ) ≤ (1/8)^a := by positivity
  nlinarith

variable {α ε δ : ℝ} {z₀ r t n K g P₀ P : ℕ} {D : Finset (Finset ℕ)}

namespace Bd
variable (B : Bd α ε δ z₀ r t n K g P₀ 0 P D)
include B

open Classical in
/-- the sets of larger rank with a long window `y` -/
theorem count_y (hG : Big α ε z₀ r) {y : ℕ} (hy : y ≤ n - P) (hy2 : ε*r/2 < y) :
    ((D.filter fun E => ∃ j, 1 ≤ j ∧ (E \ range P).card = K + j ∧ (j:ℝ) + α*y ≤ (E ∩ Ico P (P+y)).card + z₀).card : ℝ) ≤
      8/3*(g/P) * ((n-P).choose K * P.choose g) * (16 * (2/(r:ℝ))^(α/2))^y := by
  classical
  have hPn : P ≤ n := by have := B.Pn; omega
  have hr := B.r8; have a0 := B.a0; have hP := B.Ppos; have hg := B.g1; have hW := B.Wpos; have e0 := B.e0
  set W : ℝ := (n-P).choose K * P.choose g
  set σ : ℝ := 8/3*(g/P) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ2 : σ ≤ 2 := by
    have : (g:ℝ)/P ≤ 5/8 := by rw [div_le_iff₀ hP]; exact B.g58
    rw [hσ]; linarith
  set s : ℝ := (2/(r:ℝ))^(α/2) with hs
  have hs0 : 0 ≤ s := by positivity
  let J := ((Icc 1 (min g y)) ×ˢ range (y+1)).filter fun p => p.2 ≤ K ∧ α/2*y ≤ p.2
  have hcov : (D.filter fun E => ∃ j, 1 ≤ j ∧ (E \ range P).card = K + j ∧ (j:ℝ) + α*y ≤ (E ∩ Ico P (P+y)).card + z₀) ⊆
      J.biUnion fun p => Sw n (K+g) P (K+p.1) (p.1+p.2) y := by
    intro E hE
    obtain ⟨h1, j, j1, j2, j3⟩ := mem_filter.mp hE
    have hz : (z₀:ℝ) ≤ α/2*y := by
      have := hG.b3
      have : α*(ε*r/2) ≤ α*y := by gcongr
      linarith
    have h4 : (j:ℝ) ≤ (E ∩ Ico P (P+y)).card := by
      have : 0 ≤ α/2*y := by positivity
      linarith
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show j ≤ (E ∩ Ico P (P+y)).card by exact_mod_cast h4)
    have h5 := cut_high (P := P) y E
    have h6 : (E ∩ Ico P (P+y)).card ≤ y := by
      have := card_le_card (inter_subset_right (s₁ := E) (s₂ := Ico P (P+y)))
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    have hE2 := B.F.card E h1
    have h7 : (E \ range P).card ≤ E.card := card_le_card sdiff_subset
    refine mem_biUnion.mpr ⟨(j, l), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨j1, le_min ?_ ?_⟩, mem_range.mpr ?_⟩, ?_, ?_⟩,
      mem_filter.mpr ⟨mem_rk.mpr ⟨B.F.sub E h1, hE2, j2⟩, hl.ge⟩⟩
    · change j ≤ g; omega
    · change j ≤ y; omega
    · change l < y + 1; omega
    · change l ≤ K; omega
    · change α/2*y ≤ (l:ℝ)
      rw [hl] at j3; push_cast at j3; linarith
  have h1 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
  rw [Nat.cast_sum] at h1
  refine h1.trans ?_
  have hS : ∀ p ∈ J, ((Sw n (K+g) P (K+p.1) (p.1+p.2) y).card : ℝ) ≤ σ * W * (4*s)^y := by
    intro p hp
    obtain ⟨hp, p3, p4⟩ := mem_filter.mp hp
    obtain ⟨p1, p2⟩ := mem_product.mp hp
    obtain ⟨p1, p1'⟩ := mem_Icc.mp p1; have p2 := mem_range.mp p2
    have h2 := Sw_ratio (n := n) (P := P) (K := K) (g := g) (w := y) hPn hy (l := p.2) (j := p.1)
      p3 (p1'.trans (min_le_left _ _)) (by have := B.Kn; have := B.hb; omega) B.gP' (ρ := 2/r) (σ := σ) (by positivity) hσ0 B.ratK B.ratg
    refine h2.trans ?_
    have h3 : (y.choose (p.1+p.2) : ℝ) ≤ 2^y := by exact_mod_cast Nat.choose_le_two_pow y _
    have h4 : (2/(r:ℝ))^p.2 ≤ s^y := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one (by linarith)]; linarith) p4
    have h5 : σ^p.1 ≤ σ * 2^y := by
      obtain ⟨j, hj⟩ : ∃ j, p.1 = j + 1 := ⟨p.1 - 1, by omega⟩
      rw [hj, pow_succ, mul_comm]
      have : j ≤ y := by have := p1'.trans (min_le_right _ _); omega
      calc _ ≤ σ * 2^j := by gcongr
        _ ≤ _ := by gcongr; norm_num
    calc _ ≤ 2^y * s^y * (σ * 2^y) * W := by gcongr
      _ = σ * W * ((2*2*s)^y) := by rw [mul_pow, mul_pow]; ring
      _ = _ := by norm_num
  refine (sum_le_sum hS).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hJ : (J.card : ℝ) ≤ 4^y := by
    have h2 : J.card ≤ y * (y+1) := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [card_product, Nat.card_Icc, card_range, Nat.add_sub_cancel]
      exact Nat.mul_le_mul_right _ (min_le_right _ _)
    have h3 : y * (y+1) ≤ 4^y := by
      have h4 := Nat.lt_two_pow_self (n := y)
      calc _ ≤ 2^y * 2^y := Nat.mul_le_mul h4.le h4
        _ = _ := by rw [← mul_pow]; norm_num
    exact_mod_cast h2.trans h3
  calc _ ≤ 4^y * (σ * W * (4*s)^y) := by gcongr
    _ = σ * W * ((4*4*s)^y) := by rw [mul_pow, mul_pow, mul_pow]; ring
    _ = _ := by norm_num

/-- the members of larger rank are fewer than `δ W` -/
theorem extrasZ (hG : Big α ε z₀ r) (ht : r ≤ 100*t) (hne : (D.filter fun E => K < (E \ range P).card).Nonempty) :
    ((D.filter fun E => K < (E \ range P).card).card : ℝ) < δ * ((n-P).choose K * P.choose g) := by
  classical
  have hr := B.r8; have a0 := B.a0; have hP := B.Ppos; have hg := B.g1; have hW := B.Wpos; have e0 := B.e0
  set W : ℝ := (n-P).choose K * P.choose g
  -- the property of a window
  let Q : Finset ℕ → ℕ → Prop := fun E y => y ≤ n - P ∧ ε*r/2 < y ∧ α^2*ε/640 * (g/P) * Real.exp (-(2*y/r)) < δ ∧
    ∃ j, 1 ≤ j ∧ (E \ range P).card = K + j ∧ (j:ℝ) + α*y ≤ (E ∩ Ico P (P+y)).card + z₀
  have hQ : ∀ E ∈ D.filter (fun E => K < (E \ range P).card), ∃ y, Q E y := by
    intro E hE
    obtain ⟨h1, h2⟩ := mem_filter.mp hE
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h2
    obtain ⟨y, y1, y2, y3, y4⟩ := B.long_window hG ht h1 (j := j+1) (by omega) (by omega)
    exact ⟨y, y1, y2, y3, j+1, by omega, by omega, y4⟩
  choose! Y hY using hQ
  obtain ⟨E₀, hE₀, hmin⟩ := exists_min_image _ Y hne
  set a := Y E₀
  obtain ⟨-, a2, a3, -⟩ := hY E₀ hE₀
  have hcov : (D.filter fun E => K < (E \ range P).card) ⊆ ((Icc a (n-P)).filter fun y : ℕ => ε*r/2 < (y:ℝ)).biUnion fun y : ℕ =>
      D.filter fun E => ∃ j, 1 ≤ j ∧ (E \ range P).card = K + j ∧ (j:ℝ) + α*y ≤ (E ∩ Ico P (P+y)).card + z₀ := by
    intro E hE
    obtain ⟨h1, h2, h3, h4⟩ := hY E hE
    exact mem_biUnion.mpr ⟨Y E, mem_filter.mpr ⟨mem_Icc.mpr ⟨hmin E hE, h1⟩, h2⟩, mem_filter.mpr ⟨(mem_filter.mp hE).1, h4⟩⟩
  have h1 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
  rw [Nat.cast_sum] at h1
  set q : ℝ := 16 * (2/(r:ℝ))^(α/2) with hq
  have hq0 : 0 ≤ q := by positivity
  set σ : ℝ := 8/3*(g/P) with hσ
  have hσ0 : 0 < σ := by positivity
  have h2 : ((D.filter fun E => K < (E \ range P).card).card : ℝ) ≤ σ * W * (2 * (1/8)^a) := by
    have h7 : ∑ y ∈ (Icc a (n-P)).filter (fun y : ℕ => ε*r/2 < (y:ℝ)), σ * W * q^y ≤ σ * W * (2 * (1/8)^a) := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      rw [← mul_sum]
      gcongr
      exact geom_tail hq0 hG.b4 _ _
    refine h1.trans ((sum_le_sum fun y hy => ?_).trans h7)
    obtain ⟨h3, h4⟩ := mem_filter.mp hy
    exact B.count_y hG (mem_Icc.mp h3).2 h4
  refine h2.trans_lt ?_
  -- compare with the missing sets
  have h3 : (1/8:ℝ)^a ≤ Real.exp (-(2*a)) := by
    have h4 : (1/8:ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
      have := Real.exp_one_lt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith [Real.exp_pos 1]
    calc _ ≤ (Real.exp (-2))^a := pow_le_pow_left₀ (by norm_num) h4 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have h5 : Real.exp (-(2*a)) ≤ Real.exp (-(2*a/r)) * Real.exp (-(ε*r/2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : 2*(a:ℝ)/r ≤ a := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h6 := hG.b5
  calc σ * W * (2 * (1/8)^a) ≤ σ * W * (2 * (Real.exp (-(2*a/r)) * Real.exp (-(ε*r/2)))) := by gcongr; exact h3.trans h5
    _ = ((g/P) * Real.exp (-(2*a/r)) * W) * (16/3 * Real.exp (-(ε*r/2))) := by rw [hσ]; ring
    _ ≤ ((g/P) * Real.exp (-(2*a/r)) * W) * (α^2*ε/640) := by gcongr
    _ = (α^2*ε/640 * (g/P) * Real.exp (-(2*a/r))) * W := by ring
    _ < _ := by gcongr

/-- **Theorem R, case `b = 0`** -/
theorem caseZ (hG : Big α ε z₀ r) (ht : r ≤ 100*t) (hδ : mis n P₀ K g D = δ) :
    D.card ≤ (model n (K+g) P₀ K).card ∧ (D.card = (model n (K+g) P₀ K).card → D = model n (K+g) P₀ K) := by
  classical
  have hPP : P₀ = P := by have := B.hb; omega
  subst hPP
  rcases (D.filter fun E => K < (E \ range P₀).card).eq_empty_or_nonempty with h | h
  · have hs : D ⊆ model n (K+g) P₀ K := by
      intro E hE
      refine mem_model.mpr ⟨B.F.sub E hE, B.F.card E hE, ?_⟩
      by_contra hn
      exact notMem_empty E (h ▸ mem_filter.mpr ⟨hE, by omega⟩)
    exact ⟨card_le_card hs, fun he => eq_of_subset_of_card_le hs he.ge⟩
  · have h1 := B.extrasZ hG ht h
    have hPn : P₀ ≤ n := by have := B.Pn; omega
    have h2 : (((rk n (K+g) P₀ K).filter fun X => ¬ X ∈ D).card : ℝ) = δ * ((n-P₀).choose K * P₀.choose g) := by
      rw [card_filter_ind, sum_rk_avg hPn B.Kn B.gP', ← hδ, mis]; ring
    have h3 : D.card + ((rk n (K+g) P₀ K).filter fun X => ¬ X ∈ D).card ≤
        (model n (K+g) P₀ K).card + (D.filter fun E => K < (E \ range P₀).card).card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun x hx hx' => absurd hx (mem_filter.mp hx').2)]
      refine (card_le_card (t := model n (K+g) P₀ K ∪ D.filter fun E => K < (E \ range P₀).card) ?_).trans (card_union_le _ _)
      intro E hE
      rcases mem_union.mp hE with hE | hE
      · by_cases h : K < (E \ range P₀).card
        · exact mem_union_right _ (mem_filter.mpr ⟨hE, h⟩)
        · exact mem_union_left _ (mem_model.mpr ⟨B.F.sub E hE, B.F.card E hE, by omega⟩)
      · obtain ⟨h1, h2, h3⟩ := mem_rk.mp (mem_filter.mp hE).1
        exact mem_union_left _ (mem_model.mpr ⟨h1, h2, h3.le⟩)
    have h4 : (((rk n (K+g) P₀ K).filter fun X => ¬ X ∈ D).card : ℝ) > (D.filter fun E => K < (E \ range P₀).card).card := by
      rw [h2]; exact h1
    have h5 := Nat.cast_lt.mp h4
    exact ⟨by omega, fun he => absurd he (by omega)⟩

end Bd

/-- **Theorem R** in mirrored labels, with the constants as data -/
theorem Rd.recover (R : Rd α ε δ z₀ r t n K g P₀ D) (hG : Big α ε z₀ r) (ht : r ≤ 100*t) (hδ : mis n P₀ K g D = δ) :
    D.card ≤ (model n (K+g) P₀ K).card ∧ (D.card = (model n (K+g) P₀ K).card → D = model n (K+g) P₀ K) := by
  obtain ⟨b, P, h1, h2, h3, h4⟩ := R.bad_block
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact Bd.caseZ ⟨R, h1, h2, h3, h4⟩ hG ht hδ
  · have := Bd.caseB ⟨R, h1, h2, h3, h4⟩ hb
    exact ⟨this.le, fun h => absurd h this.ne⟩

/-- the constants of Theorem R exist -/
theorem constants {α : ℝ} (a0 : 0 < α) : ∃ (z₀ : ℕ) (ε δ₀ : ℝ) (r₀ : ℕ), 0 < δ₀ ∧ 4/α * Real.log (40/α^2) ≤ z₀ ∧
    ε * (40 * (z₀ + 2)) = α ∧ δ₀ ≤ α^2*ε/2560 ∧ δ₀ * (10^6 * (z₀ + 2)^2) ≤ α^2 ∧ ∀ r : ℕ, r₀ ≤ r → 8 ≤ r ∧ Big α ε z₀ r := by
  obtain ⟨z₀, hz⟩ := exists_nat_ge (4/α * Real.log (40/α^2))
  have hc : (0:ℝ) < z₀ + 2 := by positivity
  set ε : ℝ := α / (40 * (z₀ + 2)) with hε
  have e0 : 0 < ε := by positivity
  refine ⟨z₀, ε, min (α^2*ε/2560) (α^2/(10^6 * (z₀+2)^2)), ?_⟩
  have hr : Filter.Tendsto (fun r : ℕ => (r:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have k1 : ∀ᶠ r : ℕ in Filter.atTop, 8 ≤ α * r := (hr.const_mul_atTop a0).eventually_ge_atTop _
  have k2 : ∀ᶠ r : ℕ in Filter.atTop, 800 * (z₀:ℝ) ≤ α * r := (hr.const_mul_atTop a0).eventually_ge_atTop _
  have k3 : ∀ᶠ r : ℕ in Filter.atTop, 4 * (z₀:ℝ) ≤ α * ε * r := (hr.const_mul_atTop (mul_pos a0 e0)).eventually_ge_atTop _
  have k4 : ∀ᶠ r : ℕ in Filter.atTop, 16 * (2/(r:ℝ))^(α/2) ≤ 1/8 := by
    have h1 : Filter.Tendsto (fun r : ℕ => 2/(r:ℝ)) Filter.atTop (nhds 0) := hr.const_div_atTop 2
    have h2 : Filter.Tendsto (fun r : ℕ => 16 * (2/(r:ℝ))^(α/2)) Filter.atTop (nhds (16 * (0:ℝ)^(α/2))) :=
      (h1.rpow_const (.inr (by positivity))).const_mul 16
    rw [Real.zero_rpow (by positivity), mul_zero] at h2
    exact h2.eventually_le_const (by norm_num)
  have k5 : ∀ᶠ r : ℕ in Filter.atTop, 16/3 * Real.exp (-(ε*r/2)) ≤ α^2*ε/640 := by
    have h1 : Filter.Tendsto (fun r : ℕ => ε*r/2) Filter.atTop Filter.atTop :=
      (hr.const_mul_atTop (show 0 < ε/2 by positivity)).congr fun r => by ring
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (16/3)
    rw [mul_zero] at h2
    exact h2.eventually_le_const (by positivity)
  obtain ⟨r₀, h⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 8).and (k1.and (k2.and (k3.and (k4.and k5)))))
  refine ⟨r₀, by positivity, hz, by rw [hε]; field_simp, min_le_left _ _, ?_, fun r hr => ?_⟩
  · calc _ ≤ α^2/(10^6 * (z₀+2)^2) * (10^6 * (z₀ + 2)^2) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h r hr
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Theorem R** in mirrored labels -/
theorem theoremR (α : ℝ) (a0 : 0 < α) (a1 : α ≤ 1/4) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ r₀ : ℕ, ∀ r t n K g P₀ : ℕ,
    ∀ D : Finset (Finset ℕ), r₀ ≤ r → r ≤ 100*t → 1 ≤ g → P₀ + (t + r*K) = n →
    (r:ℝ) * K ≤ (1 - 2*α) * (t + r*K) → (1 + 2*α) * P₀ ≤ r * g → (g:ℝ) ≤ 3/5 * P₀ → Fam r t n (K+g) D →
    mis n P₀ K g D ≤ δ₀ →
    D.card ≤ (model n (K+g) P₀ K).card ∧ (D.card = (model n (K+g) P₀ K).card → D = model n (K+g) P₀ K) := by
  obtain ⟨z₀, ε, δ₀, r₀, h1, h2, h3, h4, h5, h6⟩ := constants a0
  refine ⟨δ₀, h1, r₀, fun r t n K g P₀ D hr ht hg hn H1 H2 H3 F hm => ?_⟩
  obtain ⟨h7, h8⟩ := h6 r hr
  refine Rd.recover (α := α) (ε := ε) (z₀ := z₀) ⟨a0, a1, h2, h3, ?_, hm.trans h4, ?_, h7, F, hn, hg, H1, H2, H3, le_rfl⟩ h8 ht rfl
  · exact avg_nonneg fun _ _ _ => avg_nonneg fun _ _ _ => ind_nonneg _
  · exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans h5

end First45
