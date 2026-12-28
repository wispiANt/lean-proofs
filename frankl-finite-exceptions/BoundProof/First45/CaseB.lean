module

public import BoundProof.First45.Special
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset LastStretch One31
namespace First45

theorem geom_part {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/4) (N : ℕ) : ∑ l ∈ range N, x^l ≤ 1 + 4/3*x := by
  have h2 : ∑ l ∈ range N, x^l ≤ 1/(1-x) := by
    rw [geom_sum_eq (by linarith), ← neg_div_neg_eq]
    have : 0 ≤ x^N := by positivity
    gcongr <;> linarith
  refine h2.trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- the double geometric sum without its first term -/
theorem geom_two {a c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/4) (c0 : 0 ≤ c) (c1 : c ≤ 1/4) {J L : ℕ} (hJ : 1 ≤ J) (hL : 1 ≤ L) :
    ∑ p ∈ ((Icc 1 J) ×ˢ (range L)).erase (1, 0), a^p.1 * c^p.2 ≤ 2*a*(a+c) := by
  have hm : ((1, 0) : ℕ × ℕ) ∈ (Icc 1 J) ×ˢ (range L) :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, hJ⟩, mem_range.mpr hL⟩
  have h1 := sum_erase_add _ (fun p : ℕ × ℕ => a^p.1 * c^p.2) hm
  simp only [pow_one, pow_zero, mul_one] at h1
  rw [sum_product] at h1
  simp only [← mul_sum] at h1
  rw [← sum_mul] at h1
  have h2 : ∑ j ∈ Icc 1 J, a^j = a * ∑ j ∈ range J, a^j := by
    rw [mul_sum, range_eq_Ico, sum_Ico_eq_sum_range, Nat.sub_zero]
    have : Icc 1 J = Ico 1 (J+1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [this, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_one, Nat.zero_add]
  rw [h2] at h1
  have h3 := geom_part a0 a1 J
  have h4 := geom_part c0 c1 L
  have h5 : 0 ≤ ∑ l ∈ range L, c^l := sum_nonneg fun _ _ => by positivity
  have h6 : a * (∑ j ∈ range J, a^j) * ∑ l ∈ range L, c^l ≤ a * (1 + 4/3*a) * (1 + 4/3*c) := by gcongr
  have h7 : a * (1 + 4/3*a) * (1 + 4/3*c) ≤ a + 2*a*(a+c) := by
    have : a * (a * c) ≤ a * (c * (1/4)) := mul_le_mul_of_nonneg_left (by nlinarith) a0
    nlinarith [mul_nonneg a0 a0, mul_nonneg a0 c0]
  linarith

theorem choose_window {w i : ℕ} {x : ℝ} (hx : 0 ≤ x) (hw : (w:ℝ) ≤ i * x) : (w.choose i : ℝ) ≤ (Real.exp 1 * x)^i :=
  (Nat.choose_le_pow_div i w).trans (le_trans (by gcongr) (pow_div_fac x hx i))

variable {α ε δ : ℝ} {z₀ r t n K g P₀ b P : ℕ} {D : Finset (Finset ℕ)}

namespace Bd
variable (B : Bd α ε δ z₀ r t n K g P₀ b P D)
include B

theorem ratK : (K:ℝ) ≤ 2/r * ((n-P : ℕ) - K) := by
  have h1 := B.Kr; have h2 := B.r8; have h3 := B.a0
  have hM : ((n-P : ℕ):ℝ) = n - P := Nat.cast_sub (by have := B.Pn; omega)
  have h4 : (0:ℝ) ≤ (n-P : ℕ) := Nat.cast_nonneg _
  have h5 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  rw [← hM] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

theorem ratg : (g:ℝ) ≤ 8/3*(g/P) * (P - g) := by
  have h1 := B.g58; have h2 := B.Ppos; have h3 := B.g1
  have : (g:ℝ)/P ≤ 5/8 := by rw [div_le_iff₀ h2]; exact h1
  have e : 8/3*((g:ℝ)/P) * (P - g) = 8/3 * g * (1 - g/P) := by field_simp
  rw [e]; nlinarith

theorem Wpos : (0:ℝ) < (n-P).choose K * P.choose g := by
  have h1 := Nat.choose_pos (n := n-P) (k := K) (by have := B.Kn; have := B.hb; omega)
  have h2 := Nat.choose_pos B.gP'
  exact_mod_cast Nat.mul_pos h1 h2

/-- the members of rank `K + 1` with a label in the first `w` labels of the block -/
theorem special (hb1 : 1 ≤ b) {w : ℕ} (hw : w ≤ n - P) : (((Sw n (K+g) P (K+1) 1 w).filter fun E => E ∈ D).card : ℝ) ≤
    w * (2*ε * (8/3*(g/P)) * ((n-P).choose K * P.choose g)) := by
  classical
  have hPn : P ≤ n := by have := B.Pn; omega
  have h1 : (Sw n (K+g) P (K+1) 1 w).filter (fun E => E ∈ D) ⊆
      (Ico P (P+w)).biUnion fun i => (rk n (K+g) P (K+1)).filter fun E => E ∈ D ∧ i ∈ E := by
    intro E hE
    obtain ⟨h1, h2⟩ := mem_filter.mp hE
    obtain ⟨h1, h3⟩ := mem_filter.mp h1
    obtain ⟨i, hi⟩ := card_pos.mp h3
    obtain ⟨h4, h5⟩ := mem_inter.mp hi
    exact mem_biUnion.mpr ⟨i, h5, mem_filter.mpr ⟨h1, h2, h4⟩⟩
  have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card h1).trans card_biUnion_le)
  rw [Nat.cast_sum] at h2
  refine h2.trans ((sum_le_sum fun i hi => B.claim hb1 i ?_).trans ?_)
  · have := mem_Ico.mp hi; exact mem_Ico.mpr ⟨this.1, by omega⟩
  · rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    have h3 := choose_low (N := P) (k := g) (ρ := 8/3*(g/P)) (by positivity) B.gP' B.ratg 1 B.hg
    rw [pow_one] at h3
    have := B.e0
    calc _ ≤ (w:ℝ) * (2*ε * ((n-P).choose K * (8/3*(g/P) * P.choose g))) := by gcongr
      _ = _ := by ring

/-- the members of larger rank -/
theorem extras (hb1 : 1 ≤ b) : ((D.filter fun E => K < (E \ range P).card).card : ℝ) ≤
    (b * (g/P)) * ((n-P).choose K * P.choose g) / 2 := by
  classical
  have hPn : P ≤ n := by have := B.Pn; omega
  have a0 := B.a0; have a1 := B.a1; have hr := B.r8; have hP := B.Ppos; have hg := B.g1; have hW := B.Wpos
  have e0 := B.e0; have hc := B.c1; have d0 := B.d0
  have hb1' : (1:ℝ) ≤ b := by exact_mod_cast hb1
  set W : ℝ := (n-P).choose K * P.choose g with hWdef
  set h : ℝ := ((b + z₀ + 1 : ℕ) : ℝ) with hh
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  have hhb : h ≤ (z₀ + 2) * b := by rw [hh]; push_cast; nlinarith [(Nat.cast_nonneg z₀ : (0:ℝ) ≤ z₀)]
  set x : ℝ := h/α with hx
  have hx0 : 0 ≤ x := by positivity
  let w : ℕ → ℕ := fun i => min ⌊i * x⌋₊ (n-P)
  have hw1 : ∀ i, (w i : ℝ) ≤ i * x := fun i =>
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by positivity))
  let J := ((Icc 1 g) ×ˢ (range (K+1))).erase (1, 0)
  have hcov : (D.filter fun E => K < (E \ range P).card) ⊆ ((Sw n (K+g) P (K+1) 1 (w 1)).filter fun E => E ∈ D) ∪
      J.biUnion fun p => Sw n (K+g) P (K+p.1) (p.1+p.2) (w (p.1+p.2)) := by
    intro E hE
    obtain ⟨h1, h2⟩ := mem_filter.mp hE
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h2
    obtain ⟨y, y1, y2, y3⟩ := B.extra_window hb1 h1 (j := j+1) (by omega) (by omega)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le y2
    have hE1 := B.F.sub E h1; have hE2 := B.F.card E h1
    have hc1 : (E ∩ Ico P (P+y)).card ≤ (E \ range P).card := by have := cut_high (P := P) y E; omega
    have hc2 : (E \ range P).card ≤ E.card := card_le_card sdiff_subset
    have hyw : y ≤ w (j+1+l) := by
      refine le_min (Nat.le_floor ?_) y1
      rw [hl] at y3
      rw [hx, ← mul_div_assoc, le_div_iff₀ a0]; linarith
    have hS : E ∈ Sw n (K+g) P (K+(j+1)) (j+1+l) (w (j+1+l)) := by
      refine mem_filter.mpr ⟨mem_rk.mpr ⟨hE1, hE2, by omega⟩, ?_⟩
      exact hl.ge.trans (card_le_card (inter_subset_inter Subset.rfl (Ico_subset_Ico_right (by omega))))
    by_cases hp : (j+1, l) = (1, 0)
    · obtain ⟨p1, p2⟩ := Prod.ext_iff.mp hp
      simp only at p1 p2
      rw [p1, p2] at hS
      exact mem_union_left _ (mem_filter.mpr ⟨hS, h1⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨(j+1, l), mem_erase.mpr ⟨hp, mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega, ?_⟩, mem_range.mpr ?_⟩⟩, hS⟩)
      · change j + 1 ≤ g; omega
      · omega
  have h1 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add, Nat.cast_sum] at h1
  -- the general terms
  set σ : ℝ := 8/3*(g/P) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set a := Real.exp 1 * x * σ with ha
  set c := Real.exp 1 * x * (2/r) with hcdef
  have hS : ∀ p ∈ J, ((Sw n (K+g) P (K+p.1) (p.1+p.2) (w (p.1+p.2))).card : ℝ) ≤ a^p.1 * c^p.2 * W := by
    intro p hp
    obtain ⟨-, hp⟩ := mem_erase.mp hp
    obtain ⟨p1, p2⟩ := mem_product.mp hp
    have p1 := mem_Icc.mp p1; have p2 := mem_range.mp p2
    have h2 := Sw_ratio (n := n) (P := P) (K := K) (g := g) (w := w (p.1+p.2)) hPn (min_le_right _ _) (l := p.2) (j := p.1)
      (by omega) p1.2 (by have := B.Kn; have := B.hb; omega) B.gP' (ρ := 2/r) (σ := σ) (by positivity) hσ0 B.ratK B.ratg
    refine h2.trans ?_
    have h3 := choose_window hx0 (hw1 (p.1+p.2))
    calc _ ≤ (Real.exp 1 * x)^(p.1+p.2) * (2/r)^p.2 * σ^p.1 * W := by gcongr
      _ = _ := by rw [ha, hcdef, pow_add, mul_pow _ σ, mul_pow _ (2/(r:ℝ))]; ring
  -- sizes of `a` and `c`
  have hexp := Real.exp_one_lt_d9
  set c₁ : ℝ := z₀ + 2 with hc₁
  set β : ℝ := b * (g/P) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 4*δ := B.bpp
  set τ : ℝ := c₁/α with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτδ : τ * δ * τ ≤ 1/10^6 := by
    have h2 := B.d2
    rw [hτ, show c₁/α * δ * (c₁/α) = δ * c₁^2 / α^2 by ring, div_le_iff₀ (by positivity)]; linarith
  have hτ8 : 8 ≤ τ := by rw [hτ, le_div_iff₀ a0]; linarith
  have hτ1 : τ * δ ≤ 1/10^6 := by
    have : 0 ≤ τ * δ := by positivity
    nlinarith
  have hxb : x ≤ τ * b := by
    rw [hx, hτ, div_mul_eq_mul_div]; gcongr
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  have ha1 : a ≤ 8 * (τ * β) := by
    calc a ≤ 3 * (τ * b) * σ := by rw [ha]; gcongr; linarith
      _ = _ := by rw [hσ, hβ]; ring
  have ha2 : a ≤ 32 * (τ * δ) := by nlinarith
  have hc2 : c ≤ 12 * (τ * δ) := by
    calc c ≤ 3 * (τ * (2*δ*r)) * (2/r) := by
          rw [hcdef]; gcongr
          · linarith
          · exact hxb.trans (by gcongr; exact B.br)
      _ = _ := by field_simp; ring
  have h2 : ∑ p ∈ J, ((Sw n (K+g) P (K+p.1) (p.1+p.2) (w (p.1+p.2))).card : ℝ) ≤ β * W / 100 := by
    refine (sum_le_sum hS).trans ?_
    rw [← sum_mul]
    have h3 := geom_two ha0 (by linarith) hc0 (by linarith) (J := g) (L := K+1) B.hg (by omega)
    have h4 : 2*a*(a+c) ≤ β/100 := by
      calc 2*a*(a+c) ≤ 2*(8*(τ*β))*(32*(τ*δ) + 12*(τ*δ)) := by gcongr
        _ = 704 * β * (τ*δ*τ) := by ring
        _ ≤ 704 * β * (1/10^6) := by gcongr
        _ ≤ _ := by linarith
    calc _ ≤ (β/100) * W := by gcongr; exact h3.trans h4
      _ = _ := by ring
  have h3 : (((Sw n (K+g) P (K+1) 1 (w 1)).filter fun E => E ∈ D).card : ℝ) ≤ w 1 * (2*ε * σ * W) :=
    B.special hb1 (min_le_right _ _)
  have h4 : (w 1 : ℝ) ≤ τ * b := (hw1 1).trans (by push_cast; linarith)
  have h5 : (w 1 : ℝ) * (2*ε * σ * W) ≤ (2/15) * (β * W) := by
    have he : ε * τ = 1/40 := by
      have := B.he
      rw [hτ, ← mul_div_assoc, div_eq_iff a0.ne']; linarith
    calc _ ≤ (τ * b) * (2*ε * σ * W) := by gcongr
      _ = 16/3 * (ε * τ) * (β * W) := by rw [hσ, hβ]; ring
      _ = _ := by rw [he]; ring
  have h6 : 0 ≤ β * W := by positivity
  linarith

/-- **Theorem R, case `b ≥ 1`** -/
theorem caseB (hb1 : 1 ≤ b) : D.card < (model n (K+g) P₀ K).card := by
  classical
  have h1 := B.extras hb1
  have h2 := B.size_gain
  have h3 : D ⊆ model n (K+g) P K ∪ D.filter fun E => K < (E \ range P).card := by
    intro E hE
    by_cases h : K < (E \ range P).card
    · exact mem_union_right _ (mem_filter.mpr ⟨hE, h⟩)
    · exact mem_union_left _ (mem_model.mpr ⟨B.F.sub E hE, B.F.card E hE, by omega⟩)
  have h4 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card h3).trans (card_union_le _ _))
  rw [Nat.cast_add] at h4
  have h5 : 0 < (b * ((g:ℝ)/P)) * ((n-P).choose K * P.choose g) := by
    have := B.Ppos; have := B.g1; have := B.Wpos
    have : (0:ℝ) < b := by exact_mod_cast hb1
    positivity
  have h6 := B.d4
  have : (D.card : ℝ) < (model n (K+g) P₀ K).card := by nlinarith
  exact_mod_cast this

end Bd
end First45
