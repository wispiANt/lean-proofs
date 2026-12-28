module

public import FixedProof.Locate.Tilt1
public import FixedProof.Locate.Slice

@[expose] public section

/-!
# Expectations in a tilted design

`row_tilt`: one row, to second order. `pool_tilt`: functions which do not depend on the order in two pools.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n h g : ℕ}

/-- the linear function of a row with `j` repeats and `j₂` repeats outside -/
noncomputable def rowV (f w : Fin n → ℝ) (d h j j₂ : ℕ) (y : Fin n) : ℝ := vS w d j y - vO f w (n - d) h j₂ y

lemma exp_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1))).2
  nlinarith

lemma lin_compl {u : Fin n → ℝ} (h : ∑ x, u x = 0) (X : Finset (Fin n)) : Last.lin u Xᶜ = -Last.lin u X := by
  unfold Last.lin; have := sum_add_sum_compl X u; linarith

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

/-- the two pools after averaging -/
lemma pool_first (W : Wt n h g f w A z) {S O H P₁ P₂ : Finset (Fin n)} (hSO : Disjoint S O) (hH : H ⊆ O) (h1 : P₁ ⊆ S) (h2 : P₂ ⊆ O) (hd : Disjoint H P₂)
    (cH : H.card = h) (c2 : P₂.card ≤ g) {β : ℝ} (hβ : 0 < β) (hS : β * n ≤ S.card) (hO : β * n ≤ O.card) (hs : 2 * (A * z ^ 2) ≤ β)
    {Ψ : Equiv.Perm (Fin n) → ℝ} (h0 : ∀ σ, 0 ≤ Ψ σ) (hΨ : Inv S O Ψ) :
    𝔼 σ, tw H (P₁ ∪ P₂) f w σ * Ψ σ ≤ Real.exp (2 * (A * z ^ 2) / β) *
      𝔼 σ, Ψ σ * Real.exp (Last.lin (vS w S.card P₁.card) (S.image σ) + Last.lin (vO f w O.card h P₂.card) (O.image σ)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have s0 : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hS
  have o0 : (0 : ℝ) < O.card := lt_of_lt_of_le (by positivity) hO
  have h2' : 2 * (h : ℝ) ≤ O.card := by
    have := W.hh; rw [div_le_iff₀ n0] at this
    have : 2 * (A * z ^ 2) * n ≤ β * n := by gcongr
    linarith
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have b := pool_le hSO hH h1 h2 hd (by exact_mod_cast s0) (by rw [cH]; exact_mod_cast (by linarith : (h : ℝ) < O.card)) W.f0 W.w0 h0 hΨ
  refine b.trans ?_
  rw [← ex_mul]
  refine ex_mono fun σ => ?_
  have e := pool_exp (S := S) (O := O) (h := h) (j := P₁.card) (j₂ := P₂.card) (by exact_mod_cast s0) (by exact_mod_cast h2') (by exact_mod_cast o0) W.f0 W.w0 σ
  rw [cH]
  refine (mul_le_mul_of_nonneg_left e (h0 σ)).trans ?_
  have d1 : 2 * (h : ℝ) * P₂.card / O.card ≤ 2 * (A * z ^ 2) / β := by
    have h3 := W.hg; rw [div_le_iff₀ n0] at h3
    have c2' : (P₂.card : ℝ) ≤ g := by exact_mod_cast c2
    have Az : 0 ≤ A * z ^ 2 := by have := W.A1; positivity
    rw [div_le_div_iff₀ o0 hβ]
    calc 2 * (h : ℝ) * P₂.card * β ≤ 2 * h * g * β := by gcongr
      _ = 2 * (h * g) * β := by ring
      _ ≤ 2 * (A * z ^ 2 * n) * β := by gcongr
      _ = 2 * (A * z ^ 2) * (β * n) := by ring
      _ ≤ _ := by gcongr
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 d1) (mul_nonneg (h0 σ) (Real.exp_nonneg _))

theorem pool_tilt (W : Wt n h g f w A z) {S O H P₁ P₂ : Finset (Fin n)} (hSO : Disjoint S O) (hH : H ⊆ O) (h1 : P₁ ⊆ S) (h2 : P₂ ⊆ O) (hd : Disjoint H P₂)
    (cH : H.card = h) (c12 : (P₁ ∪ P₂).card = g) {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hS : β * n ≤ S.card) (hO : β * n ≤ O.card) (hL : 0 ≤ L)
    (hs : 384 * (1 + L) ^ 2 * (A * z ^ 2) ≤ β) {Ψ : Equiv.Perm (Fin n) → ℝ} (h0 : ∀ σ, 0 ≤ Ψ σ) (h01 : ∀ σ, Ψ σ ≤ 1) (hΨ : Inv S O Ψ) :
    𝔼 σ, tw H (P₁ ∪ P₂) f w σ * Ψ σ ≤ (𝔼 σ, tw H (P₁ ∪ P₂) f w σ) * (4 * (𝔼 σ, Ψ σ + Real.exp (-L))) := by
  obtain ⟨a, ha⟩ : ∃ a, a = A * z ^ 2 := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; have := W.A1; positivity
  rw [← ha] at hs
  have L1 : 1 ≤ (1 + L) ^ 2 := one_le_pow₀ (by linarith)
  have L2 : 1 + L ≤ (1 + L) ^ 2 := by nlinarith
  have sa : 384 * a ≤ β := by nlinarith
  have hP : Disjoint H (P₁ ∪ P₂) := disjoint_union_right.2 ⟨disjoint_of_subset_left hH (disjoint_of_subset_right h1 hSO.symm), hd⟩
  have Z := W.Z_ge (by rw [← ha]; linarith) hP cH c12
  have cP1 : P₁.card ≤ g := c12 ▸ card_le_card subset_union_left
  have cP2 : P₂.card ≤ g := c12 ▸ card_le_card subset_union_right
  have b := W.pool_first hSO hH h1 h2 hd cH cP2 hβ hS hO (by rw [← ha]; linarith) h0 hΨ
  have m := W.exp_pool cP1 cP2 hβ hS hO (l := 1 + L) (by linarith) (by rw [← ha]; nlinarith)
  rw [← ha] at Z b m
  obtain ⟨U, hU⟩ : ∃ U : Equiv.Perm (Fin n) → ℝ, ∀ σ, U σ = Last.lin (vS w S.card P₁.card) (S.image σ) + Last.lin (vO f w O.card h P₂.card) (O.image σ) := ⟨_, fun _ => rfl⟩
  simp only [← hU] at b m
  obtain ⟨M, hM⟩ : ∃ M, M = 𝔼 σ, Ψ σ := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact ex_nonneg h0
  have e1 : Real.exp (48 * (1 + L) ^ 2 * (a / β)) ≤ 5 / 4 := by
    have : 48 * (1 + L) ^ 2 * (a / β) ≤ 1 / 8 := by
      rw [mul_div_assoc', div_le_iff₀ hβ]; linarith
    refine (exp_le_two (by positivity) (by linarith)).trans (by linarith)
  have e2 : Real.exp (2 * a / β) ≤ 97 / 96 := by
    have : 2 * a / β ≤ 1 / 192 := by rw [div_le_iff₀ hβ]; linarith
    refine (exp_le_two (by positivity) (by linarith)).trans (by linarith)
  have pt : ∀ σ, Ψ σ * Real.exp (U σ) ≤ 3 * Ψ σ + Real.exp (-L) * Real.exp ((1 + L) * U σ) := fun σ => by
    have p1 : 0 < Real.exp (-L) * Real.exp ((1 + L) * U σ) := by positivity
    rcases le_total (U σ) 1 with hu | hu
    · have : Real.exp (U σ) ≤ 3 := (Real.exp_le_exp.2 hu).trans (by linarith [Real.exp_one_lt_d9])
      have := mul_le_mul_of_nonneg_left this (h0 σ); linarith
    · have : Real.exp (U σ) ≤ Real.exp (-L) * Real.exp ((1 + L) * U σ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have h3 := mul_le_mul_of_nonneg_right (h01 σ) (Real.exp_nonneg (U σ))
      linarith [h0 σ]
  have y1 : 𝔼 σ, Ψ σ * Real.exp (U σ) ≤ 3 * M + Real.exp (-L) * (5 / 4) := by
    refine (ex_mono pt).trans ?_
    rw [ex_add, ex_mul, ex_mul, ← hM]
    have := mul_le_mul_of_nonneg_left (m.trans e1) (Real.exp_nonneg (-L)); linarith
  have xL := Real.exp_nonneg (-L)
  have y2 : 𝔼 σ, tw H (P₁ ∪ P₂) f w σ * Ψ σ ≤ 97 / 96 * (3 * M + Real.exp (-L) * (5 / 4)) :=
    b.trans (mul_le_mul e2 y1 (ex_nonneg fun σ => mul_nonneg (h0 σ) (Real.exp_nonneg _)) (by norm_num))
  have Z1 : 23 / 24 ≤ 𝔼 σ, tw H (P₁ ∪ P₂) f w σ := by linarith
  rw [← hM]
  have := mul_le_mul_of_nonneg_right Z1 (by positivity : 0 ≤ 4 * (M + Real.exp (-L)))
  linarith

/-- **one row** -/
theorem row_tilt (W : Wt n h g f w A z) {H P D : Finset (Fin n)} (hHP : Disjoint H P) (hHD : Disjoint H D) (cH : H.card = h) (cP : P.card = g)
    {d : ℕ} (hD : D.card = d) {β : ℝ} (hβ : 0 < β) (hd1 : β ≤ (d : ℝ) / n) (hd2 : (d : ℝ) / n ≤ 1 - β) (hs : 384 * (A * z ^ 2) ≤ β)
    {G : Finset (Fin n) → ℝ} (h0 : ∀ X, 0 ≤ G X) (h01 : ∀ X, G X ≤ 1) :
    𝔼 σ, tw H P f w σ * G (D.image σ) ≤ (𝔼 σ, tw H P f w σ) *
      (E d G + E d (fun X => G X * Last.lin (rowV f w d h (P ∩ D).card (P \ D).card) X) + 250 * (A / β) * z ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  obtain ⟨a, ha⟩ : ∃ a, a = A * z ^ 2 := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; have := W.A1; positivity
  have β1 : β ≤ 1 := by have : (0 : ℝ) ≤ (d : ℝ) / n := by positivity
                        linarith
  have cDc : Dᶜ.card = n - d := by rw [card_compl, Fintype.card_fin, hD]
  have dn : d ≤ n := by have := card_le_univ D; rw [hD, Fintype.card_fin] at this; exact this
  have cDc' : (Dᶜ.card : ℝ) = n - d := by rw [cDc]; push_cast [dn]; ring
  have uP : (P ∩ D) ∪ (P \ D) = P := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have k1 : (P ∩ D).card ≤ g := cP ▸ card_le_card inter_subset_left
  have k2 : (P \ D).card ≤ g := cP ▸ card_le_card sdiff_subset
  have s1 : β * n ≤ D.card := by rw [hD]; rwa [le_div_iff₀ n0] at hd1
  have s2 : β * n ≤ Dᶜ.card := by rw [cDc']; rw [div_le_iff₀ n0] at hd2; linarith
  have inv : Inv D Dᶜ fun σ => G (D.image σ) := fun σ π h1 _ _ => by
    refine congrArg G ?_
    ext y
    simp only [mem_image, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨π x, (h1 x).2 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨π.symm x, (h1 _).1 (by simpa using hx), by simp⟩
  have b := W.pool_first (S := D) (O := Dᶜ) (H := H) (P₁ := P ∩ D) (P₂ := P \ D) disjoint_compl_right
    (fun x hx => mem_compl.2 (disjoint_left.1 hHD hx)) inter_subset_right (fun x hx => mem_compl.2 (mem_sdiff.1 hx).2)
    (disjoint_of_subset_right sdiff_subset hHP) cH k2 hβ s1 s2 (by rw [← ha] at hs ⊢; linarith) (fun σ => h0 _) inv
  have m := W.exp_pool (S := D) (O := Dᶜ) k1 k2 hβ s1 s2 (l := 1) zero_le_one (by rw [← ha] at hs ⊢; linarith)
  have Z := W.Z_ge (by linarith) hHP cH cP
  rw [uP, hD, cDc] at b
  rw [hD, cDc] at m
  have sV : ∑ x, vO f w (n - d) h (P \ D).card x = 0 := by unfold vO; rw [sum_add_distrib, ← mul_sum, ← mul_sum, W.sw, W.sf]; ring
  have sS : ∑ x, vS w d (P ∩ D).card x = 0 := by unfold vS; rw [← mul_sum, W.sw, mul_zero]
  have eU : ∀ σ : Equiv.Perm (Fin n), Last.lin (vS w d (P ∩ D).card) (D.image σ) + Last.lin (vO f w (n - d) h (P \ D).card) (Dᶜ.image σ) =
      Last.lin (rowV f w d h (P ∩ D).card (P \ D).card) (D.image σ) := fun σ => by
    have : Dᶜ.image σ = (D.image σ)ᶜ := by
      ext y; simp only [mem_image, mem_compl, not_exists, not_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ x' hx' e; exact hx (σ.injective e ▸ hx')
      · intro hy; exact ⟨σ.symm y, fun hc => hy _ hc (by simp), by simp⟩
    rw [this, lin_compl sV]; unfold rowV Last.lin; rw [sum_sub_distrib]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = rowV f w d h (P ∩ D).card (P \ D).card := ⟨_, rfl⟩
  have su : ∑ x, u x = 0 := by rw [hu]; unfold rowV; rw [sum_sub_distrib, sV, sS, sub_self]
  simp only [eU, ← hu, one_mul] at b m
  rw [← hu]
  rw [ex_image hD fun X => G X * Real.exp (Last.lin u X)] at b
  rw [ex_image hD fun X => Real.exp (Last.lin u X), one_pow, mul_one] at m
  rw [← ha] at b m Z hs
  rw [mul_assoc 250, div_mul_eq_mul_div, ← ha]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = E d fun X => G X * Real.exp (Last.lin u X) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = E d G := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = E d fun X => G X * Last.lin u X := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 𝔼 σ, tw H P f w σ := ⟨_, rfl⟩
  rw [← hY] at b
  rw [← hM, ← hT, ← hR]; rw [← hR] at Z
  obtain ⟨q, hq⟩ : ∃ q, q = a / β := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : 384 * q ≤ 1 := by rw [hq, mul_div_assoc', div_le_one hβ]; exact hs
  have aq : a ≤ q := by rw [hq, le_div_iff₀ hβ]; nlinarith
  rw [← hq] at m ⊢
  rw [mul_div_assoc, ← hq] at b
  have m1 : E d (fun X => Real.exp (Last.lin u X)) ≤ 1 + 96 * q := m.trans ((exp_le_two (by positivity) (by linarith)).trans (by linarith))
  have e2 : Real.exp (2 * q) ≤ 1 + 4 * q := (exp_le_two (by positivity) (by linarith)).trans (by linarith)
  have Y0 : 0 ≤ Y := by rw [hY]; exact E_nonneg fun X _ => mul_nonneg (h0 X) (Real.exp_nonneg _)
  have Y1 : Y ≤ 2 := by
    have : Y ≤ E d (fun X => Real.exp (Last.lin u X)) := by
      rw [hY]; exact E_mono fun X _ => mul_le_of_le_one_left (Real.exp_nonneg _) (h01 X)
    linarith
  have Y2 : Y ≤ M + T + 96 * q := by
    have h1 : Y ≤ E d (fun X => G X + G X * Last.lin u X + (Real.exp (Last.lin u X) - 1 - Last.lin u X)) := by
      rw [hY]; refine E_mono fun X _ => ?_
      have h2 : 0 ≤ Real.exp (Last.lin u X) - 1 - Last.lin u X := by linarith [Real.add_one_le_exp (Last.lin u X)]
      have := mul_le_mul_of_nonneg_right (h01 X) h2
      linarith
    rw [E_add, E_add, E_sub, E_sub, E_const dn, E_lin dn su, ← hM, ← hT] at h1
    linarith
  have T1 : T ≤ 2 := by
    refine le_trans ?_ Y1
    rw [hT, hY]; exact E_mono fun X _ => mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Last.lin u X)]) (h0 X)
  have M1 : M ≤ 1 := by rw [hM]; exact (E_mono fun X _ => h01 X).trans (E_const dn 1).le
  have f1 : 𝔼 σ, tw H P f w σ * G (D.image σ) ≤ M + T + 104 * q := by
    refine b.trans ((mul_le_mul_of_nonneg_right e2 Y0).trans ?_)
    nlinarith
  refine f1.trans ?_
  have MT : M + T + 250 * q ≤ 4 := by linarith
  have MT0 : 0 ≤ M + T + 250 * q := by linarith
  nlinarith [mul_nonneg a0 (by linarith : 0 ≤ 4 - (M + T + 250 * q))]

end Wt

end Locate
