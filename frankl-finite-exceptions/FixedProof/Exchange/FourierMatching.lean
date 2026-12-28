module

public import FixedProof.Exchange.MatchingScore

@[expose] public section

/-! Recover the coordinate lattice error from independent matching perturbations. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {M : ℕ}

private theorem dz_zero : dz (0 : ℝ) = 0 := by
  have h := dz_le_sq 0
  have h₀ := dz_nonneg 0
  norm_num at h
  linarith

private theorem one_orientation {x y : Fin M} (hxy : x ≠ y) (P : Finset (Fin M)) :
    (M : ℝ) * (M - 1) * EE (fun w : Equiv.Perm (Fin M) =>
      if x ∈ P.image w ∧ y ∉ P.image w then (1 : ℝ) else 0) =
      (P.card : ℝ) * Pᶜ.card := by
  let H := fun a b => if a ∈ P ∧ b ∉ P then (1 : ℝ) else 0
  have diag (a : Fin M) : H a a = 0 := by simp [H]
  have ee : EE (fun w : Equiv.Perm (Fin M) => H (w x) (w y)) =
      EE (fun w : Equiv.Perm (Fin M) => if x ∈ P.image w ∧ y ∉ P.image w then (1 : ℝ) else 0) := by
    refine Fintype.expect_equiv (Equiv.inv _) _ _ fun w => ?_
    have mem (a : Fin M) : a ∈ P.image (⇑(w⁻¹)) ↔ w a ∈ P := by
      rw [mem_image]
      constructor
      · rintro ⟨b, hb, he⟩
        change w.symm b = a at he
        simpa [← he]
      · intro ha
        exact ⟨w a, ha, w.symm_apply_apply a⟩
    simp only [H, Equiv.inv_apply, mem]
  have sum (a : Fin M) : ∑ b, H a b = if a ∈ P then (Pᶜ.card : ℝ) else 0 := by
    by_cases h : a ∈ P
    · simp only [H, h, true_and, if_true, sum_boole]
      rw [show (univ.filter fun x => x ∉ P) = Pᶜ from by ext x; simp]
    · simp [H, h]
  have e := uniform_pair_sum hxy H diag
  rw [Fintype.card_fin, ee] at e
  rw [e]
  rw [sum_congr rfl (fun a _ => sum a), ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

theorem lattice_from_matching (hM : 1 < M) (P : Finset (Fin M))
    {r D e : ℝ} (hr : 1 ≤ r) (hD : 1 ≤ D) (he : 0 ≤ e)
    (hlo : (M : ℝ) ≤ 4 * r * P.card) (hhi : (P.card : ℝ) ≤ M / 2)
    (c : Fin M → ℝ) (hc : ∑ x, c x = 0) (hq : ∑ x, c x^2 ≤ D^2)
    (h32 : 32 * (∑ x, c x^2) ≤ M) :
    let p := 1 / (2 * D^2)
    let Z := fun (σ : Equiv.Perm (Fin M)) A (w : Equiv.Perm (Fin M)) =>
      subScore c ((P.image w).image (matching M σ A)) - subScore c (P.image w)
    EE (fun σ => ∑ A : Finset (Fin (M / 2)), wt p A *
      EE (fun w => 1 - Real.cos (2 * Real.pi * Z σ A w))) ≤ e →
    (∑ x, dz (c x)) ≤ 432 * r * e * D^2 + 96 * D^4 / M := by
  intro p Z hcos
  have m1 : (1 : ℝ) < M := by exact_mod_cast hM
  have m0 : 0 < (M : ℝ) := by linarith
  let q := ∑ x, c x^2
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have p0 : 0 < p := by dsimp [p]; positivity
  have p1 : p ≤ 1 / 2 := by
    dsimp [p]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    nlinarith
  let B := fun x y : Fin M => dz (c y - c x)
  let R := ∑ x, ∑ y, B x y
  have R0 : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => dz_nonneg _
  let H := fun (σ : Equiv.Perm (Fin M)) (w : Equiv.Perm (Fin M)) =>
    ∑ s : Fin (M / 2), dz (crossingScore c (P.image w) (σ (matchLo M s)) (σ (matchHi M s)))
  let f := fun σ => EE (H σ)
  let b : ℝ := P.card * (Pᶜ.card : ℝ) / (M * (M - 1))
  let d : ℝ := 4 * p / (1 + 16 * p * q)
  have d0 : 0 < d := by dsimp [d]; positivity
  have lower (x y : Fin M) (hne : x ≠ y) :
      b * B x y ≤ EE (fun w : Equiv.Perm (Fin M) => dz (crossingScore c (P.image w) x y)) := by
    have g (w : Equiv.Perm (Fin M)) :
        (if x ∈ P.image w ∧ y ∉ P.image w then (1 : ℝ) else 0) * B x y ≤
          dz (crossingScore c (P.image w) x y) := by
      by_cases he : x ∈ P.image w ∧ y ∉ P.image w
      · simp [he, B, crossingScore, he.1, he.2]
      · rw [if_neg he, zero_mul]; exact dz_nonneg _
    have e := EE_mono g
    rw [EE, ← expect_mul] at e
    change EE (fun w : Equiv.Perm (Fin M) => if x ∈ P.image w ∧ y ∉ P.image w then 1 else 0) * B x y ≤ _ at e
    have eb : EE (fun w : Equiv.Perm (Fin M) => if x ∈ P.image w ∧ y ∉ P.image w then (1 : ℝ) else 0) = b := by
      apply (eq_div_iff (by positivity : (M : ℝ) * (M - 1) ≠ 0)).2
      simpa only [mul_comm] using one_orientation hne P
    rw [eb] at e
    exact e
  have four (σ : Equiv.Perm (Fin M)) :
      d * f σ ≤ ∑ A : Finset (Fin (M / 2)), wt p A *
          EE (fun w => 1 - Real.cos (2 * Real.pi * Z σ A w)) := by
    have z := EE_mono (fun w : Equiv.Perm (Fin M) => matching_cosine_point (σ := σ) p0.le p1 c (P.image w))
    change EE (fun w => d * H σ w) ≤ EE (fun w => ∑ A : Finset (Fin (M / 2)),
      wt p A * (1 - Real.cos (2 * Real.pi * Z σ A w))) at z
    calc
      d * f σ = EE (fun w => d * H σ w) := (EE_mul d (H σ)).symm
      _ ≤ EE (fun w => ∑ A : Finset (Fin (M / 2)), wt p A *
          (1 - Real.cos (2 * Real.pi * Z σ A w))) := z
      _ = ∑ A : Finset (Fin (M / 2)), EE (fun w => wt p A *
          (1 - Real.cos (2 * Real.pi * Z σ A w))) := EE_sum univ _
      _ = _ := sum_congr rfl fun A _ => EE_mul (wt p A) _
  have four' : d * EE f ≤ e := by
    have h := EE_mono four
    rw [EE_mul] at h
    exact h.trans hcos
  have diag (x : Fin M) : B x x = 0 := by simp [B, dz_zero]
  have kl (s : Fin (M / 2)) :
      EE (fun σ : Equiv.Perm (Fin M) => B (σ (matchLo M s)) (σ (matchHi M s))) =
        R / ((M : ℝ) * (M - 1)) := by
    apply (eq_div_iff (by positivity : (M : ℝ) * (M - 1) ≠ 0)).2
    simpa only [Fintype.card_fin, mul_comm] using uniform_pair_sum ((match_dis M).ij s s) B diag
  have L : ((M / 2 : ℕ) : ℝ) * (b * (R / ((M : ℝ) * (M - 1)))) ≤ EE f := by
    have g (σ : Equiv.Perm (Fin M)) :
        (∑ s : Fin (M / 2), b * B (σ (matchLo M s)) (σ (matchHi M s))) ≤ f σ := by
      unfold f H
      rw [EE_sum]
      exact sum_le_sum fun s _ => lower _ _ (σ.injective.ne ((match_dis M).ij s s))
    have z := EE_mono g
    rw [EE_sum] at z
    simp only [EE_mul, kl, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at z
    exact z
  have cP : (Pᶜ.card : ℝ) = M - P.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (show P.card ≤ M by simpa using card_le_univ P)]
  have blo : 1 / (8 * r) ≤ b := by
    have hpos : (0 : ℝ) < r := by linarith
    have ef : (M : ℝ) / (4 * r) ≤ P.card := (div_le_iff₀ (by positivity)).2 (by linarith)
    have e₂ : (M : ℝ) / 2 ≤ Pᶜ.card := by rw [cP]; linarith
    have z := mul_le_mul ef e₂ (by positivity : 0 ≤ (M : ℝ) / 2) (Nat.cast_nonneg _)
    dsimp [b]
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ 1 / (8 * r) * ((M : ℝ) * M) := by gcongr; linarith
      _ = (M : ℝ) / (4 * r) * (M / 2) := by ring
      _ ≤ _ := z
  have kbig : (M : ℝ) / 3 ≤ ((M / 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show M ≤ M / 2 * 3 by omega)
  have rb : (R / M) / (24 * r) ≤ EE f := by
    refine le_trans ?_ L
    have eR : R / ((M : ℝ) * M) ≤ R / ((M : ℝ) * (M - 1)) := by gcongr; linarith
    calc
      _ = ((M : ℝ) / 3) * ((1 / (8 * r)) * (R / ((M : ℝ) * M))) := by field_simp; ring
      _ ≤ _ := by gcongr
  have small : 1 + 16 * p * q ≤ 9 := by
    have hpq : p * q ≤ 1 / 2 := by
      calc _ ≤ p * D^2 := mul_le_mul_of_nonneg_left hq p0.le
           _ = _ := by dsimp [p]; field_simp <;> ring
    linarith
  have dlow : (2 / (9 * D^2)) ≤ d := by
    dsimp [d]
    calc
      _ = 4 * p / 9 := by dsimp [p]; ring
      _ ≤ _ := by gcongr
  have rq : R ≤ (M : ℝ) * (108 * r * e * D^2) := by
    have z := (mul_le_mul dlow rb (by positivity) (by positivity)).trans four'
    have pos : 0 < (M : ℝ) * (108 * r * D^2) := by positivity
    apply le_of_sub_nonpos
    have zx : (R - (M : ℝ) * (108 * r * e * D^2)) / (M * (108 * r * D^2)) ≤ 0 := by
      calc
        _ = 2 / (9 * D^2) * (R / M / (24 * r)) - e := by field_simp; ring
        _ ≤ 0 := by linarith
    have z := (div_le_iff₀ pos).1 zx
    simpa using z
  have hR : (∑ x : Fin M, ∑ y : Fin M, dz (c x - c y)) ≤ M * (108 * r * e * D^2) := by
    rw [sum_comm]
    exact rq
  have last := dz_of_pairs (M := univ) (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) hc (rfl : ∑ x, c x^2 = q)
    (by simpa using h32) (by simpa using hR)
  refine last.trans ?_
  simp only [card_univ, Fintype.card_fin]
  have hq' := pow_le_pow_left₀ q0 hq 2
  have hl : 96 * q ^ 2 / M ≤ 96 * D^4 / M := by
    have hh : q^2 ≤ D^4 := hq'.trans_eq (by ring)
    gcongr
  linarith

end Exchange
