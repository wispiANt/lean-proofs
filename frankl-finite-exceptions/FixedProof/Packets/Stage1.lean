module

public import FixedProof.Packets.Rows
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# First stage: the part of low degree of a uniform word in uniform packets
-/

open Finset LastTools
open scoped RealInnerProductSpace

namespace Packets

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r]

/-- mean of the row -/
noncomputable def L0 : Fs (κ × Fin r) (Fintype.card κ) →ₗ[ℝ] ℝ where
  toFun f := um fun ω : κ → Fin r => f (sel ω)
  map_add' f g := by rw [← um_add]; rfl
  map_smul' c f := by rw [RingHom.id_apply, smul_eq_mul, ← um_mul]; rfl

lemma cnd_smul (c : ℝ) (f : (κ → Fin r) → ℝ) (p : κ) (j : Fin r) : cnd (fun ω => c * f ω) p j = c * cnd f p j := by
  unfold cnd
  have : (fun x => if x p = j then c * f x else 0) = fun x => c * if x p = j then f x else 0 := by funext x; split_ifs <;> simp
  rw [this, um_mul]; ring

/-- constants and coefficients of degree one -/
noncomputable def L1 : Fs (κ × Fin r) (Fintype.card κ) →ₗ[ℝ] EuclideanSpace ℝ (Option (κ × Fin r)) where
  toFun f := WithLp.toLp 2 fun o => o.elim (um fun ω : κ → Fin r => f (sel ω)) fun q => c1 (fun ω : κ → Fin r => f (sel ω)) q.1 q.2 / √r
  map_add' f g := by
    ext o; rcases o with _ | q
    · exact um_add _ _
    · have h1 := cnd_add (fun ω : κ → Fin r => f (sel ω)) (fun ω => g (sel ω)) q.1 q.2
      have h2 := um_add (fun ω : κ → Fin r => f (sel ω)) (fun ω => g (sel ω))
      change (cnd (fun ω : κ → Fin r => f (sel ω) + g (sel ω)) q.1 q.2 - um fun ω : κ → Fin r => f (sel ω) + g (sel ω)) / √r = _ / √r + _ / √r
      rw [h1, h2]; unfold c1; ring
  map_smul' c f := by
    ext o; rcases o with _ | q
    · exact um_mul _ _
    · have h1 := cnd_smul c (fun ω : κ → Fin r => f (sel ω)) q.1 q.2
      have h2 := um_mul c (fun ω : κ → Fin r => f (sel ω))
      change (cnd (fun ω : κ → Fin r => c * f (sel ω)) q.1 q.2 - um fun ω : κ → Fin r => c * f (sel ω)) / √r = c * (_ / √r)
      rw [h1, h2]; unfold c1; ring

lemma L1_norm (f : Fs (κ × Fin r) (Fintype.card κ)) : ‖L1 f‖ ^ 2 = degOne fun ω : κ → Fin r => f (sel ω) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, degOne_sq1, sq1]
  congr 1
  · rw [Real.norm_eq_abs, sq_abs]; rfl
  · rw [Fintype.sum_prod_type, sum_div]; refine sum_congr rfl fun p _ => ?_
    rw [sum_div]; refine sum_congr rfl fun c _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    change (c1 (fun ω : κ → Fin r => f (sel ω)) p c / √r) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]

variable {j : ℕ} {x y : Fin j → κ × Fin r}

/-- two labels rarely share a packet -/
lemma share_rare (hr : 2 ≤ r) {z z' : κ × Fin r} (hz : z ≠ z') (ω : κ → Fin r) :
    (Fintype.card κ - 1) * (univ.filter fun π : Equiv.Perm (κ × Fin r) => gf x y (mv π (sel ω)) ≠ 0 ∧ (π⁻¹ z).1 = (π⁻¹ z').1).card ≤
      r * (univ.filter fun π : Equiv.Perm (κ × Fin r) => gf x y (mv π (sel ω)) ≠ 0).card := by
  refine swap_count (sel ω) z (S := fun π => gf x y (mv π (sel ω)) ≠ 0) (B := fun π => (π⁻¹ z).1 = (π⁻¹ z').1)
    (fun π p q hpq hS => ?_) (fun π => univ.filter fun q => q.1 = (π⁻¹ z').1)
    (fun π => (univ.filter fun q => (π⁻¹ z ∈ (sel ω).1 ↔ q ∈ (sel ω).1)).erase (π⁻¹ z'))
    (fun π => ?_) (fun π hB q hq => ⟨(mem_filter.1 (mem_of_mem_erase hq)).2, ?_⟩) (fun π _ => ?_)
  · beta_reduce; rw [mv_mul, mv_swap _ hpq]; exact hS
  · have : (univ.filter fun q : κ × Fin r => q.1 = (π⁻¹ z').1) ⊆ univ.image fun c => ((π⁻¹ z').1, c) := fun q hq => by
      rw [mem_filter] at hq; exact mem_image.2 ⟨q.2, mem_univ _, Prod.ext hq.2.symm rfl⟩
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    have n1 : π⁻¹ z' ≠ π⁻¹ z := fun e => hz (π⁻¹.injective e).symm
    have n2 : π⁻¹ z' ≠ q := fun e => (ne_of_mem_erase hq) e.symm
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne n1 n2]; exact hB
  · refine le_trans ?_ (pred_card_le_card_erase)
    refine Nat.sub_le_sub_right ?_ 1
    have c1 := (sel ω).2
    by_cases c : π⁻¹ z ∈ (sel ω).1
    · have : (univ.filter fun q => (π⁻¹ z ∈ (sel ω).1 ↔ q ∈ (sel ω).1)) = (sel ω).1 := by ext q; simp only [c, true_iff, mem_filter, mem_univ, true_and]
      rw [this, c1]
    · have : (univ.filter fun q => (π⁻¹ z ∈ (sel ω).1 ↔ q ∈ (sel ω).1)) = (sel ω).1ᶜ := by
        ext q; simp only [c, false_iff, mem_filter, mem_univ, true_and, mem_compl]
      rw [this, card_compl, c1, Fintype.card_prod, Fintype.card_fin]
      have : Fintype.card κ * 2 ≤ Fintype.card κ * r := Nat.mul_le_mul_left _ hr
      omega

/-- number of permutations over number of sets -/
noncomputable def qt (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (d : ℕ) : ℝ := (Fintype.card (Equiv.Perm Λ) : ℝ) / Fintype.card (Sl Λ d)

/-- the bound for a test function -/
lemma stage1_gf (hr : 2 ≤ r) (h : Function.Injective (Sum.elim x y)) (hj : 2 ≤ j) (hk : j ≤ Fintype.card κ) :
    ∑ π : Equiv.Perm (κ × Fin r), ‖L1 (Rt π (gf x y : Fs (κ × Fin r) (Fintype.card κ)))‖ ^ 2 ≤
      (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) * (4 * j ^ 2 * (2 * r / Fintype.card κ)) * qt (κ × Fin r) (Fintype.card κ) *
        ‖(gf x y : Fs (κ × Fin r) (Fintype.card κ))‖ ^ 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set K := Fintype.card κ with hK
  have hk2 : (2 : ℝ) ≤ K := by exact_mod_cast hj.trans hk
  set c : ℝ := (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) * ∏ _p : κ, 1 / (r : ℝ) with hc
  set Ev : Finset ((Fin j ⊕ Fin j) × (Fin j ⊕ Fin j)) := univ.filter fun e => e.1 ≠ e.2 with hEv
  have k1 : ∀ π : Equiv.Perm (κ × Fin r), (∀ e ∈ Ev, ¬ (π⁻¹ (Sum.elim x y e.1)).1 = (π⁻¹ (Sum.elim x y e.2)).1) →
      ‖L1 (Rt π (gf x y : Fs (κ × Fin r) K))‖ ^ 2 ≤ 0 := fun π hπ => by
    rw [L1_norm]; exact (gw_free h hj π fun s t hst => hπ (s, t) (by simpa [hEv] using hst)).le
  have k2 : ∀ π : Equiv.Perm (κ × Fin r), ‖L1 (Rt π (gf x y : Fs (κ × Fin r) K))‖ ^ 2 ≤ c * ∑ ω : κ → Fin r, gf x y (mv π (sel ω)) ^ 2 := fun π => by
    rw [L1_norm]; refine (gw_low h π).trans (le_of_eq ?_); rw [um_eq, hc]; unfold gw; ring
  have k3 : ∀ e ∈ Ev, ∀ ω : κ → Fin r, ((univ.filter fun π : Equiv.Perm (κ × Fin r) =>
      gf x y (mv π (sel ω)) ≠ 0 ∧ (π⁻¹ (Sum.elim x y e.1)).1 = (π⁻¹ (Sum.elim x y e.2)).1).card : ℝ) ≤
      2 * r / K * (univ.filter fun π : Equiv.Perm (κ × Fin r) => gf x y (mv π (sel ω)) ≠ 0).card := fun e he ω => by
    have hne : Sum.elim x y e.1 ≠ Sum.elim x y e.2 := fun hh => (mem_filter.1 he).2 (h hh)
    have h1 := share_rare (x := x) (y := y) hr hne ω
    set N1 := (univ.filter fun π : Equiv.Perm (κ × Fin r) => gf x y (mv π (sel ω)) ≠ 0 ∧ (π⁻¹ (Sum.elim x y e.1)).1 = (π⁻¹ (Sum.elim x y e.2)).1).card
    set N2 := (univ.filter fun π : Equiv.Perm (κ × Fin r) => gf x y (mv π (sel ω)) ≠ 0).card
    have h2 : ((K - 1 : ℕ) : ℝ) * N1 ≤ r * N2 := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    nlinarith
  have k4 := events sel x y L1 Ev (fun e π => (π⁻¹ (Sum.elim x y e.1)).1 = (π⁻¹ (Sum.elim x y e.2)).1) (by positivity) k1 k2 k3
  refine k4.trans ?_
  have cE : (Ev.card : ℝ) ≤ 4 * j ^ 2 := by
    have : Ev.card ≤ 4 * j ^ 2 := (card_le_univ _).trans (by simp; ring_nf; omega)
    exact_mod_cast this
  have cc : c * Fintype.card (κ → Fin r) = (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) := by
    rw [hc, Fintype.card_fun, Fintype.card_fin, prod_const, card_univ, mul_assoc]; push_cast
    rw [← mul_pow, one_div, inv_mul_cancel₀ hr'.ne', one_pow, mul_one]
  rw [cc]; unfold qt; gcongr

/-- a bound uniform in the level -/
lemma exists_cS (r : ℕ) (hr : 3 ≤ r) : ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) * (4 * j ^ 2 * (2 * r)) ≤ B := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r := (2 / 3 : ℝ)) (by rw [abs_of_pos] <;> norm_num)).bddAbove_range
  obtain ⟨M, hM⟩ := t
  have hM' : ∀ j : ℕ, (j : ℝ) ^ 3 * (2 / 3) ^ j ≤ M := fun j => hM ⟨j, rfl⟩
  have M0 : 0 ≤ M := by have := hM' 0; simpa using this
  refine ⟨(1 + 2 * (r + 1) ^ 2) * (8 * r) * M + 1, by positivity, fun j => ?_⟩
  have h1 : (2 / (r : ℝ)) ^ j ≤ (2 / 3) ^ j := by gcongr
  have h2 : (1 + 2 * (j : ℝ) * (r + 1) ^ 2) * j ^ 2 ≤ (1 + 2 * (r + 1) ^ 2) * j ^ 3 := by
    have : (j : ℝ) ^ 2 ≤ j ^ 3 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · exact pow_le_pow_right₀ (by exact_mod_cast hj) (by norm_num)
    linarith
  calc _ = (2 / (r : ℝ)) ^ j * (8 * r) * ((1 + 2 * (j : ℝ) * (r + 1) ^ 2) * j ^ 2) := by ring
    _ ≤ (2 / 3) ^ j * (8 * r) * ((1 + 2 * (r + 1) ^ 2) * j ^ 3) := by gcongr
    _ = (1 + 2 * (r + 1) ^ 2) * (8 * r) * ((j : ℝ) ^ 3 * (2 / 3) ^ j) := by ring
    _ ≤ (1 + 2 * (r + 1) ^ 2) * (8 * r) * M := by gcongr; exact hM' j
    _ ≤ _ := by linarith

/-- constant of the first stage -/
noncomputable def cS1 (r : ℕ) : ℝ := if h : 3 ≤ r then (exists_cS r h).choose else 1
lemma cS1_pos : 0 < cS1 r := by
  unfold cS1; split_ifs with h
  · exact (exists_cS r h).choose_spec.1
  · exact one_pos

lemma stage1_le (hr : 3 ≤ r) (h : Function.Injective (Sum.elim x y)) (hj : 2 ≤ j) (hk : j ≤ Fintype.card κ) :
    ∑ π : Equiv.Perm (κ × Fin r), ‖L1 (Rt π (gf x y : Fs (κ × Fin r) (Fintype.card κ)))‖ ^ 2 ≤
      cS1 r / Fintype.card κ * qt (κ × Fin r) (Fintype.card κ) * ‖(gf x y : Fs (κ × Fin r) (Fintype.card κ))‖ ^ 2 := by
  refine (stage1_gf (by omega) h hj hk).trans ?_
  have h1 : (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) * (4 * j ^ 2 * (2 * r)) ≤ cS1 r := by
    unfold cS1; rw [dite_eq_left hr]; exact (exists_cS r hr).choose_spec.2 j
  have q0 : 0 ≤ qt (κ × Fin r) (Fintype.card κ) := by unfold qt; positivity
  have e : (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) * (4 * j ^ 2 * (2 * r / Fintype.card κ)) =
      (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) * (4 * j ^ 2 * (2 * r)) / Fintype.card κ := by ring
  rw [e]; gcongr

/-- **First stage**, degree at most one -/
theorem stage1 (hr : 3 ≤ r) (hk1 : 1 ≤ Fintype.card κ) {h k : Fs (κ × Fin r) (Fintype.card κ)} (hh : h ∈ Lv _ _ 1)
    (hk : ∀ u ∈ Lv (κ × Fin r) (Fintype.card κ) 1, ⟪k, u⟫ = 0) :
    ∑ π : Equiv.Perm (κ × Fin r), ‖L1 (Rt π (h + k))‖ ^ 2 ≤ ∑ π : Equiv.Perm (κ × Fin r), ‖L1 (Rt π h)‖ ^ 2 +
      cS1 r / Fintype.card κ * qt (κ × Fin r) (Fintype.card κ) * ‖k‖ ^ 2 := by
  have hn : 2 * Fintype.card κ ≤ Fintype.card (κ × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have q := form_le (Λ := κ × Fin r) (d := Fintype.card κ) L1 hk1 hn (h := h) (k := k) (ε := cS1 r / Fintype.card κ * qt (κ × Fin r) (Fintype.card κ))
  refine q ?_ hh hk
  intro j hj hjd x y hi
  exact stage1_le hr hi hj hjd

/-- **First stage**, means -/
theorem stage1' (hr : 3 ≤ r) {h k : Fs (κ × Fin r) (Fintype.card κ)} (hh : h ∈ Lv _ _ 0)
    (hk : ∀ u ∈ Lv (κ × Fin r) (Fintype.card κ) 0, ⟪k, u⟫ = 0) :
    ∑ π : Equiv.Perm (κ × Fin r), ‖L0 (Rt π (h + k))‖ ^ 2 ≤ ∑ π : Equiv.Perm (κ × Fin r), ‖L0 (Rt π h)‖ ^ 2 +
      cS1 r / Fintype.card κ * qt (κ × Fin r) (Fintype.card κ) * ‖k‖ ^ 2 := by
  have hn : 2 * Fintype.card κ ≤ Fintype.card (κ × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have q := form_le (Λ := κ × Fin r) (d := Fintype.card κ) L0 (Nat.zero_le _) hn (h := h) (k := k) (ε := cS1 r / Fintype.card κ * qt (κ × Fin r) (Fintype.card κ))
  refine q ?_ hh hk
  intro j hj hjd x y hi
  have q0 : 0 ≤ cS1 r / Fintype.card κ * qt (κ × Fin r) (Fintype.card κ) := by have := cS1_pos (r := r); unfold qt; positivity
  rcases Nat.lt_or_ge 1 j with h2 | h2
  · refine le_trans (sum_le_sum fun π _ => ?_) (stage1_le hr hi h2 hjd)
    rw [L1_norm, degOne_sq1, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq1_nonneg _)
  · obtain rfl : j = 1 := by omega
    have : ∀ π : Equiv.Perm (κ × Fin r), L0 (Rt π (gf x y : Fs (κ × Fin r) (Fintype.card κ))) = 0 := fun π => by
      change um (gw x y π) = 0
      have e : gw x y π = fun ω => (if ω (π⁻¹ (x 0)).1 = (π⁻¹ (x 0)).2 then (1 : ℝ) else 0) - if ω (π⁻¹ (y 0)).1 = (π⁻¹ (y 0)).2 then 1 else 0 := by
        funext ω; rw [gw_eq]; simp
      rw [e, um_sub, um_single (π⁻¹ (x 0)).1 fun c => if c = (π⁻¹ (x 0)).2 then (1 : ℝ) else 0,
        um_single (π⁻¹ (y 0)).1 fun c => if c = (π⁻¹ (y 0)).2 then (1 : ℝ) else 0]
      simp
    simp only [this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity
end
end Packets
