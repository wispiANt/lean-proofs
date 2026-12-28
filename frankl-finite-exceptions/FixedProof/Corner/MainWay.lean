module

public import FixedProof.Corner.MainEnvD
public import FixedProof.Corner.MainLift

@[expose] public section

/-! Lemma 16, along one path of small cost. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ Ē V : ℝ} {P : Dat r} {k m : ℕ} {y : ℕ → Nd r}

/-- a path of small cost from width `m`, parameter `d` -/
structure Way (P : Dat r) (κ : ℝ) (k m : ℕ) (Ē V : ℝ) (y : ℕ → Nd r) : Prop where
  k0 : 0 ≤ κ
  k1 : κ ≤ 1 / 2
  V0 : 0 ≤ V
  m0 : (y 0).m = m
  D0 : (y 0).D = P.d
  ok : ∀ j ≤ k, P.Ok (y j)
  sum : ∀ j ≤ k, ∑ i ∈ range j, P.gam (y i) + (P.cost κ (k - j) (y j) + V * P.bad κ (k - j) (y j)) ≤ Ē
  next : ∀ j < k, ∃ i, y (j + 1) = P.child κ (y j) i

/-- the sum of the average drops -/
noncomputable def Dat.ps (P : Dat r) (y : ℕ → Nd r) (j : ℕ) : ℝ := ∑ i ∈ range j, P.pp (y i)

namespace Way
variable (Y : Way P κ k m Ē V y)
include Y

theorem width {j : ℕ} (hj : j ≤ k) : (y j).m = m - j ∧ j + 1 ≤ m := by
  induction j with
  | zero => have := (Y.ok 0 hj).m1; rw [Y.m0] at this ⊢; omega
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨i, hi⟩ := Y.next j (by omega)
    have h3 := (Y.ok (j + 1) hj).m1
    have h4 : (y (j + 1)).m = (y j).m - 1 := by rw [hi]; rfl
    rw [h4] at h3 ⊢; omega

theorem par {j : ℕ} (hj : j ≤ k) : (y j).D = P.d + κ * P.h * P.ps y j := by
  induction j with
  | zero => rw [Y.D0]; simp [Dat.ps]
  | succ j ih =>
    obtain ⟨i, hi⟩ := Y.next j (by omega)
    have h4 : (y (j + 1)).D = (y j).D + κ * P.h * P.pp (y j) := by rw [hi]; rfl
    rw [h4, ih (by omega)]; unfold Dat.ps; rw [sum_range_succ]; ring

variable (E : Env δ C P)
include E

theorem ps_nonneg (j : ℕ) (hj : j ≤ k) : 0 ≤ P.ps y j :=
  sum_nonneg fun i hi => (E.pp_mem (Y.ok i (by have := mem_range.mp hi; omega))).1

theorem gam_sum {j : ℕ} (hj : j ≤ k) : ∑ i ∈ range j, P.gam (y i) ≤ Ē := by
  have h1 := Y.sum j hj
  have h2 := E.cost_nonneg κ (k - j) (y j)
  have h3 := mul_nonneg Y.V0 (E.bad_nonneg κ (k - j) (y j))
  linarith

theorem gam_one {j : ℕ} (hj : j < k) : P.gam (y j) ≤ Ē := by
  refine le_trans ?_ (Y.gam_sum E (j := j + 1) hj)
  exact single_le_sum (f := fun i => P.gam (y i)) (fun i hi => (E.gam_ge (Y.ok i (by have := mem_range.mp hi; omega))).2.2.2)
    (mem_range.mpr (Nat.lt_succ_self j))

omit Y in
/-- a step of small average drop -/
theorem _root_.Corner.Env.inactive {x : Nd r} (hx : P.Ok x) (hp : P.pp x < 1 / 2) : 1 / 2 ≤ P.E0 x ∧ P.pp x ≤ 2 / P.h * P.gam x := by
  have h1 : 1 / 2 ≤ P.E0 x := by
    rw [E.E0_eq, ← E.pp_eq hx]; exact (by linarith : 1 / 2 ≤ 1 - P.pp x).trans (le_max_right _ _)
  refine ⟨h1, ?_⟩
  have h2 := (E.gam_ge hx).1
  have h0 := E.N.h0
  have h3 : P.h * P.pp x * (1 / 2) ≤ P.h * P.pp x * P.E0 x := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0.le (E.pp_mem hx).1)
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith

/-- the average drops are small before the first active node -/
theorem ps_le {A : ℕ} (hA : 2 ≤ A) {β : ℝ} (hβ1 : β ≤ 1) (hβ : (C * P.w / (P.h * A) + 2 / P.h) * Ē ≤ β) {j : ℕ} (hj : j ≤ k)
    (h : ∀ i < j, P.Jd + A ≤ m - i ∨ P.pp (y i) < 1 / 2) : P.ps y j ≤ β ∧ (y j).D ≤ P.d + P.h := by
  have h0 := E.N.h0; have w0 := E.N.w0; have hC := E.C0
  have hA0 : (0:ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have c0 : 0 ≤ C * P.w / (P.h * A) := by positivity
  have c1 : 0 ≤ 2 / P.h := by positivity
  have key : P.ps y j ≤ (C * P.w / (P.h * A) + 2 / P.h) * ∑ i ∈ range j, P.gam (y i) := by
    induction j with
    | zero => simp [Dat.ps]
    | succ j ih =>
      have ih := ih (by omega) fun i hi => h i (by omega)
      have hx := Y.ok j (by omega)
      have g0 := (E.gam_ge hx).2.2.2
      have hps : P.ps y j ≤ 1 := ih.trans ((mul_le_mul_of_nonneg_left (Y.gam_sum E (by omega)) (by positivity)).trans (hβ.trans hβ1))
      have hD : (y j).D ≤ P.d + P.h := by
        rw [Y.par (by omega)]
        have h2 := Y.k0; have h3 := Y.k1; have h4 := Y.ps_nonneg E j (by omega)
        have : κ * P.h * P.ps y j ≤ 1 * P.h * 1 := by gcongr; linarith
        linarith
      have hstep : P.pp (y j) ≤ (C * P.w / (P.h * A) + 2 / P.h) * P.gam (y j) := by
        rw [add_mul]
        rcases h j (Nat.lt_succ_self j) with h1 | h1
        · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg c1 g0))
          have hw := Y.width (j := j) (by omega)
          obtain ⟨j1, j2, j3⟩ := E.K.J1 hx.D0 (by linarith [E.hept])
          have hG := (j3 (E.win_pred hx)).2.1 (by change P.J (y j).D ≤ P.Jd at j2; omega)
          have hs : (((y j).m - 1 : ℕ) : ℝ) + 1 - P.J (y j).D ≥ A := by
            have : P.J (y j).D + A ≤ (y j).m - 1 + 1 := by change P.J (y j).D ≤ P.Jd at j2; omega
            have : ((P.J (y j).D : ℕ) : ℝ) + A ≤ (((y j).m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          have h2 : P.h * A / (C * P.w) ≤ max 0 (P.G ((y j).m - 1) (y j).D) := by
            refine le_trans ?_ (hG.trans (le_max_right _ _))
            gcongr
          have h3 := (E.gam_ge hx).2.2.1
          have h4 := mul_le_mul_of_nonneg_left h2 (E.pp_mem hx).1
          have h5 := h4.trans h3
          have h6 : P.pp (y j) = C * P.w / (P.h * A) * (P.pp (y j) * (P.h * A / (C * P.w))) := by field_simp
          rw [h6]; gcongr
        · exact (E.inactive hx h1).2.trans (le_add_of_nonneg_left (mul_nonneg c0 g0))
      unfold Dat.ps at ih ⊢
      rw [sum_range_succ, sum_range_succ, mul_add]
      exact add_le_add ih hstep
  have h1 : P.ps y j ≤ β := key.trans ((mul_le_mul_of_nonneg_left (Y.gam_sum E hj) (by positivity)).trans hβ)
  refine ⟨h1, ?_⟩
  rw [Y.par hj]
  have h2 := Y.k0; have h3 := Y.k1; have h4 := Y.ps_nonneg E j hj
  have : κ * P.h * P.ps y j ≤ 1 * P.h * 1 := by gcongr <;> linarith
  linarith

/-- there is an active node not far below the turn -/
theorem active {A A₁ : ℕ} (hA : 2 ≤ A) {β : ℝ} (hβ1 : β ≤ 1) (hβ : (C * P.w / (P.h * A) + 2 / P.h) * Ē ≤ β) (hM : (2 * C + 1) * δ ≤ 1)
    (hA₁ : 2 * Ē < (A₁ / C - C) * (P.h / P.w)) (hs : (A₁:ℝ) + 2 ≤ P.sg * P.w) (hJA : A₁ + 1 ≤ P.Jd) (hmJ : P.Jd + A ≤ m)
    (hk : m + A₁ < P.Jd + k) : ∃ j, m - (P.Jd + A) ≤ j ∧ j + P.Jd ≤ m + A₁ ∧ 1 / 2 ≤ P.pp (y j) ∧
      ∀ i < j, P.Jd + A ≤ m - i ∨ P.pp (y i) < 1 / 2 := by
  classical
  have ex : ∃ j, m - (P.Jd + A) ≤ j ∧ j ≤ m + A₁ - P.Jd ∧ 1 / 2 ≤ P.pp (y j) := by
    by_contra hcon; push Not at hcon
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = m + A₁ - P.Jd := ⟨_, rfl⟩
    have hp := hcon n₁ (by omega) (by omega)
    have hx := Y.ok n₁ (by omega)
    have hD := (Y.ps_le E hA hβ1 hβ (j := n₁) (by omega) fun i hi => by
      by_cases h : P.Jd + A ≤ m - i
      · exact Or.inl h
      · exact Or.inr (hcon i (by omega) (by omega))).2
    have hg := E.g_tel_D hM A₁ hs hJA hx.D0 hD
    have hw := (Y.width (j := n₁) (by omega)).1
    have e : P.Jd - 1 - A₁ = (y n₁).m - 1 := by omega
    rw [e] at hg
    have h1 := (E.gam_ge hx).2.1
    have h2 := (E.inactive hx hp).1
    have h3 : 1 / 2 * max 0 (P.g ((y n₁).m - 1) (y n₁).D) ≤ P.E0 (y n₁) * max 0 (P.g ((y n₁).m - 1) (y n₁).D) := by
      have := le_max_left 0 (P.g ((y n₁).m - 1) (y n₁).D); gcongr
    have h4 := le_max_right 0 (P.g ((y n₁).m - 1) (y n₁).D)
    have h5 := Y.gam_one E (j := n₁) (by omega)
    linarith
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, by have := (Nat.find_spec ex).2.1; omega, (Nat.find_spec ex).2.2, fun i hi => ?_⟩
  have h1 := Nat.find_min ex hi
  have h2 := (Nat.find_spec ex).2.1
  by_cases h : P.Jd + A ≤ m - i
  · exact Or.inl h
  · right
    by_contra h3; push Not at h3
    exact h1 ⟨by omega, by omega, h3⟩

/-- the lifts along the path -/
theorem lifts {D : Fin r → Finset (Finset ℕ)} (l : Fin r) {j : ℕ} (hj : j ≤ k) (h0 : dd (D l) (lift P.n P.d m ((y 0).S l)) ≤ P.chi * (D l).card)
    (hD : ∀ i < j, (y i).D ≤ P.d + P.h) (hs : P.chi + 432 * r * r * P.h * P.ps y j + 12 * P.chi * j ≤ 1) :
    dd (D l) (lift P.n P.d (y j).m ((y j).S l)) ≤ (P.chi + 432 * r * r * P.h * P.ps y j + 12 * P.chi * j) * (D l).card := by
  have hchi := E.N.chi0
  have hh := E.N.h0
  have hr0 := P.r0
  induction j with
  | zero => rw [Y.m0]; simpa [Dat.ps] using h0
  | succ j ih =>
    have hx := Y.ok j (by omega)
    have p0 := (E.pp_mem hx).1
    have e : P.ps y (j + 1) = P.ps y j + P.pp (y j) := by unfold Dat.ps; rw [sum_range_succ]
    rw [e] at hs ⊢
    push_cast at hs ⊢
    have c0 : 0 ≤ 432 * r * r * P.h * P.pp (y j) := by positivity
    have ih := ih (by omega) (fun i hi => hD i (by omega)) (by linarith)
    obtain ⟨i, hi⟩ := Y.next j (by omega)
    have h1 := E.lift_step (κ := κ) hx (hD j (Nat.lt_succ_self j)) i l
    rw [← hi] at h1
    have h2 := dd_tri (D l) (lift P.n P.d (y j).m ((y j).S l)) (lift P.n P.d (y (j + 1)).m ((y (j + 1)).S l))
    have h3 : ((lift P.n P.d (y j).m ((y j).S l)).card : ℝ) ≤ 2 * (D l).card := by
      have h4 : dd (D l) (lift P.n P.d (y j).m ((y j).S l)) ≤ 1 * (D l).card :=
        ih.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      have h5 : (lift P.n P.d (y j).m ((y j).S l)).card ≤ (lift P.n P.d (y j).m ((y j).S l) \ D l).card + (D l).card :=
        card_le_card_sdiff_add_card
      have h5 : ((lift P.n P.d (y j).m ((y j).S l)).card : ℝ) ≤ (lift P.n P.d (y j).m ((y j).S l) \ D l).card + (D l).card := by exact_mod_cast h5
      have h6 : (0:ℝ) ≤ (D l \ lift P.n P.d (y j).m ((y j).S l)).card := Nat.cast_nonneg _
      unfold dd at h4; linarith
    have h4 : P.ll (y j) l ≤ r * P.pp (y j) := by
      rw [E.pp_eq hx, mul_div_cancel₀ _ P.r0.ne']
      exact single_le_sum (f := fun l => P.ll (y j) l) (fun l _ => (E.ll_mem hx l).1) (mem_univ l)
    have h5 : 216 * r * (P.h * P.ll (y j) l) + 6 * P.chi ≤ 216 * r * (P.h * (r * P.pp (y j))) + 6 * P.chi := by gcongr
    have h6 := mul_le_mul h5 h3 (Nat.cast_nonneg _) (by positivity)
    linarith

/-- the radii along the path -/
theorem radii {Cb τ e₀ : ℝ} (hb : BR κ Cb P) (hCb : 2 * C * Cb * δ ≤ 1) (hCb0 : 0 ≤ Cb) (h0 : ∀ l, |P.XX (y 0) l - P.B m P.d| ≤ e₀)
    {j : ℕ} (hj : j ≤ k) (hD : ∀ i < j, (y i).D ≤ P.d + P.h) (hτ : ∀ i < j, max 0 (P.g (m - i - 1) P.d) ≤ τ)
    (hB : ∀ i < j, 3 ≤ m - i ∧ P.Rk (m - i - 1) (P.B (m - i - 1) (y i).D)) (l : Fin r) :
    |P.XX (y j) l - P.B (y j).m (y j).D| ≤ (1 + 2 * C / P.w) ^ j * (e₀ + 5 * r * P.ps y j + j * (2 * τ + 5 * (C * P.chi))) := by
  have hC := E.C0
  have w0 := E.N.w0
  have hchi : 0 ≤ C * P.chi := mul_nonneg hC.le E.N.chi0.le
  have hc : 1 ≤ 1 + 2 * C / P.w := le_add_of_nonneg_right (by positivity)
  induction j generalizing l with
  | zero => rw [Y.m0, Y.D0]; simpa [Dat.ps] using h0 l
  | succ j ih =>
    have hx := Y.ok j (by omega)
    have p0 := (E.pp_mem hx).1
    have e : P.ps y (j + 1) = P.ps y j + P.pp (y j) := by unfold Dat.ps; rw [sum_range_succ]
    have hτj := hτ j (Nat.lt_succ_self j)
    have t0 : 0 ≤ τ := (le_max_left _ _).trans hτj
    obtain ⟨i, hi⟩ := Y.next j (by omega)
    have hw := (Y.width (j := j) (by omega)).1
    obtain ⟨b1, b2⟩ := hB j (Nat.lt_succ_self j)
    have h1 := E.step_B (τ := τ) hb hCb hCb0 hx Y.k0 Y.k1 (hD j (Nat.lt_succ_self j)) (by omega) (by rw [hw]; exact b2) (by rw [hw]; exact hτj)
      (fun l => ih (by omega) (fun i hi => hD i (by omega)) (fun i hi => hτ i (by omega)) (fun i hi => hB i (by omega)) l) i l
    rw [← hi] at h1
    have hm : (y (j + 1)).m = (y j).m - 1 := by rw [hi]; rfl
    rw [hm]
    refine h1.trans ?_
    have h2 : 0 ≤ 5 * r * P.pp (y j) + 2 * τ + 5 * (C * P.chi) := by have := P.r0; positivity
    have h3 := le_mul_of_one_le_left h2 (one_le_pow₀ hc (n := j + 1))
    rw [e, pow_succ]
    rw [pow_succ] at h3
    push_cast
    linarith

end Way
end Corner
