module

public import FixedProof.Corner.MainPersistB

@[expose] public section

/-! Lemma 17 for all descendants, and the radii modulo `1`. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ V : ℝ} {P : Dat r}

/-- the descendants of a node, with a rank for every row -/
inductive Desc (P : Dat r) (κ : ℝ) (y : Nd r) (K : Fin r → ℕ) : ℕ → Nd r → (Fin r → ℕ) → Prop
  | zero : Desc P κ y K 0 y K
  | succ {j : ℕ} {x : Nd r} {K' : Fin r → ℕ} (h : Desc P κ y K j x K') (i : Fin r) :
      Desc P κ y K (j + 1) (P.child κ x i) fun l => if l = i then K' l - 1 else K' l

namespace Env
variable (E : Env δ C P)
include E

theorem cost_mono (k : ℕ) (x : Nd r) : P.cost κ k x ≤ P.cost κ (k + 1) x := by
  induction k generalizing x with
  | zero => exact E.cost_nonneg κ 1 x
  | succ k ih =>
    by_cases hx : P.Ok x
    · rw [cost_succ hx, cost_succ hx]
      exact add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (E.pr_nonneg hx i))
    · have : P.cost κ (k + 1) x = 0 := by unfold Dat.cost; rw [if_neg hx]
      rw [this]; exact E.cost_nonneg κ _ x

theorem cost_mono' {k k' : ℕ} (h : k ≤ k') (x : Nd r) : P.cost κ k x ≤ P.cost κ k' x := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact ih.trans (E.cost_mono k' x)

/-- the potential of a child -/
theorem pot_child (hV : 0 ≤ V) {x : Nd r} (hx : P.Ok x) (k : ℕ) (i : Fin r) :
    P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i) ≤ 2 * r * (P.cost κ (k + 1) x + V * P.bad κ (k + 1) x) := by
  have hr0 := P.r0
  have h1 := single_le_sum (f := fun i => P.pr x i * P.cost κ k (P.child κ x i))
    (fun i _ => mul_nonneg (E.pr_nonneg hx i) (E.cost_nonneg κ k _)) (mem_univ i)
  have h2 := single_le_sum (f := fun i => P.pr x i * P.bad κ k (P.child κ x i))
    (fun i _ => mul_nonneg (E.pr_nonneg hx i) (E.bad_nonneg κ k _)) (mem_univ i)
  rw [cost_succ hx, bad_succ hx]
  have h3 := (E.gam_ge hx).2.2.2
  have h4 := mul_le_mul_of_nonneg_left h2 hV
  have h5 : 0 ≤ P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i) :=
    add_nonneg (E.cost_nonneg κ k _) (mul_nonneg hV (E.bad_nonneg κ k _))
  have h6 := mul_le_mul_of_nonneg_right (E.pr_ge hx i) h5
  have h7 : P.pr x i * (P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i)) ≤
      P.gam x + ∑ i, P.pr x i * P.cost κ k (P.child κ x i) + V * ∑ i, P.pr x i * P.bad κ k (P.child κ x i) := by
    linarith
  have h8 := mul_le_mul_of_nonneg_left (h6.trans h7) (show 0 ≤ 2 * (r:ℝ) by linarith)
  have e : 2 * (r:ℝ) * (1 / (2 * r) * (P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i))) =
      P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i) := by field_simp
  rwa [e] at h8

variable {y : Nd r} {K : Fin r → ℕ} {Ē Θ : ℝ} {k a : ℕ}

/-- all descendants up to depth `a ≤ k` are nodes in the window -/
theorem desc_ok (hV : 0 < V) (hak : a ≤ k) (h0 : P.cost κ k y + V * P.bad κ k y ≤ Ē) (hĒ : (2 * r) ^ a * Ē < V)
    {j : ℕ} {x : Nd r} {K' : Fin r → ℕ} (h : Desc P κ y K j x K') : j ≤ a →
    P.Ok x ∧ P.cost κ (k - j) x + V * P.bad κ (k - j) x ≤ (2 * r) ^ j * Ē := by
  have hr3 := P.r3'
  have Ē0 : 0 ≤ Ē := (add_nonneg (E.cost_nonneg κ k y) (mul_nonneg hV.le (E.bad_nonneg κ k y))).trans h0
  have ok : ∀ j ≤ a, ∀ x, P.cost κ (k - j) x + V * P.bad κ (k - j) x ≤ (2 * r) ^ j * Ē → P.Ok x := fun j hj x hx =>
    ok_of_bad (k := k - j) (κ := κ) (by
      have h1 := E.cost_nonneg κ (k - j) x
      have h2 : (2 * (r:ℝ)) ^ j * Ē ≤ (2 * r) ^ a * Ē := by gcongr; linarith
      by_contra hcon; push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon hV.le
      linarith)
  induction h with
  | zero =>
    intro _
    have h1 : P.cost κ (k - 0) y + V * P.bad κ (k - 0) y ≤ (2 * r) ^ 0 * Ē := by simpa using h0
    exact ⟨ok 0 (Nat.zero_le _) y h1, h1⟩
  | @succ j x K' h i ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := E.pot_child (κ := κ) hV.le h1 (k - (j + 1)) i
    rw [show k - (j + 1) + 1 = k - j by omega] at h3
    have h4 : P.cost κ (k - (j + 1)) (P.child κ x i) + V * P.bad κ (k - (j + 1)) (P.child κ x i) ≤ (2 * r) ^ (j + 1) * Ē := by
      refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans (le_of_eq ?_))
      rw [pow_succ]; ring
    exact ⟨ok (j + 1) hj _ h4, h4⟩

/-- the drops at a node with `p ≥ 1/2`, from its cost -/
theorem e_of_gam {x : Nd r} (hx : P.Ok x) (hp : 1 / 2 ≤ P.pp x) (l : Fin r) :
    |1 - P.ll x l| ≤ 2 * r / P.h * P.gam x + r * (C * P.chi) := by
  have h0 := E.N.h0
  have hr3 := P.r3'
  have h1 := (E.gam_ge hx).1
  have h2 : P.h * (1 / 2) * P.E0 x ≤ P.h * P.pp x * P.E0 x := by have := E.E0_nonneg (x := x); gcongr
  have h3 : P.E0 x ≤ 2 / P.h * P.gam x := by rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 P.r0.le
  have h5 : r * (2 / P.h * P.gam x) = 2 * r / P.h * P.gam x := by ring
  have hchi : 0 ≤ C * P.chi := mul_nonneg E.C0.le E.N.chi0.le
  have h6 := mul_le_mul_of_nonneg_right (show 1 ≤ (r:ℝ) by linarith) hchi
  have h7 : 0 ≤ 2 * r / P.h * P.gam x := mul_nonneg (by have := P.r0; positivity) (E.gam_ge hx).2.2.2
  exact abs_le.mpr ⟨by linarith [(E.ll_mem hx l).2], by linarith [E.e_le hx l]⟩

/-- **Lemma 17**: descendants of an active cheap node are active, with drops close to `1`. -/
theorem desc_act (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hd : 10000 * r * (C * δ) ≤ 1) (hV : 0 < V) (hak : a ≤ k)
    (h0 : P.cost κ k y + V * P.bad κ k y ≤ Ē) (hĒ : (2 * r) ^ a * Ē < V) (hp : 1 / 2 ≤ P.pp y)
    (hΘ : 2 * r / P.h * ((2 * r) ^ a * Ē) + r * (C * P.chi) ≤ Θ) (hΘ1 : 1000 * r * Θ ≤ 1)
    {j : ℕ} {x : Nd r} {K' : Fin r → ℕ} (h : Desc P κ y K j x K') : j ≤ a → 1 / 2 ≤ P.pp x ∧ (j < a → ∀ l, |1 - P.ll x l| ≤ Θ) := by
  have hr3 := P.r3'
  have hh := E.N.h0
  have Ē0 : 0 ≤ Ē := (add_nonneg (E.cost_nonneg κ k y) (mul_nonneg hV.le (E.bad_nonneg κ k y))).trans h0
  have drop : ∀ {j : ℕ} {x : Nd r} {K' : Fin r → ℕ}, Desc P κ y K j x K' → j < a → 1 / 2 ≤ P.pp x → ∀ l, |1 - P.ll x l| ≤ Θ := by
    intro j x K' h hj hp l
    obtain ⟨h1, h2⟩ := E.desc_ok hV hak h0 hĒ h hj.le
    refine (E.e_of_gam h1 hp l).trans (le_trans ?_ hΘ)
    have h3 : P.gam x ≤ (2 * r) ^ a * Ē := by
      rw [show k - j = (k - j - 1) + 1 by omega, cost_succ h1] at h2
      have h4 : 0 ≤ ∑ i, P.pr x i * P.cost κ (k - j - 1) (P.child κ x i) :=
        sum_nonneg fun i _ => mul_nonneg (E.pr_nonneg h1 i) (E.cost_nonneg κ _ _)
      have h5 := mul_nonneg hV.le (E.bad_nonneg κ (k - j - 1 + 1) x)
      have h6 : (2 * (r:ℝ)) ^ j * Ē ≤ (2 * r) ^ a * Ē := by gcongr; linarith
      linarith
    gcongr
  induction h with
  | zero => exact fun _ => ⟨hp, fun h => drop .zero h hp⟩
  | @succ j x K' h i ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := h2 (by omega)
    have hx := (E.desc_ok hV hak h0 hĒ h (by omega)).1
    have h4 : ∀ l, 3 / 4 ≤ P.ll (P.child κ x i) l := E.persist hx hκ hκ1
      (fun i => (E.desc_ok hV hak h0 hĒ (h.succ i) hj).1) (θ := Θ) ((abs_nonneg _).trans (h3 i)) hΘ1 hd
      (fun l => (le_abs_self _).trans (h3 l)) i
    have hc := (E.desc_ok hV hak h0 hĒ (h.succ i) hj).1
    have h5 : 1 / 2 ≤ P.pp (P.child κ x i) := by rw [E.pp_eq hc]; exact E.le_avg hc fun l => (by norm_num : (1:ℝ) / 2 ≤ 3 / 4).trans (h4 l)
    exact ⟨h5, fun h' => drop (h.succ i) h' h5⟩

/-- radii of a child modulo `1` -/
theorem shift_one (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) {x : Nd r} (hx : P.Ok x) (h : ∀ l, |1 - P.ll x l| ≤ Θ) (i l : Fin r) :
    |P.XX (P.child κ x i) l - (P.XX x l - if l = i then 1 else 0)| ≤ 3 * Θ + 2 * (C * P.chi) := by
  have h1 := (E.child_X hx hκ hκ1 i l).1
  have h2 := E.X_z' hx l
  have h3 := h l
  have hC0 := E.C0
  have hCh : C * (κ * P.h * P.pp x) ≤ 1 / 3000 := by
    have h1 : κ * P.h * P.pp x ≤ 1 / 2 * P.h * 2 := by
      have := E.N.h0; have := (E.pp_mem hx).1; have := E.pp2 hx; gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 hC0.le
    have h3 := mul_le_mul_of_nonneg_left E.N.hle hC0.le
    linarith [E.Cd]
  have h4 := mul_le_mul_of_nonneg_right hCh (abs_nonneg (1 - P.ll x l))
  obtain ⟨a1, a2⟩ := abs_le.mp h1; obtain ⟨a3, a4⟩ := abs_le.mp h2; obtain ⟨a5, a6⟩ := abs_le.mp h3
  have h5 := abs_nonneg (1 - P.ll x l)
  split_ifs at a1 a2 ⊢ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- radii of descendants against the ranks -/
theorem desc_rad (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hK : ∀ l, a ≤ K l)
    (hok : ∀ {j : ℕ} {x : Nd r} {K' : Fin r → ℕ}, Desc P κ y K j x K' → j < a → P.Ok x ∧ ∀ l, |1 - P.ll x l| ≤ Θ)
    {j : ℕ} {x : Nd r} {K' : Fin r → ℕ} (h : Desc P κ y K j x K') : j ≤ a → ∀ l, a ≤ K' l + j ∧
      |(P.XX x l - K' l) - (P.XX y l - K l)| ≤ j * (3 * Θ + 2 * (C * P.chi)) := by
  induction h with
  | zero => exact fun _ l => ⟨hK l, by simp⟩
  | @succ j x K' h i ih =>
    intro hj l
    obtain ⟨h1, h2⟩ := ih (by omega) l
    obtain ⟨hx, h3⟩ := hok h (by omega)
    have h4 := E.shift_one hκ hκ1 hx h3 i l
    refine ⟨by change a ≤ (if l = i then K' l - 1 else K' l) + (j + 1); split <;> omega, ?_⟩
    have e : ((if l = i then K' l - 1 else K' l : ℕ) : ℝ) = K' l - if l = i then 1 else 0 := by
      split
      · rw [Nat.cast_sub (by omega), Nat.cast_one]
      · rw [sub_zero]
    change |(P.XX (P.child κ x i) l - ((if l = i then K' l - 1 else K' l : ℕ) : ℝ)) - (P.XX y l - K l)| ≤ _
    rw [e]
    have h5 := abs_add_le (P.XX (P.child κ x i) l - (P.XX x l - if l = i then 1 else 0)) ((P.XX x l - K' l) - (P.XX y l - K l))
    push_cast
    refine le_trans (le_of_eq (congrArg abs ?_)) (h5.trans (by linarith))
    ring

/-- **Lemma 18**, first part: the radii are almost integers. -/
theorem near_int (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hV : 0 < V) (hak : a ≤ k) (ha : 1 ≤ a)
    (h0 : P.cost κ k y + V * P.bad κ k y ≤ Ē) (hĒ : (2 * r) ^ a * Ē < V)
    (hact : ∀ {j : ℕ} {x : Nd r} {K' : Fin r → ℕ}, Desc P κ y (fun _ => a) j x K' → j < a →
      P.Ok x ∧ 1 / 2 ≤ P.pp x ∧ ∀ l, |1 - P.ll x l| ≤ Θ) (l : Fin r) :
    ∃ q : ℤ, |P.XX y l - q| ≤ C * P.w * (2 * r / P.h * (Ē / a)) + (a * (3 * Θ + 2 * (C * P.chi)) + Θ + 2 * (C * P.chi) + C * P.w * (r * (C * P.chi))) := by
  have hr3 := P.r3'
  have Ē0 : 0 ≤ Ē := (add_nonneg (E.cost_nonneg κ k y) (mul_nonneg hV.le (E.bad_nonneg κ k y))).trans h0
  have hĒV : Ē < V := lt_of_le_of_lt (le_mul_of_one_le_left Ē0 (one_le_pow₀ (by linarith))) hĒ
  obtain ⟨Y, Y0, Y1, Y2⟩ := E.path hV k y (by linarith)
  have hD : ∀ j ≤ a, ∃ K', Desc P κ y (fun _ => a) j (Y j) K' := fun j => by
    induction j with
    | zero => exact fun _ => ⟨_, by rw [Y0]; exact .zero⟩
    | succ j ih =>
      intro hj
      obtain ⟨K', h⟩ := ih (by omega)
      obtain ⟨i, hi⟩ := Y2 j (by omega)
      exact ⟨_, by rw [hi]; exact h.succ i⟩
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨j, hj, hg⟩ : ∃ j < a, P.gam (Y j) ≤ Ē / a := by
    by_contra hcon; push Not at hcon
    have h1 : ∑ _j ∈ range a, Ē / a < ∑ j ∈ range a, P.gam (Y j) :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.mpr ha⟩ fun j hj => hcon j (mem_range.mp hj)
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ ha0.ne'] at h1
    have h2 := (Y1 a hak).2
    have h3 := E.cost_nonneg κ (k - a) (Y a)
    have h4 := mul_nonneg hV.le (E.bad_nonneg κ (k - a) (Y a))
    linarith
  obtain ⟨K', hd⟩ := hD j hj.le
  obtain ⟨hx, hp, he⟩ := hact hd hj
  obtain ⟨u, hu⟩ : ∃ u, (Y j).m = u + 1 := ⟨(Y j).m - 1, by have := hx.m1; omega⟩
  obtain ⟨q, hq⟩ := (E.K.row (E.node hx hu l).1).2.2.1
  have h1 := E.X_z' hx l
  have h2 := (E.desc_rad hκ hκ1 (fun _ => le_rfl) (fun h h' => ⟨(hact h h').1, (hact h h').2.2⟩) hd hj.le l).2
  have h3 := E.e_of_gam hx hp l
  have hC0 := E.C0
  have hh := E.N.h0
  have w0 := E.N.w0
  have hchi : 0 ≤ C * P.chi := mul_nonneg hC0.le E.N.chi0.le
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (he l)
  have h4 : 2 * r / P.h * P.gam (Y j) ≤ 2 * r / P.h * (Ē / a) := by gcongr
  have h5 : C * P.w * |1 - P.ll (Y j) l| ≤ C * P.w * (2 * r / P.h * (Ē / a) + r * (C * P.chi)) := by gcongr; linarith
  have h6 : (j:ℝ) * (3 * Θ + 2 * (C * P.chi)) ≤ a * (3 * Θ + 2 * (C * P.chi)) := by
    have : (j:ℝ) ≤ a := by exact_mod_cast hj.le
    gcongr
  refine ⟨q + a - K' l, ?_⟩
  push_cast
  have h7 := he l
  obtain ⟨a1, a2⟩ := abs_le.mp h1; obtain ⟨a3, a4⟩ := abs_le.mp h2; obtain ⟨a5, a6⟩ := abs_le.mp hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Env
end Corner
