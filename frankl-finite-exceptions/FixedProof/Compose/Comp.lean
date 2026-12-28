module

public import FixedProof.Compose.Rows

@[expose] public section

/-! The composition for abstract designations: the sum over the rows, first without exceptions. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}
variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {G : Δ → Acc M M'} {S Q Q₁ A s R C P e₀ Q₀ : ℝ} {d : Δ → Fin M → ℝ} {d' : Δ → Fin M' → ℝ} {Qf : Δ → ℝ}

/-- the cutoff of a row at its fixed start: the left ends of the blocks, for the last row the right ends -/
noncomputable def T0 (r K B L : ℕ) (e : ℕ → ℕ) (G : Acc M M') (i : ℕ) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : ℤ :=
  if i + 1 < r then Tc K B L e (tw G π π') i (i * K) (E e i) else Tc K B L e (tw G (π * Fin.revPerm) (π' * Fin.revPerm)) i 0 0

/-- the central positions of a row, inside -/
def sI (M r K : ℕ) (i : ℕ) : Finset (Fin M) := if i + 1 < r then iv M (i * K) (i * K + K) else iv M (M - K) M
/-- the central positions of a row, outside -/
def sO (M' r : ℕ) (e : ℕ → ℕ) (i : ℕ) : Finset (Fin M') := if i + 1 < r then iv M' (E e i) (E e i + e i) else iv M' (M' - e i) M'

/-- the central score of a row -/
def y0 (r K : ℕ) (e : ℕ → ℕ) (d : Fin M → ℝ) (d' : Fin M' → ℝ) (i : ℕ) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : ℝ :=
  sc d (π • sI M r K i) + sc d' (π' • sO M' r e i)

theorem xr_sum (hr : 0 < r) (d : Fin M → ℝ) (d' : Fin M' → ℝ) (h : ∑ x, d x = 0) (h' : ∑ x, d' x = 0) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) :
    ∑ i, xr hr K e d d' π π' i = 0 := by
  have ev1 : ∀ j : Fin r, ∑ i, ev j i = 1 := fun j => by unfold ev; rw [sum_pi_single']; simp
  unfold xr x2 xs
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_add]
  rw [sum_add_distrib, sum_comm, sum_comm (s := univ) (t := univ) (f := fun i q => d (π q) * _)]
  simp only [← mul_sum, ev1, mul_one]
  rw [Equiv.sum_comp π d, Equiv.sum_comp π' d', h, h', add_zero]

/-- the error of one row -/
noncomputable def er (r : ℕ) (A s R C P e₀ Q₀ S Q Q₁ : ℝ) : ℝ :=
  C * kl r A s (1 / (4 * r ^ 2)) * (P * (2 / R ^ 2 + gz R e₀ Q₀) + 4 * ct Q₁ * (2 * S ^ 2 * (2 / R ^ 2) + S * gz R e₀ Q₀)) +
    2 * kr r A s R * C * (2 * Law.W r Q S * (4 * ct Q₁ * S))

theorem comp_law (w : Law M M' r K B L e ω G S Q) (l0 : Labs ω d d' A s R Q₀ Qf) (hr : 0 < r) (hbig : 32 * (r : ℝ) ^ 4 ≤ M) (hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i)
    (h1 : 1 ≤ e₀ * M) (h1' : ∀ i < r, |(e i : ℝ) - M' / r| + 1 ≤ e₀ * M') (he0 : 0 ≤ e₀) (he : e₀ ≤ 1 / (16 * r ^ 2)) (hP : 0 < P) (hC : 0 ≤ C) (hQ₁ : 0 ≤ Q₁)
    (hm : ∀ i < r, Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') i 0 0 : ℝ) ^ 16) ≤ Q₁ * S ^ 16)
    {F : Δ → Fin r → ℝ → (Fin r → ℝ) → ℝ} (hF : ∀ δ, ω δ ≠ 0 → ∀ i, Smo (F δ i) C)
    (hn : ∀ δ, ω δ ≠ 0 → ∀ x : Fin r → ℝ, ∑ i, x i = 0 → ∀ z : Fin r → ℝ, ∑ i, z i ≤ 0 → ∑ i, F δ i (z i) x ≤ 0) :
    ∑ i : Fin r, Ew M M' ω (fun δ π π' => P * bar hr i (Qf δ) (F δ i (T0 r K B L e (G δ) i π π' / P)) (y0 r K e (d δ) (d' δ) i π π')) ≤
      r * er r A s R C P e₀ Q₀ S Q Q₁ := by
  classical
  have z := w.size
  have hr3 := z.hr
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hp : (0 : ℝ) < 1 / (4 * r ^ 2) := by positivity
  have hp1 : (1 / (4 * r ^ 2) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have W0 : 0 ≤ Law.W r Q S := by unfold Law.W; have := w.hS; positivity
  have S0 : 0 ≤ S := by have := w.hS; linarith
  have c0 := (ct_pos Q₁).le
  have kr0 := kr_nonneg (r := r) (A := A) (R := R) l0.s0
  -- the cutoffs at the selected starts
  let T1 : Fin r → Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℤ := fun i δ π π' =>
    if i.val + 1 < r then Ta w i.val (J K B L e (tw (G δ) π π') i.val) δ π π' else TL w δ π π'
  have row : ∀ i : Fin r, Ew M M' ω (fun δ π π' => P * bar hr i (Qf δ) (F δ i (T0 r K B L e (G δ) i π π' / P)) (y0 r K e (d δ) (d' δ) i π π')) ≤
      Ew M M' ω (fun δ π π' => P * F δ i (T1 i δ π π' / P) (xr hr K e (d δ) (d' δ) π π')) + er r A s R C P e₀ Q₀ S Q Q₁ := fun i => by
    have ii := i.2
    by_cases hi : i.val + 1 < r
    · have c := cut_mid w hr hbal h1 h1' hi (hm i.val i.2)
      have f := row_fixed c w.nonneg w.mass w.hS hQ₁ hP hr3 hr hp hp1 he0 l0.Q0 he l0.lab l0.A0 l0.s0 l0.q l0.R0 hC (F := fun δ => F δ i) fun δ hδ => hF δ hδ i
      have g := sel_row w l0 hr hbig hbal hP hC (F := fun δ => F δ i) (fun δ hδ => hF δ hδ i) hQ₁ (a := i.val) (by omega) (hm i.val i.2)
      have eT : ∀ δ π π', T0 r K B L e (G δ) i π π' = Ta w i.val 0 δ π π' := fun δ π π' => by unfold T0 Ta; rw [ite_eq_left hi, add_zero, sub_zero]
      have ey : ∀ δ π π', y0 r K e (d δ) (d' δ) i π π' = sc (d δ) (π • iv M (i.val * K) (i.val * K + K + 0)) + sc (d' δ) (π' • iv M' (E e i.val) (E e i.val + e i.val - 0)) := fun δ π π' => by
        unfold y0 sI sO; rw [ite_eq_left hi, ite_eq_left hi, add_zero, sub_zero]
      simp only [eT, ey, T1, hi, ite_true]
      simp only [mul_sub, Ew_sub] at f g
      unfold er xr at *
      linarith [(abs_le.mp f).1, (abs_le.mp g).1]
    · have hi' : i = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hi2 : i.val = r - 1 := by omega
      have c := cut_last w hr hbal h1 h1' (hm (r - 1) (by omega))
      rw [← hi'] at c
      have f := row_fixed c w.nonneg w.mass w.hS hQ₁ hP hr3 hr hp hp1 he0 l0.Q0 he l0.lab l0.A0 l0.s0 l0.q l0.R0 hC (F := fun δ => F δ i) fun δ hδ => hF δ hδ i
      have eT : ∀ δ π π', T0 r K B L e (G δ) i π π' = TL w δ π π' := fun δ π π' => by unfold T0 TL; rw [ite_eq_right hi, hi2]
      have ey : ∀ δ π π', y0 r K e (d δ) (d' δ) i π π' = sc (d δ) (π • iv M (M - K - 0) M) + sc (d' δ) (π' • iv M' (M' - e (r - 1) + 0) M') := fun δ π π' => by
        unfold y0 sI sO; rw [ite_eq_right hi, ite_eq_right hi, add_zero, sub_zero, hi2]
      simp only [eT, ey, T1, hi, ite_false]
      simp only [mul_sub, Ew_sub] at f
      have : 0 ≤ 2 * kr r A s R * C * (2 * Law.W r Q S * (4 * ct Q₁ * S)) := by positivity
      unfold er xr at *
      linarith [(abs_le.mp f).1]
  refine (sum_le_sum fun i _ => row i).trans ?_
  rw [sum_add_distrib, ← Ew_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_of_nonpos_left ?_
  -- the signs
  have e0 : Ew M M' ω (fun _ _ _ => (0 : ℝ)) = 0 := by unfold Ew; simp
  rw [← e0]
  refine Ew_mono w.nonneg fun δ hδ π π' => ?_
  rw [← mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos hP.le (hn δ hδ _ (xr_sum hr _ _ (l0.lab δ hδ).c (l0.lab δ hδ).c' π π') (fun i => (T1 i δ π π' : ℝ) / P) ?_)
  rw [← sum_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hP.le
  have key : ∀ a : ℕ, a + 1 ≤ r → ∑ i ∈ range a, Ta w i (J K B L e (tw (G δ) π π') i) δ π π' ≤ J K B L e (tw (G δ) π π') a := by
    intro a
    induction a with
    | zero => intro _; rw [range_zero, sum_empty, J_zero]
    | succ a ih =>
      intro ha
      rw [sum_range_succ]
      exact (add_le_add_left (ih (by omega)) _).trans (J_succ z ((w.rules δ).tw π π') (by omega))
  have hno : ¬ Feas K e (tw (G δ) π π') r 1 univ univ := by
    rw [Feas_tw, smul_finset_univ, smul_finset_univ]; exact w.none δ hδ
  have l1 := J_last z ((w.rules δ).tw π π') hno (lastCut z (w.rules δ) π π')
  have l2 := key (r - 1) (by omega)
  have tot : ∑ i, T1 i δ π π' ≤ 0 := by
    have e1 : ∑ i, T1 i δ π π' = ∑ i ∈ range r, if i + 1 < r then Ta w i (J K B L e (tw (G δ) π π') i) δ π π' else TL w δ π π' :=
      Fin.sum_univ_eq_sum_range (fun i => if i + 1 < r then Ta w i (J K B L e (tw (G δ) π π') i) δ π π' else TL w δ π π') r
    have e2 := sum_range_succ (fun i => if i + 1 < r then Ta w i (J K B L e (tw (G δ) π π') i) δ π π' else TL w δ π π') (r - 1)
    rw [Nat.sub_add_cancel (by omega)] at e2
    rw [e1, e2, ite_eq_right (lt_irrefl _), sum_congr rfl fun i hi => ite_eq_left (by rw [mem_range] at hi; omega)]
    unfold TL; omega
  exact_mod_cast tot

end Last.Comp
