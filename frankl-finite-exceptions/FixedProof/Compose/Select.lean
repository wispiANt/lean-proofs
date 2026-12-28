module

public import FixedProof.Compose.RowFix
public import FixedProof.Compose.Shift

@[expose] public section

/-! A middle row at the selected start against the same row at its fixed start, with a weight of all the scores. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}
variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {G : Δ → Acc M M'} {S Q Q₁ A s R C P : ℝ} {d : Δ → Fin M → ℝ} {d' : Δ → Fin M' → ℝ}

/-- the scores of the rows -/
noncomputable def xr (hr : 0 < r) (K : ℕ) (e : ℕ → ℕ) (d : Fin M → ℝ) (d' : Fin M' → ℝ) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : Fin r → ℝ :=
  x2 d d' (fun q => ev (rowI r K hr q)) (fun q => ev (rowO r e hr q)) π π'

/-- the labels: sum zero, bounds and moments -/
structure Labs (ω : Δ → ℝ) (d : Δ → Fin M → ℝ) (d' : Δ → Fin M' → ℝ) (A s R Q₀ : ℝ) (Qf : Δ → ℝ) : Prop where
  lab : ∀ δ, ω δ ≠ 0 → Lab (d δ) (d' δ) A s (Qf δ) R
  q : ∀ δ, ω δ ≠ 0 → Qf δ ≤ Q₀
  Q0 : 0 ≤ Q₀
  A0 : 0 ≤ A
  s0 : 0 ≤ s
  R0 : 0 < R

/-- the constant of one step with the bound `A / R` of the labels -/
noncomputable def kr (r : ℕ) (A s R : ℝ) : ℝ := 300 * (1 + s) * (4 * r ^ 2) ^ 5 * ((1 + A) ^ 2 * (1 / R ^ 2))

theorem kr_nonneg {A s R : ℝ} (hs : 0 ≤ s) : 0 ≤ kr r A s R := by unfold kr; positivity

theorem kst_le {n : ℕ} {A s R : ℝ} (R0 : 0 < R) (hn : R ^ 2 ≤ n) (A0 : 0 ≤ A) (hs : 0 ≤ s) : kst r (A * √n / R) s n ≤ kr r A s R := by
  unfold kst kr
  calc _ = 300 * (1 + s) * (4 * r ^ 2) ^ 5 * ((1 + A * √n / R) ^ 2 * (1 / n)) := by rw [div_pow, one_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (resc_sq R0 hn A0) (by positivity)

theorem Step1.le {ι : Type*} [Fintype ι] {κ : Fin M → ι → ℝ} {d : Fin M → ℝ} {X Y Y₁ : Finset (Fin M)} {k k' : ℝ} (h : Step1 d κ X Y Y₁ k) (hk : k ≤ k') : Step1 d κ X Y Y₁ k' :=
  fun H C x0 φ ψ hH => (h H C x0 φ ψ hH).trans (by have := hH.C0; have := n4_nonneg fun π : Equiv.Perm (Fin M) => ψ (π • Y); gcongr)

variable (w : Law M M' r K B L e ω G S Q)
include w

/-- the cutoff of the row `a` at the start `j` -/
noncomputable def Ta (_ : Law M M' r K B L e ω G S Q) (a : ℕ) (j : ℤ) (δ : Δ) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : ℤ :=
  Tc K B L e (tw (G δ) π π') a (a * K + j) (E e a - j)

omit w in
theorem Ta_ge (w : Law M M' r K B L e ω G S Q) (a : ℕ) (j : ℤ) (δ : Δ) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : -(B : ℤ) ≤ Ta w a j δ π π' := Tc_ge ..
omit w in
theorem Ta_le (w : Law M M' r K B L e ω G S Q) (a : ℕ) (j : ℤ) (δ : Δ) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : Ta w a j δ π π' ≤ L := Tc_le ..

theorem room_a {a : ℕ} (h2 : a + 2 ≤ r) {j : ℤ} (x1 : -(a * B : ℤ) ≤ j) (x2 : j ≤ a * L) : Room M M' K B L e a (a * K + j) (E e a - j) := by
  have s := w.size
  have hr := s.hr
  have a6 := Sizes.mulB (r := r) (B := B) (a := a) (by omega); have a7 := s.mulL (a := a) (by omega)
  have a4 := s.LB; have a5 := s.BK
  have r3 : 3 * (B : ℤ) ≤ r * B := by gcongr; exact_mod_cast hr
  exact s.room (by omega) (by omega) (by omega) fun h => by subst h; simp only [Nat.cast_zero, zero_mul, neg_zero] at x1 x2; omega

theorem sel_term {Q₀ : ℝ} {Qf : Δ → ℝ} (l0 : Labs ω d d' A s R Q₀ Qf) (hr : 0 < r) (hbig : 32 * (r : ℝ) ^ 4 ≤ M) (hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i)
    (hC : 0 ≤ C) {H : Δ → (Fin r → ℝ) → ℝ} (hH : ∀ δ, ω δ ≠ 0 → Wt 3 (H δ) C)
    {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 2 ≤ r) {j l : ℤ} (hj1 : -(a * B : ℤ) < j) (hj2 : j ≤ a * L) (hl1 : -(B : ℤ) < l) (hl2 : l ≤ L) :
    |Ew M M' ω fun δ π π' => ind j (J K B L e (tw (G δ) π π') a) * (ind l (Ta w a j δ π π') - ind l (Ta w a (j - 1) δ π π')) * H δ (xr hr K e (d δ) (d' δ) π π')| ≤
      (2 * kr r A s R) * C * (√(Ew M M' ω fun δ π π' => ind j (J K B L e (tw (G δ) π π') a) ^ 2) * √√(Ew M M' ω fun δ π π' => ind l (Ta w a j δ π π') ^ 4)) := by
  classical
  have z := w.size
  have hLe := z.Le (i := a) (by omega)
  have hBK := z.BK
  let U : Δ → Finset (Fin M) → Finset (Fin M') → ℝ := fun δ X X' => (if Feas K e (G δ) a j X X' then 1 else 0) - if j ≤ 0 then 1 else 0
  let V : Δ → Finset (Fin M) → Finset (Fin M') → ℝ := fun δ X X' => (if G δ a l X X' then 1 else 0) - if l ≤ 0 then 1 else 0
  have eU : ∀ δ π π', ind j (J K B L e (tw (G δ) π π') a) = U δ (π • iv M 0 (a * K + j)) (π' • iv M' 0 (E e a - j)) := fun δ π π' => by
    unfold ind; simp only [U]; congr 1
    exact if_congr ((le_J z ((w.rules δ).tw π π') h1 (by omega) hj1 hj2).trans Feas_tw) rfl rfl
  have eV : ∀ j' : ℤ, -(a * B : ℤ) ≤ j' → j' ≤ a * L → ∀ δ π π', ind l (Ta w a j' δ π π') =
      V δ (π • iv M (a * K + j') (a * K + j' + K + l)) (π' • iv M' (E e a - j') (E e a - j' + e a - l)) := fun j' x1 x2 δ π π' => by
    unfold ind Ta; simp only [V]; congr 1
    exact if_congr (le_Tc ((w.rules δ).tw π π') (by omega) (room_a w h2 x1 x2) hLe) rfl rfl
  simp only [eU, eV j hj1.le hj2, eV (j - 1) (by omega) (by omega)]
  rw [two_mul]
  have R0 := l0.R0; have A0 := l0.A0
  refine two_Ew w.nonneg w.mass (fun δ hδ => (step_in z l0.s0 (by positivity) hr hbig (l0.lab δ hδ).m (fun x => resc R0 (l0.lab δ hδ).hN ((l0.lab δ hδ).b x)) h1 h2 hj1 hj2 hl1 hl2).le (kst_le R0 (l0.lab δ hδ).hN A0 l0.s0))
    (fun δ hδ => (step_out z l0.s0 (by positivity) hr hbal (l0.lab δ hδ).m' (fun x => resc R0 (l0.lab δ hδ).hN' ((l0.lab δ hδ).b' x)) h1 h2 hj1 hj2 hl1 hl2).le (kst_le R0 (l0.lab δ hδ).hN' A0 l0.s0))
    (kr_nonneg l0.s0) (kr_nonneg l0.s0) ?_ hC hH U V
  have q1 := room_a w h2 hj1.le hj2; have q2 := room_a w h2 (j := j - 1) (by omega) (by omega)
  obtain ⟨u1, u2, u3, u4⟩ := q1; obtain ⟨v1, v2, v3, v4⟩ := q2
  have b2 := z.LB
  have c1 := card_iv (M := M) (p := a * K + j) (q := a * K + j + K + l) (by omega) (by omega) (by omega)
  have c2 := card_iv (M := M) (p := a * K + (j - 1)) (q := a * K + (j - 1) + K + l) (by omega) (by omega) (by omega)
  zify; rw [c1, c2]; ring

/-- the row at the selected start -/
theorem sel_row {Q₀ : ℝ} {Qf : Δ → ℝ} (l0 : Labs ω d d' A s R Q₀ Qf) (hr : 0 < r) (hbig : 32 * (r : ℝ) ^ 4 ≤ M) (hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i)
    (hP : 0 < P) (hC : 0 ≤ C) {F : Δ → ℝ → (Fin r → ℝ) → ℝ} (hF : ∀ δ, ω δ ≠ 0 → Smo (F δ) C) (hQ₁ : 0 ≤ Q₁)
    {a : ℕ} (h2 : a + 2 ≤ r) (hm : Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') a 0 0 : ℝ) ^ 16) ≤ Q₁ * S ^ 16) :
    |Ew M M' ω fun δ π π' => P * F δ (Ta w a (J K B L e (tw (G δ) π π') a) δ π π' / P) (xr hr K e (d δ) (d' δ) π π') -
        P * F δ (Ta w a 0 δ π π' / P) (xr hr K e (d δ) (d' δ) π π')| ≤
      (2 * kr r A s R) * C * (2 * Law.W r Q S * (4 * ct Q₁ * S)) := by
  classical
  have z := w.size
  have W0 : 0 ≤ Law.W r Q S := by unfold Law.W; have := w.hS; positivity
  have S0 : 0 ≤ S := by have := w.hS; linarith
  have k0 : 0 ≤ 2 * kr r A s R := mul_nonneg zero_le_two (kr_nonneg l0.s0)
  have c0 := (ct_pos Q₁).le
  rcases Nat.eq_zero_or_pos a with rfl | h1
  · simp only [J_zero, sub_self]
    have : Ew M M' ω (fun _ _ _ => (0 : ℝ)) = 0 := by unfold Ew; simp
    rw [this, abs_zero]; positivity
  set X : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → Fin r → ℝ := fun δ π π' => xr hr K e (d δ) (d' δ) π π' with hX
  set H : Δ → ℤ → (Fin r → ℝ) → ℝ := fun δ l x => P * (F δ (l / P) x - F δ (((l - 1 : ℤ) : ℝ) / P) x) with hH
  have aB : (0 : ℤ) ≤ a * B := by positivity
  have aL : (0 : ℤ) ≤ a * L := by positivity
  have tel : ∀ δ π π', P * F δ (Ta w a (J K B L e (tw (G δ) π π') a) δ π π' / P) (X δ π π') - P * F δ (Ta w a 0 δ π π' / P) (X δ π π') =
      ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), ∑ l ∈ Ioc (-(B : ℤ)) L,
        ind j (J K B L e (tw (G δ) π π') a) * (ind l (Ta w a j δ π π') - ind l (Ta w a (j - 1) δ π π')) * H δ l (X δ π π') := fun δ π π' => by
    have h3 := J_ge (K := K) (B := B) (L := L) (e := e) (G := tw (G δ) π π') a
    have h4 := J_le (K := K) (B := B) (L := L) (e := e) (G := tw (G δ) π π') a
    have := telescope (fun j => P * F δ (Ta w a j δ π π' / P) (X δ π π')) (A := -((a * B : ℕ) : ℤ)) (A' := (a * L : ℕ))
      (J := J K B L e (tw (G δ) π π') a) (by push_cast; exact h3) (by push_cast; exact h4) (by push_cast; omega) (by push_cast; omega)
    rw [this]
    refine sum_congr rfl fun j _ => ?_
    have t := fun j' => ind_tele (fun l : ℤ => P * F δ (l / P) (X δ π π')) (Ta_ge w a j' δ π π') (Ta_le w a j' δ π π')
    rw [t j, t (j - 1), add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [hH, ind]; ring
  rw [Ew_congr tel, Ew_sum]
  simp only [Ew_sum]
  set x : ℤ → ℝ := fun j => √(Ew M M' ω fun δ π π' => ind j (J K B L e (tw (G δ) π π') a) ^ 2) with hx
  set y : ℤ → ℤ → ℝ := fun j l => √√(Ew M M' ω fun δ π π' => ind l (Ta w a j δ π π') ^ 4) with hy
  calc _ ≤ ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), ∑ l ∈ Ioc (-(B : ℤ)) L, (2 * kr r A s R) * C * (x j * y j l) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_))
        rw [mem_Ioc] at hj hl; push_cast at hj
        exact sel_term w l0 hr hbig hbal hC (H := fun δ => H δ l) (fun δ hδ => (hF δ hδ).step hP l) h1 h2 (by omega) (by omega) hl.1 hl.2
    _ = (2 * kr r A s R) * C * ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), x j * ∑ l ∈ Ioc (-(B : ℤ)) L, y j l := by simp only [mul_sum]
    _ ≤ (2 * kr r A s R) * C * ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), x j * (4 * ct Q₁ * S) := by
        gcongr with j hj
        rw [mem_Ioc] at hj; push_cast at hj
        refine (sum_ind w.nonneg w.mass w.hS hQ₁ (Ta w a j) ?_ B L).1
        have := w.move (by omega) (room_a w h2 (j := j) (by omega) (by omega)) fun t => (t : ℝ) ^ 16
        exact this.trans_le hm
    _ ≤ _ := by rw [← sum_mul]; gcongr; exact w.sum_J h1 (by omega)

end Last.Comp
