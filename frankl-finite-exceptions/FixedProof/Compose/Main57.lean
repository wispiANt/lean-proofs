module

public import FixedProof.Compose.Comp
public import FixedProof.Compose.Bar

@[expose] public section

/-! Theorem 57′ for abstract finite data, with exceptional designations and one constant. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}
variable {Δ : Type*} [Fintype Δ]

theorem mom_of {N : ℕ} {d : Fin N → ℝ} (h : ∑ x, d x = 0) {A : ℝ} (hA : ∑ x, d x ^ 2 ≤ A ^ 2) : Mom d (2 * A) := fun Z => by
  have := Last.Sc.smean_four (U := (univ : Finset (Fin N))) (k := Z.card) (card_le_univ Z) h
  have e : (avg N 0 fun π => sc d (π • Z) ^ 4) = LastTools.smean (univ : Finset (Fin N)) Z.card fun X => (∑ x ∈ X, d x) ^ 4 := avg_smean Z fun X => (∑ x ∈ X, d x) ^ 4
  rw [e]
  refine this.trans ?_
  have h0 : 0 ≤ ∑ x, d x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : (∑ x, d x ^ 2) ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ h0 hA 2
  have : 0 ≤ A ^ 4 := by positivity
  nlinarith

/-- the error of the theorem, `ρ = S / P` -/
noncomputable def Rr (S h P : ℝ) : ℝ := S / P + (S / P) ^ 2 + (S / P) ^ 3 + h * S * (1 + S / P)

/-- the constant -/
noncomputable def cst (r : ℕ) (A : ℝ) : ℝ :=
  A * kl r A (2 * A) (1 / (4 * r ^ 2)) * (9 * A ^ 2 + 4 * ct A * (13 * A ^ 2)) +
    2 * (300 * (1 + 2 * A) * (4 * r ^ 2) ^ 5 * (1 + A) ^ 2 * A) * A * (2 * (8 * (1 + √(r * (r : ℝ) ^ 4 * √√A))) * (4 * ct A))

theorem er_le {A S h P : ℝ} (A1 : 1 ≤ A) (S1 : 1 ≤ S) (SP : S ≤ P) (h0 : 0 ≤ h) :
    er r A (2 * A) (P / √A) A P (A * (h + 1 / P ^ 2)) (A * (S / P) ^ 2) S (√√A) A ≤ cst r A * Rr S h P := by
  have A0 : 0 < A := by linarith
  have S0 : 0 < S := by linarith
  have P0 : 0 < P := by linarith
  set ρ := S / P with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one P0]; exact SP
  have Pρ : P * ρ = S := by rw [hρ]; field_simp
  have iP : 1 / P ≤ ρ := by rw [hρ]; gcongr
  have iP0 : 0 < 1 / P := by positivity
  have iP1 : 1 / P ≤ 1 := iP.trans ρ1
  have sA : √A ≤ A := Real.sqrt_le_iff.mpr ⟨A0.le, by nlinarith⟩
  have sA0 : 0 < √A := Real.sqrt_pos.mpr A0
  have hS0 : 0 ≤ h * S := by positivity
  have R2 : 2 / (P / √A) ^ 2 = 2 * A * (1 / P) * (1 / P) := by rw [div_pow, Real.sq_sqrt A0.le]; field_simp
  have R1 : 2 / (P / √A) = 2 * √A * (1 / P) := by field_simp
  have q : √(A * ρ ^ 2) + A * ρ ^ 2 ≤ A * (ρ + ρ ^ 2) := by
    rw [Real.sqrt_mul A0.le, Real.sqrt_sq ρ0.le]; nlinarith [mul_le_mul_of_nonneg_right sA ρ0.le]
  have q0 : 0 ≤ √(A * ρ ^ 2) + A * ρ ^ 2 := by positivity
  set g := gz (P / √A) (A * (h + 1 / P ^ 2)) (A * ρ ^ 2) with hg
  have g1 : g ≤ 3 * A * (1 / P + h) * (A * (ρ + ρ ^ 2)) := by
    rw [hg]; unfold gz
    rw [R1]
    refine mul_le_mul ?_ q q0 (by positivity)
    have : 1 / P ^ 2 ≤ 1 / P := by
      rw [show 1 / P ^ 2 = 1 / P * (1 / P) by field_simp]; nlinarith
    have : √A * (1 / P) ≤ A * (1 / P) := by gcongr
    nlinarith [mul_nonneg A0.le h0, mul_le_mul_of_nonneg_left ‹1 / P ^ 2 ≤ 1 / P› A0.le]
  have g0 : 0 ≤ g := by rw [hg]; unfold gz; positivity
  set Y := Rr S h P with hY
  have Y1 : Y = ρ + ρ ^ 2 + ρ ^ 3 + h * S * (1 + ρ) := rfl
  have Y0 : 0 ≤ Y := by rw [Y1]; positivity
  have y1 : ρ ≤ Y := by rw [Y1]; have : 0 ≤ ρ ^ 2 + ρ ^ 3 + h * S * (1 + ρ) := by positivity
                        linarith
  have y2 : ρ ^ 2 ≤ Y := by rw [Y1]; have : 0 ≤ ρ + ρ ^ 3 + h * S * (1 + ρ) := by positivity
                            linarith
  have AA : A ≤ A ^ 2 := by nlinarith
  have t1 : P * (2 / (P / √A) ^ 2) ≤ 2 * A ^ 2 * Y := by
    rw [R2]
    calc P * (2 * A * (1 / P) * (1 / P)) = 2 * A * (1 / P) := by field_simp
      _ ≤ 2 * A ^ 2 * Y := by gcongr; exact iP.trans y1
  have t2 : P * g ≤ 3 * A ^ 2 * Y := by
    calc P * g ≤ P * (3 * A * (1 / P + h) * (A * (ρ + ρ ^ 2))) := by gcongr
      _ = 3 * A ^ 2 * (P * (1 / P) * (ρ + ρ ^ 2) + h * (P * ρ) * (1 + ρ)) := by ring
      _ = 3 * A ^ 2 * (ρ + ρ ^ 2 + h * S * (1 + ρ)) := by rw [Pρ, mul_one_div_cancel P0.ne', one_mul]
      _ ≤ _ := by rw [Y1]; have : 0 ≤ ρ ^ 3 := by positivity
                  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t3 : 2 * S ^ 2 * (2 / (P / √A) ^ 2) ≤ 4 * A ^ 2 * Y := by
    rw [R2]
    calc 2 * S ^ 2 * (2 * A * (1 / P) * (1 / P)) = 4 * A * ρ ^ 2 := by rw [hρ]; field_simp; ring
      _ ≤ _ := by gcongr
  have t4 : S * g ≤ 9 * A ^ 2 * Y := by
    calc S * g = ρ * (P * g) := by rw [← Pρ]; ring
      _ ≤ 1 * (3 * A ^ 2 * Y) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg A) Y0]
  have k0 : 0 ≤ kl r A (2 * A) (1 / (4 * r ^ 2)) := by unfold kl; positivity
  have c0 := (ct_pos A).le
  unfold er cst
  rw [add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ A * kl r A (2 * A) (1 / (4 * r ^ 2)) * (2 * A ^ 2 * Y + 3 * A ^ 2 * Y + 4 * ct A * (4 * A ^ 2 * Y + 9 * A ^ 2 * Y)) := by
          rw [mul_add P]; gcongr
      _ ≤ _ := by
          rw [mul_assoc (A * kl r A (2 * A) (1 / (4 * r ^ 2)))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg (sq_nonneg A) Y0]
  · have e : kr r A (2 * A) (P / √A) = 300 * (1 + 2 * A) * (4 * r ^ 2) ^ 5 * (1 + A) ^ 2 * A * (1 / P) ^ 2 := by
      unfold kr; rw [div_pow, Real.sq_sqrt A0.le]; field_simp
    rw [e]; unfold Law.W
    calc _ = 2 * (300 * (1 + 2 * A) * (4 * r ^ 2) ^ 5 * (1 + A) ^ 2 * A) * A * (2 * (8 * (1 + √(r * (r : ℝ) ^ 4 * √√A))) * (4 * ct A)) * ρ ^ 2 := by rw [hρ]; field_simp
      _ ≤ _ := by gcongr

/-- the data of Theorem 57′. `K`, `e i` are the sizes of the rows inside and outside, `P = √m`, `S` the size of the cutoffs, `h` the shift,
`G δ` the acceptance for the designation `δ` of weight `ω δ`, `d`, `d'` the labels -/
structure Data57 (M M' r K B L : ℕ) (e : ℕ → ℕ) (ω : Δ → ℝ) (G : Δ → Acc M M') (d : Δ → Fin M → ℝ) (d' : Δ → Fin M' → ℝ) (S h P A ε : ℝ) : Prop where
  size : Sizes M M' r K B L e
  hS : 1 ≤ S
  hSP : S ≤ P
  hh : 0 ≤ h
  hM : P ^ 2 ≤ A * M
  hM' : P ^ 2 ≤ A * M'
  big : 32 * (r : ℝ) ^ 4 ≤ M
  small : A * (h + 1 / P ^ 2) ≤ 1 / (16 * r ^ 2)
  bal : ∀ i < r, |(e i : ℝ) - M' / r| + 1 ≤ A * (h + 1 / P ^ 2) * M'
  nonneg : ∀ δ, 0 ≤ ω δ
  mass : ∑ δ, ω δ ≤ 1
  rules : ∀ δ, Rules B L (G δ)
  exc : ∀ [DecidablePred fun δ => Feas K e (G δ) r 1 univ univ], ∑ δ ∈ univ.filter (fun δ => Feas K e (G δ) r 1 univ univ), ω δ ≤ ε
  mom : ∀ i < r, Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') i 0 0 : ℝ) ^ 16) ≤ A * S ^ 16
  c : ∀ δ, ∑ x, d δ x = 0
  c' : ∀ δ, ∑ x, d' δ x = 0
  b : ∀ δ x, |d δ x| ≤ A / P
  b' : ∀ δ x, |d' δ x| ≤ A / P
  q : ∀ δ, ∑ x, d δ x ^ 2 + ∑ x, d' δ x ^ 2 ≤ A * (S / P) ^ 2

theorem Smo.F_le {F : ℝ → (Fin r → ℝ) → ℝ} {C : ℝ} (h : Smo F C) (z : ℝ) : Bw 1 (F z) (C + C * |z|) := (h.bw z).down.down

/-- **Theorem 57′** for abstract finite data -/
theorem theorem57 {ω : Δ → ℝ} {G : Δ → Acc M M'} {d : Δ → Fin M → ℝ} {d' : Δ → Fin M' → ℝ} {S h P A ε : ℝ} (A1 : 1 ≤ A) (D : Data57 M M' r K B L e ω G d d' S h P A ε)
    {F : Δ → Fin r → ℝ → (Fin r → ℝ) → ℝ} (hF : ∀ δ i, Smo (F δ i) A)
    (hn : ∀ δ, ∀ x : Fin r → ℝ, ∑ i, x i = 0 → ∀ z : Fin r → ℝ, ∑ i, z i ≤ 0 → ∑ i, F δ i (z i) x ≤ 0) :
    ∑ i : Fin r, Ew M M' ω (fun δ π π' => P * barP i (∑ x, d δ x ^ 2 + ∑ x, d' δ x ^ 2) (F δ i (T0 r K B L e (G δ) i π π' / P)) (y0 r K e (d δ) (d' δ) i π π')) ≤
      (r * cst r A + r * A) * (Rr S h P + (P + B) * ε) := by
  classical
  have z := D.size
  have hr3 := z.hr
  have hr : 0 < r := by omega
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have A0 : 0 < A := by linarith
  have S1 := D.hS; have h0 := D.hh; have SP := D.hSP
  have P0 : 0 < P := by linarith
  have sA0 : 0 < √A := Real.sqrt_pos.mpr A0
  have sA1 : 1 ≤ √A := Real.one_le_sqrt.mpr A1
  have ρ1 : (S / P) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one P0).mpr SP)
  set e₀ := A * (h + 1 / P ^ 2) with he₀
  have e00 : 0 ≤ e₀ := by positivity
  set g : Δ → Prop := fun δ => ¬ Feas K e (G δ) r 1 univ univ with hg
  set ω₁ : Δ → ℝ := fun δ => if g δ then ω δ else 0 with hω₁
  have o0 : ∀ δ, 0 ≤ ω₁ δ := fun δ => by simp only [hω₁]; split; exacts [D.nonneg δ, le_rfl]
  have o1 : ∀ δ, ω₁ δ ≤ ω δ := fun δ => by simp only [hω₁]; split; exacts [le_rfl, D.nonneg δ]
  have o2 : ∀ δ, ω₁ δ ≠ 0 → g δ := fun δ h => by by_contra h'; exact h (ite_eq_right (not_not.mpr h'))
  have mass₁ : ∑ δ, ω₁ δ ≤ 1 := (sum_le_sum fun δ _ => o1 δ).trans D.mass
  have mom₁ : ∀ i < r, Ew M M' ω₁ (fun δ π π' => (Tc K B L e (tw (G δ) π π') i 0 0 : ℝ) ^ 16) ≤ A * S ^ 16 := fun i hi => by
    refine le_trans ?_ (D.mom i hi)
    unfold Ew
    exact sum_le_sum fun δ _ => mul_le_mul_of_nonneg_right (o1 δ) (avg_nonneg fun _ _ => avg_nonneg fun _ _ => Even.pow_nonneg (by decide) _)
  have w : Law M M' r K B L e ω₁ G S (√√A) :=
    ⟨z, o0, mass₁, D.rules, o2, S1, Real.sqrt_nonneg _, fun i hi => four_of o0 mass₁ S1 A0.le (fun δ π π' => Tc K B L e (tw (G δ) π π') i 0 0) (mom₁ i hi)⟩
  have M0' : (0 : ℝ) < M' := by
    have := D.hM'; by_contra hh; push Not at hh
    nlinarith [mul_nonneg A0.le (sub_nonneg.mpr hh), sq_pos_of_pos P0]
  have qA : ∀ δ, ∑ x, d δ x ^ 2 + ∑ x, d' δ x ^ 2 ≤ A ^ 2 := fun δ => (D.q δ).trans (by nlinarith)
  have bA : A / P ≤ A / (P / √A) := div_le_div_of_nonneg_left A0.le (by positivity) (div_le_self P0.le sA1)
  have sqR : ∀ {n : ℝ}, P ^ 2 ≤ A * n → (P / √A) ^ 2 ≤ n := fun {n} hn => by rw [div_pow, Real.sq_sqrt A0.le, div_le_iff₀ A0]; linarith
  have l0 : Labs ω₁ d d' A (2 * A) (P / √A) (A * (S / P) ^ 2) fun δ => ∑ x, d δ x ^ 2 + ∑ x, d' δ x ^ 2 :=
    ⟨fun δ _ => ⟨by positivity, sqR D.hM, sqR D.hM', A0.le, by positivity, D.c δ, D.c' δ, fun x => (D.b δ x).trans bA, fun x => (D.b' δ x).trans bA,
      mom_of (D.c δ) (le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) (qA δ)),
      mom_of (D.c' δ) (le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) (qA δ)), rfl, qA δ⟩,
      fun δ _ => D.q δ, by positivity, A0.le, by positivity, by positivity⟩
  have hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i := fun i hi => by
    have h1 := D.bal i hi
    have h2 : e₀ * M' ≤ 1 / (16 * r ^ 2) * M' := mul_le_mul_of_nonneg_right D.small M0'.le
    have h3 : (1 : ℝ) / (16 * r ^ 2) * M' ≤ 1 / 2 * (M' / r) := by
      rw [show (1 : ℝ) / 2 * (M' / r) = 1 / (2 * r) * M' by field_simp]
      refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith)) M0'.le
    have h4 := (abs_le.mp (le_refl |(e i : ℝ) - M' / r|)).1
    have h5 : (M' : ℝ) / r ≤ 2 * e i := by linarith
    rw [div_le_iff₀ (by positivity)] at h5; linarith
  have h1 : 1 ≤ e₀ * M := by
    have : 1 / P ^ 2 * (A * M) ≥ 1 := by rw [ge_iff_le, one_div_mul_eq_div, one_le_div (by positivity)]; exact D.hM
    have : 0 ≤ A * h * M := by positivity
    rw [he₀]; nlinarith
  have main := comp_law w l0 hr D.big hbal h1 D.bal e00 D.small P0 A0.le A0.le mom₁ (F := F) (fun δ _ i => hF δ i) fun δ _ => hn δ
  -- the exceptional designations
  set Φ : Fin r → Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ := fun i δ π π' =>
    P * bar hr i (∑ x, d δ x ^ 2 + ∑ x, d' δ x ^ 2) (F δ i (T0 r K B L e (G δ) i π π' / P)) (y0 r K e (d δ) (d' δ) i π π') with hΦ
  have eΦ : ∀ i : Fin r, Ew M M' ω (fun δ π π' => P * barP i (∑ x, d δ x ^ 2 + ∑ x, d' δ x ^ 2) (F δ i (T0 r K B L e (G δ) i π π' / P)) (y0 r K e (d δ) (d' δ) i π π')) = Ew M M' ω (Φ i) := fun i =>
    Ew_congr fun δ π π' => by
      simp only [hΦ]
      rw [bar_eq i hr (by omega) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) ((hF δ i).F_le _)]
  have T0b : ∀ i δ π π', |(T0 r K B L e (G δ) i π π' : ℝ)| ≤ B := fun i δ π π' => by
    have hLB := z.LB
    have h1 : -(B : ℤ) ≤ T0 r K B L e (G δ) i π π' ∧ T0 r K B L e (G δ) i π π' ≤ L := by unfold T0; split <;> exact ⟨Tc_ge .., Tc_le ..⟩
    have h2 : |T0 r K B L e (G δ) i π π'| ≤ (B : ℤ) := abs_le.mpr ⟨h1.1, h1.2.trans (by exact_mod_cast hLB)⟩
    exact_mod_cast h2
  have Φb : ∀ i δ π π', Φ i δ π π' ≤ A * (P + B) := fun i δ π π' => by
    have h1 := bar_le (hr := hr) (i := i) (Q := ∑ x, d δ x ^ 2 + ∑ x, d' δ x ^ 2) ((hF δ i).F_le (T0 r K B L e (G δ) i π π' / P)) (y0 r K e (d δ) (d' δ) i π π')
    have h2 : |(T0 r K B L e (G δ) i π π' : ℝ) / P| ≤ B / P := by rw [abs_div, abs_of_pos P0]; gcongr; exact T0b i δ π π'
    simp only [hΦ]
    calc _ ≤ P * (A + A * (B / P)) := by gcongr; exact (le_abs_self _).trans (h1.trans (by gcongr))
      _ = _ := by field_simp
  have ex : ∑ δ, (ω δ - ω₁ δ) ≤ ε := by
    refine le_trans (le_of_eq ?_) D.exc
    rw [sum_filter]
    refine sum_congr rfl fun δ _ => ?_
    simp only [hω₁, hg]; split <;> simp_all
  have row : ∀ i, Ew M M' ω (Φ i) ≤ Ew M M' ω₁ (Φ i) + A * (P + B) * ε := fun i => by
    have : Ew M M' ω (Φ i) - Ew M M' ω₁ (Φ i) = ∑ δ, (ω δ - ω₁ δ) * Av (Φ i δ) := by
      rw [Ew_Av, Ew_Av, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    have h2 : ∑ δ, (ω δ - ω₁ δ) * Av (Φ i δ) ≤ ∑ δ, (ω δ - ω₁ δ) * (A * (P + B)) := sum_le_sum fun δ _ =>
      mul_le_mul_of_nonneg_left ((Av_mono fun π π' => Φb i δ π π').trans_eq (by unfold Av; simp)) (sub_nonneg.mpr (o1 δ))
    rw [← sum_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right ex (show 0 ≤ A * (P + B) by positivity)
    linarith
  simp only [eΦ]
  refine (sum_le_sum fun i _ => row i).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 := er_le (r := r) A1 S1 SP h0
  have ε0 : 0 ≤ ε := le_trans (sum_nonneg fun δ _ => D.nonneg δ) D.exc
  have R0 : 0 ≤ Rr S h P := by unfold Rr; positivity
  have c0 : 0 ≤ cst r A := by unfold cst kl; have := (ct_pos A).le; positivity
  have PB : 0 ≤ (P + B) * ε := by positivity
  have r0 : (0 : ℝ) < r := by linarith
  have e2 : r * er r A (2 * A) (P / √A) A P e₀ (A * (S / P) ^ 2) S (√√A) A ≤ r * (cst r A * Rr S h P) := by gcongr
  have p1 : 0 ≤ r * cst r A * ((P + B) * ε) := by positivity
  have p2 : 0 ≤ r * A * Rr S h P := by positivity
  linarith [main]

end Last.Comp
