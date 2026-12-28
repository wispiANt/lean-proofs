module

public import FixedProof.Packets.Dev

@[expose] public section

/-!
# A cutoff is close to the score of its row

For every outcome `η T - V` is at most `ϑ` plus terms whose second moment is `O(τ)`.
-/

open Finset LastTools
open scoped Fin.NatCast Fin.CommRing

namespace Packets

/-- one cutoff of a decreasing condition that agrees with the sign of a score close to `V - η u` -/
lemma cnt_dev {B L : ℕ} {ψ : ℤ → Prop} [DecidablePred ψ] (hψ : ∀ u u', u ≤ u' → ψ u' → ψ u) (hL : 0 < L) (hB : L ≤ B)
    {η ϑ V m R : ℝ} (hη : 0 < η) (hR : η * L = R) {σ : ℤ → ℝ} (h1 : ∀ u, ψ u → -ϑ ≤ σ u) (h2 : ∀ u, ¬ψ u → σ u ≤ ϑ) (hϑ : 0 ≤ ϑ)
    (hm0 : |σ (cnt B L ψ) - (V - η * cnt B L ψ)| ≤ m)
    (hm1 : |σ (cnt B L ψ + 1) - (V - η * (cnt B L ψ + 1))| ≤ m) :
    |η * cnt B L ψ - V| ≤ ϑ + η + m + |V| ^ 5 / R ^ 4 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hR0 : 0 < R := by rw [← hR]; positivity
  have hB' : R ≤ η * B := by rw [← hR]; gcongr
  have hm : 0 ≤ m := (abs_nonneg _).trans hm0
  have far : R ≤ |V| → |V| ≤ |V| ^ 5 / R ^ 4 := fun h => by
    rw [le_div_iff₀ (by positivity), show |V| ^ 5 = |V| * |V| ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le h 4) (abs_nonneg _)
  have pos : 0 ≤ |V| ^ 5 / R ^ 4 := by positivity
  set T := cnt B L ψ with hT
  have g1 : -(B : ℤ) ≤ T := cnt_ge
  have g2 : T ≤ L := cnt_le
  have a0 := abs_le.1 hm0; have a1 := abs_le.1 hm1
  have up : -(B : ℤ) < T → η * T - V ≤ ϑ + m := fun h => by
    have := h1 T ((cnt_iff hψ h g2).2 le_rfl); linarith
  have dn : T < L → V - η * T ≤ ϑ + η + m := fun h => by
    have := h2 (T + 1) fun hc => by
      have h3 : T + 1 ≤ T := (cnt_iff (B := B) (L := L) hψ (by omega) (by omega)).1 hc
      omega
    linarith
  rw [abs_le]
  constructor
  · rcases g2.lt_or_eq with h | h
    · linarith [dn h]
    · by_cases hV : R ≤ V
      · have h3 := far (hV.trans (le_abs_self _))
        have : (T : ℝ) = L := by exact_mod_cast h
        rw [this, hR]; linarith [le_abs_self V]
      · have : (T : ℝ) = L := by exact_mod_cast h
        rw [this, hR]; push Not at hV; linarith
  · rcases g1.lt_or_eq with h | h
    · linarith [up h]
    · have e : (T : ℝ) = -B := by have : ((-(B : ℤ) : ℤ) : ℝ) = (T : ℝ) := by exact_mod_cast h
                                  rw [← this]; push_cast; ring
      rw [e]
      by_cases hV : V ≤ -R
      · have h3 := far ((by linarith : R ≤ -V).trans (neg_le_abs V))
        have : 0 ≤ η * B := by positivity
        linarith [neg_le_abs V]
      · push Not at hV; linarith

namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ}

/-- cubic weight of a time -/
noncomputable def cub (X : World r) (x : ℤ) : ℝ := (1 + X.η * |(x : ℝ)|) ^ 3

lemma cub_ge (x : ℤ) : 1 ≤ X.cub x := one_le_pow₀ (by have := X.η_pos; have : 0 ≤ X.η * |(x : ℝ)| := by positivity
                                                      linarith)

/-- bound of the deviations at two times -/
noncomputable def md (X : World r) (Q : X.Ω → ℝ) (x y : ℤ) (ω : X.Ω) : ℝ := 2 * √√((X.cub x + 8 * X.cub y) * Q ω)

/-- the property of `dev` -/
def IsDev (X : World r) (Q : X.Ω → ℝ) : Prop := (∀ ω, 0 ≤ Q ω) ∧ X.E Q ≤ cQ r * X.τ ^ 2 ∧
    ∀ ω e, ∀ x : ℤ, |x| ≤ X.N → (X.F e x ω - X.η * x) ^ 4 ≤ (1 + X.η * |(x : ℝ)|) ^ 3 * Q ω

lemma IsDev.le {Q : X.Ω → ℝ} (hQ : X.IsDev Q) {ω : X.Ω} {e : Fin r} {x : ℤ} (hx : |x| ≤ X.N) {q : ℝ} (hq : X.cub x ≤ q) :
    |X.F e x ω - X.η * x| ≤ √√(q * Q ω) := by
  have h := (hQ.2.2 ω e x hx).trans (mul_le_mul_of_nonneg_right hq (hQ.1 ω))
  refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs, ← pow_mul]; exact h

lemma cub_succ (y y' : ℤ) (h : |y' - y| ≤ 1) : X.cub y' ≤ 8 * X.cub y := by
  have h0 := X.η_pos; have h1 := X.η_le_one
  have h2 : |(y' : ℝ)| ≤ |(y : ℝ)| + 1 := by
    have : |((y' - y : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    push_cast at this
    have := abs_add_le (y : ℝ) (y' - y); rw [add_sub_cancel] at this; linarith
  unfold cub
  calc (1 + X.η * |(y' : ℝ)|) ^ 3 ≤ (2 * (1 + X.η * |(y : ℝ)|)) ^ 3 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        have : X.η * |(y' : ℝ)| ≤ X.η * (|(y : ℝ)| + 1) := by gcongr
        have : 0 ≤ X.η * |(y : ℝ)| := by positivity
        linarith
    _ = _ := by ring

lemma F_zero (e : Fin r) (ω : X.Ω) : X.F e 0 ω = 0 := by simp [F, jump]

/-- a cutoff from any start -/
lemma T_dev {D : Finset (X.ι → Fin r)} (h : X.Test ϑ D) {Q : X.Ω → ℝ} (hQ : X.IsDev Q) (j : Fin r) {x : ℤ} {ω : X.Ω}
    (hω : X.Good ω) (hx : |x| + X.B + 1 ≤ X.N) :
    |X.η * X.T D j x ω - X.V0 j ω| ≤ ϑ + X.η + X.md Q x (x + X.T D j x ω) ω + |X.V0 j ω| ^ 5 / X.R ^ 4 := by
  have hψ : ∀ u u', u ≤ u' → X.Y j x (x + u') ω ∈ D → X.Y j x (x + u) ω ∈ D :=
    fun _ _ hu => h.mono _ _ fun p => rd_right X.η_pos X.r2 (hω p) j x (by omega)
  have g1 := cnt_ge (B := X.B) (L := X.L) (ψ := fun u => X.Y j x (x + u) ω ∈ D)
  have g2 := cnt_le (B := X.B) (L := X.L) (ψ := fun u => X.Y j x (x + u) ω ∈ D)
  have hBL := X.B_ge
  have dv : ∀ u : ℤ, |u| ≤ X.B + 1 → X.cub (x + u) ≤ 8 * X.cub (x + X.T D j x ω) →
      |X.V (X.Y j x (x + u) ω) - (X.V0 j ω - X.η * u)| ≤ X.md Q x (x + X.T D j x ω) ω := by
    intro u hu hc
    have c1 := cub_ge (X := X) x; have c2 := cub_ge (X := X) (x + X.T D j x ω)
    have a1 := hQ.le (ω := ω) (e := j - 1) (x := x) (by omega) (q := X.cub x + 8 * X.cub (x + X.T D j x ω)) (by linarith)
    have a2 := hQ.le (ω := ω) (e := j) (x := x + u) ((abs_add_le _ _).trans (by omega))
      (q := X.cub x + 8 * X.cub (x + X.T D j x ω)) (by linarith)
    rw [X.V_Y]
    have e : X.V0 j ω + X.F (j - 1) x ω - X.F j (x + u) ω - (X.V0 j ω - X.η * u) =
        (X.F (j - 1) x ω - X.η * x) - (X.F j (x + u) ω - X.η * (x + u : ℤ)) := by push_cast; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    unfold md; linarith
  refine cnt_dev hψ X.L_pos X.B_ge X.η_pos X.ηL (σ := fun u => X.V (X.Y j x (x + u) ω)) (fun u hu => h.acc _ hu)
    (fun u hu => h.rej _ hu) h.h0 (dv _ ?_ ?_) ?_
  · rw [abs_le]; omega
  · have := cub_ge (X := X) (x + X.T D j x ω); unfold T at this ⊢; linarith
  · have := dv (X.T D j x ω + 1) (by unfold T; rw [abs_le]; omega) (cub_succ _ _ (by ring_nf; simp))
    push_cast at this; exact this

/-- the backward cutoff -/
lemma J_dev {D : Finset (X.ι → Fin r)} (h : X.Test ϑ D) {Q : X.Ω → ℝ} (hQ : X.IsDev Q) (j : Fin r) {ω : X.Ω}
    (hω : X.Good ω) : |X.η * X.J D j ω + X.V0 j ω| ≤ ϑ + X.η + X.md Q 0 (X.J D j ω) ω + |X.V0 j ω| ^ 5 / X.R ^ 4 := by
  have hψ : ∀ u u', u ≤ u' → X.Y j (-u') 0 ω ∈ D → X.Y j (-u) 0 ω ∈ D :=
    fun _ _ hu => h.mono _ _ fun p => rd_left X.η_pos X.r2 (hω p) j (by omega) 0
  have g1 := cnt_ge (B := X.B) (L := X.L) (ψ := fun u => X.Y j (-u) 0 ω ∈ D)
  have g2 := cnt_le (B := X.B) (L := X.L) (ψ := fun u => X.Y j (-u) 0 ω ∈ D)
  have hBL := X.B_ge; have hBN := M_le (X := X) (k := 1) (by have := X.hr; omega)
  have hL1 := X.L_pos
  have dv : ∀ u : ℤ, |u| ≤ X.B + 1 → X.cub (-u) ≤ 8 * X.cub (X.J D j ω) →
      |X.V (X.Y j (-u) 0 ω) - (X.V0 j ω - X.η * u)| ≤ X.md Q 0 (X.J D j ω) ω := by
    intro u hu hc
    have c1 := cub_ge (X := X) 0; have c2 := cub_ge (X := X) (X.J D j ω)
    have a1 := hQ.le (ω := ω) (e := j - 1) (x := -u) (by rw [abs_neg]; omega) (q := X.cub 0 + 8 * X.cub (X.J D j ω)) (by linarith)
    rw [X.V_Y, F_zero]
    have e : X.V0 j ω + X.F (j - 1) (-u) ω - 0 - (X.V0 j ω - X.η * u) = X.F (j - 1) (-u) ω - X.η * (-u : ℤ) := by push_cast; ring
    rw [e]
    unfold md; linarith [Real.sqrt_nonneg √((X.cub 0 + 8 * X.cub (X.J D j ω)) * Q ω)]
  have key := cnt_dev hψ X.L_pos X.B_ge X.η_pos X.ηL (V := X.V0 j ω) (σ := fun u => X.V (X.Y j (-u) 0 ω)) (fun u hu => h.acc _ hu)
    (fun u hu => h.rej _ hu) h.h0 (dv _ (by rw [abs_le]; omega) ?_) ?_
  · have e : X.η * X.J D j ω + X.V0 j ω = -(X.η * (cnt X.B X.L fun u => X.Y j (-u) 0 ω ∈ D) - X.V0 j ω) := by
      unfold J; push_cast; ring
    rw [e, abs_neg]; exact key
  · have := cub_ge (X := X) (X.J D j ω); unfold J at this ⊢; linarith
  · have := dv (-X.J D j ω + 1) (by unfold J; rw [neg_neg, abs_le]; omega) (cub_succ _ _ (by ring_nf; simp))
    unfold J at this ⊢; rw [neg_neg] at this; push_cast at this; exact this

/-! ### moments -/

/-- cubic moment from tails -/
lemma mom3 {H : X.Ω → ℤ} {M : ℕ} (hH : ∀ ω, |H ω| ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℤ, |s| ≤ M → X.E (fun ω => (ind (s ≤ H ω) - ind (s ≤ 0)) ^ 2) ≤ c * w (X.η * s) ^ 8) :
    X.E (fun ω => X.cub (H ω)) ≤ 1 + 400 * c := by
  have hη := X.η_pos; have hη1 := X.η_le_one
  have e : ∀ ω, X.cub (H ω) = 1 + ∑ s ∈ Ioc (-(M : ℤ)) M, (ind (s ≤ H ω) - ind (s ≤ 0)) * (X.cub s - X.cub (s - 1)) := by
    intro ω
    have hb := abs_le.1 (hH ω)
    rw [tel (fun s => X.cub s) hb.1 hb.2 (by omega) (by omega)]; simp [cub]
  have b : ∀ s : ℤ, |X.cub s - X.cub (s - 1)| * w (X.η * s) ≤ 39 * X.η := by
    intro s
    set p := X.η * |(s : ℝ)| with hp
    set q := X.η * |((s - 1 : ℤ) : ℝ)| with hq
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ q := by positivity
    have h1 : |p - q| ≤ X.η := by
      rw [hp, hq, ← mul_sub, abs_mul, abs_of_pos hη]
      have := abs_abs_sub_abs_le_abs_sub (s : ℝ) ((s - 1 : ℤ) : ℝ)
      push_cast at this ⊢
      rw [show (s : ℝ) - (s - 1) = 1 by ring, abs_one] at this
      nlinarith
    have h2 : q ≤ p + 1 := by linarith [(abs_le.1 h1).1]
    have h3 : X.cub s - X.cub (s - 1) = (p - q) * ((1 + p) ^ 2 + (1 + p) * (1 + q) + (1 + q) ^ 2) := by
      unfold cub; rw [← hp, ← hq]; ring
    have h4 : (1 + p) ^ 2 + (1 + p) * (1 + q) + (1 + q) ^ 2 ≤ 3 * (2 + p) ^ 2 := by nlinarith
    have h5 : (2 + p) ^ 2 * w (X.η * s) ≤ 8 := by
      unfold w; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), show (X.η * (s : ℝ)) ^ 2 = p ^ 2 by rw [hp, mul_pow, mul_pow, sq_abs]]
      nlinarith [sq_nonneg (p - 1), sq_nonneg (p - 2)]
    have hw := w_pos (X.η * s)
    rw [h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + p) ^ 2 + (1 + p) * (1 + q) + (1 + q) ^ 2)]
    calc _ ≤ X.η * (3 * (2 + p) ^ 2) * w (X.η * s) := by gcongr
      _ = 3 * X.η * ((2 + p) ^ 2 * w (X.η * s)) := by ring
      _ ≤ 3 * X.η * 8 := by gcongr
      _ ≤ 39 * X.η := by linarith
  simp only [e]
  rw [X.E_add, X.E_const, X.E_sum]
  gcongr
  have b2 : ∀ s ∈ Ioc (-(M : ℤ)) M, X.E (fun ω => (ind (s ≤ H ω) - ind (s ≤ 0)) * (X.cub s - X.cub (s - 1))) ≤
      39 * c * (X.η * w (X.η * s)) := by
    intro s hs
    rw [mem_Ioc] at hs
    have hw := w_pos (X.η * s)
    have h1 := h s (abs_le.2 ⟨by omega, by omega⟩)
    have h2 : ∀ ω, (ind (s ≤ H ω) - ind (s ≤ 0)) * (X.cub s - X.cub (s - 1)) ≤
        |X.cub s - X.cub (s - 1)| * (ind (s ≤ H ω) - ind (s ≤ 0)) ^ 2 := by
      intro ω
      have := le_abs_self (X.cub s - X.cub (s - 1)); have := neg_le_abs (X.cub s - X.cub (s - 1))
      unfold ind; split_ifs <;> norm_num <;> linarith
    refine (X.E_mono fun ω _ => h2 ω).trans ?_
    rw [X.E_mul]
    calc _ ≤ |X.cub s - X.cub (s - 1)| * (c * w (X.η * s) ^ 8) := by gcongr
      _ = (|X.cub s - X.cub (s - 1)| * w (X.η * s)) * (c * w (X.η * s) * w (X.η * s) ^ 6) := by ring
      _ ≤ (39 * X.η) * (c * w (X.η * s) * 1) := by
          exact mul_le_mul (b s) (mul_le_mul_of_nonneg_left (pow_le_one₀ hw.le (w_le_one _)) (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum b2).trans ?_
  rw [← mul_sum]
  calc _ ≤ 39 * c * 5 := by have := sum_w hη hη1 (Ioc (-(M : ℤ)) M); gcongr
    _ ≤ _ := by linarith

/-- tenth moment of the scores -/
lemma mom10 (j : Fin r) : X.E (fun ω => X.V0 j ω ^ 10) ≤ 2 * Nat.factorial 10 * Real.exp 2 := by
  have h0 : (1 : ℝ) * (r * X.τ) ≤ 1 := by
    have := X.ητ_le (s := 1) (by rw [abs_one, X.ηN]; have := X.R_ge; have := X.r3; nlinarith)
    rw [abs_one] at this; linarith
  have h1 := X.mgf j (x := 0) (y := 0) (by simp) (by simp) (l := 1) (by rwa [abs_one])
  have h2 := X.mgf j (x := 0) (y := 0) (by simp) (by simp) (l := -1) (by rwa [abs_neg, abs_one])
  norm_num only [sub_self, mul_zero, Int.cast_zero, zero_add, one_pow, neg_mul, one_mul, mul_one, neg_neg, neg_zero, sub_zero] at h1 h2
  have p : ∀ z : ℝ, z ^ 10 ≤ Nat.factorial 10 * (Real.exp z + Real.exp (-z)) := fun z => by
    have a1 := Real.pow_div_factorial_le_exp |z| (abs_nonneg _) 10
    rw [div_le_iff₀ (by positivity)] at a1
    have a2 : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
      rcases abs_cases z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · linarith [Real.exp_pos (-z)]
      · linarith [Real.exp_pos z]
    have a3 : |z| ^ 10 = z ^ 10 := by rw [show |z| ^ 10 = (|z| ^ 2) ^ 5 by ring, sq_abs]; ring
    rw [← a3]
    calc _ ≤ _ := a1
      _ ≤ (Real.exp z + Real.exp (-z)) * Nat.factorial 10 := by gcongr
      _ = _ := by ring
  refine (X.E_mono fun ω _ => p _).trans ?_
  rw [X.E_mul, X.E_add]
  have h3 : X.E (fun ω => Real.exp (X.V0 j ω)) ≤ Real.exp 2 := h1
  have h4 : X.E (fun ω => Real.exp (-X.V0 j ω)) ≤ Real.exp 2 := h2
  have : (0 : ℝ) < Nat.factorial 10 := by positivity
  nlinarith

lemma md_sq {Q : X.Ω → ℝ} (hQ : X.IsDev Q) {x y : X.Ω → ℤ} {c : ℝ} (hc : 0 ≤ c) (hx : X.E (fun ω => X.cub (x ω)) ≤ c)
    (hy : X.E (fun ω => X.cub (y ω)) ≤ c) : X.E (fun ω => X.md Q (x ω) (y ω) ω ^ 2) ≤ 4 * √(9 * c * cQ r) * X.τ := by
  have pos : ∀ ω, 0 ≤ X.cub (x ω) + 8 * X.cub (y ω) := fun ω => by
    have := cub_ge (X := X) (x ω); have := cub_ge (X := X) (y ω); linarith
  have e : ∀ ω, X.md Q (x ω) (y ω) ω ^ 2 = 4 * (√(X.cub (x ω) + 8 * X.cub (y ω)) * √(Q ω)) := fun ω => by
    unfold md; rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul (pos ω)]; norm_num
  simp only [e]
  rw [X.E_mul, mul_assoc]
  gcongr
  refine (X.E_cs _ _).trans ?_
  have e1 : X.E (fun ω => √(X.cub (x ω) + 8 * X.cub (y ω)) ^ 2) ≤ 9 * c := by
    simp only [Real.sq_sqrt (pos _)]; rw [X.E_add, X.E_mul]; linarith
  have e2 : X.E (fun ω => √(Q ω) ^ 2) ≤ cQ r * X.τ ^ 2 := by
    simp only [Real.sq_sqrt (hQ.1 _)]; exact hQ.2.1
  have hτ := X.τ_pos
  calc _ ≤ √(9 * c) * √(cQ r * X.τ ^ 2) := by gcongr
    _ = _ := by rw [← Real.sqrt_mul (by positivity), ← mul_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hτ.le]

end World
end Packets
