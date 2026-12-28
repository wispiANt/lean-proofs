module

public import FixedProof.Scores.ExD

@[expose] public section

/-! # Two chains that differ by an exchange of positions outside the clip -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {κ e B L : ℤ}
variable {g : Equiv.Perm (Fin U.card)} {g' : Equiv.Perm (Fin V.card)} {A : Finset (Fin U.card)} {A' : Finset (Fin V.card)}
variable {H : Finset α → Finset α → ℝ} {A₄ a s : ℝ} {f : ℤ → Finset α → Finset α → Prop}

theorem Fre.symm (h : Fre U V κ e B g g' A A') : Fre U V κ e B g.symm g'.symm A A' := by
  have k : ∀ {ι : Type _} (g : Equiv.Perm ι) (i : ι), g i = i → g.symm i = i := fun g i h => by rw [Equiv.symm_apply_eq, h]
  exact ⟨h.B0, h.k0, h.k1, h.e0, h.e1, fun i a b => k _ _ (h.cI i a b), fun i a b => k _ _ (h.cO i a b), fun i hi => ⟨(h.hA i hi).1, k _ _ (h.hA i hi).2⟩,
    fun i hi => ⟨(h.hA' i hi).1, k _ _ (h.hA' i hi).2⟩, h.nA, h.nA'⟩

theorem swap_comm {ι : Type*} [DecidableEq ι] (g : Equiv.Perm ι) {a b : ι} (ha : g a = a) (hb : g b = b) : g.trans (Equiv.swap a b) = (Equiv.swap a b).trans g := by
  ext i
  simp only [Equiv.trans_apply, Equiv.swap_apply_def]
  by_cases h1 : i = a
  · subst h1; simp [ha, hb]
  · by_cases h2 : i = b
    · subst h2; rw [hb]; simp [h1, ha]
    · have h3 : g i ≠ a := fun h => h1 (g.injective (h.trans ha.symm))
      have h4 : g i ≠ b := fun h => h2 (g.injective (h.trans hb.symm))
      simp [h1, h2, h3, h4]

/-- the drift of `H` along the chain and along the moved chain -/
theorem Ste.free2 (h : Ste U V κ e B H A₄ a s) (f : Fre U V κ e B g g' A A') {j : ℤ} (h1 : -B < j) (h2 : j ≤ B) {φ : Od U → Od V → ℝ} (hφ : Sees κ e j g g' φ) :
    |E2 U V fun w w' => φ w w' * dd κ e H j w w'| ≤ n2 U V φ * rfr a s A.card A'.card ∧
      |E2 U V fun w w' => φ w w' * dd κ e H j (g.trans w) (g'.trans w')| ≤ n2 U V φ * rfr a s A.card A'.card := by
  obtain ⟨x₀, y₀, vx, vy, gx, gy, hx, hy, e1, e2⟩ := step_pos f h1.le h2
  have := f.k0; have := f.k1; have := f.e0; have := f.e1; have := f.B0
  have d0 : ∀ (w : Od U) (w' : Od V), dE H (pI U κ j) (pO V e j) x₀ y₀ w w' = dd κ e H j w w' := fun w w' => by unfold dE dd atR; rw [e1, e2]
  have s1 : ∀ z ∈ A, ∀ w w', φ ((Equiv.swap x₀ z).trans w) w' = φ w w' := by
    intro z hz w w'
    obtain ⟨z1, z2⟩ := f.hA z hz
    have := hφ.swap (b := y₀) (y := y₀) (by linarith : (x₀ : ℤ) < κ + j) (by linarith : (z : ℤ) < κ + j) (by linarith) (by linarith) gx z2 gy gy w w'
    rwa [Equiv.swap_self, Equiv.refl_trans] at this
  have s2 : ∀ z ∈ A', ∀ w w', φ w ((Equiv.swap y₀ z).trans w') = φ w w' := by
    intro z hz w w'
    obtain ⟨z1, z2⟩ := f.hA' z hz
    have := hφ.swap (a := x₀) (x := x₀) (by linarith) (by linarith) (by linarith : e - j ≤ (y₀ : ℤ)) (by linarith : e - j ≤ (z : ℤ)) gx gx gy z2 w w'
    rwa [Equiv.swap_self, Equiv.refl_trans] at this
  constructor
  · have := h.free f h1 h2 hx hy s1 s2
    simp only [d0] at this; exact this
  · have k : ∀ {ι : Type} (g : Equiv.Perm ι) (i : ι), g i = i → g.symm i = i := fun g i h => by rw [Equiv.symm_apply_eq, h]
    have t := h.free f.symm h1 h2 hx hy (φ := fun w w' => φ (g.symm.trans w) (g'.symm.trans w')) (fun z hz w w' => ?_) fun z hz w w' => ?_
    · simp only [d0] at t
      rw [← E2_act g g'] at t
      have n : n2 U V (fun w w' => φ (g.symm.trans w) (g'.symm.trans w')) = n2 U V φ := by
        unfold n2; rw [← E2_act g.symm g'.symm fun w w' => φ w w' ^ 2]
      rw [n] at t
      have q : ∀ (w : Od U) (w' : Od V), φ (g.symm.trans (g.trans w)) (g'.symm.trans (g'.trans w')) = φ w w' := fun w w' => by
        rw [← Equiv.trans_assoc, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.symm_trans_self, Equiv.refl_trans, Equiv.refl_trans]
      simp only [q] at t
      exact t
    · show φ (g.symm.trans ((Equiv.swap x₀ z).trans w)) _ = _
      rw [← Equiv.trans_assoc, swap_comm g.symm (k _ _ gx) (k _ _ (f.hA z hz).2), Equiv.trans_assoc, s1 z hz]
    · show φ _ (g'.symm.trans ((Equiv.swap y₀ z).trans w')) = _
      rw [← Equiv.trans_assoc, swap_comm g'.symm (k _ _ gy) (k _ _ (f.hA' z hz).2), Equiv.trans_assoc, s2 z hz]

/-- `H(πX_j) - H(X_j)` -/
noncomputable def GG (κ e : ℤ) (g : Equiv.Perm (Fin U.card)) (g' : Equiv.Perm (Fin V.card)) (H : Finset α → Finset α → ℝ) (j : ℤ) (w : Od U) (w' : Od V) : ℝ :=
  atR κ e j H (g.trans w) (g'.trans w') - atR κ e j H w w'

theorem sees_GG (j : ℤ) : Sees (U := U) (V := V) κ e j g g' (GG κ e g g' H j) := fun s s' q w w' => by
  have h1 := sees_row' (g := g) (g' := g') (le_refl j) H s s' q w w'
  have h2 := sees_row (g := g) (g' := g') (le_refl j) H s s' q w w'
  simp only at h1
  unfold GG; rw [h1, h2]

theorem Ste.GG_step (h : Ste U V κ e B H A₄ a s) (f : Fre U V κ e B g g' A A') {j : ℤ} (h1 : -B < j) (h2 : j ≤ B) {ω : Od U → Od V → ℝ} (hω : Sees κ e j g g' ω)
    (ω0 : ∀ w w', 0 ≤ ω w w') (ω1 : ∀ w w', ω w w' ≤ 1) :
    E2 U V (fun w w' => ω w w' * (GG κ e g g' H j w w' ^ 2 - GG κ e g g' H (j - 1) w w' ^ 2)) ≤ 4 * rfr a s A.card A'.card * n2 U V (GG κ e g g' H j) := by
  set φ : Od U → Od V → ℝ := fun w w' => ω w w' * GG κ e g g' H j w w' with hφ
  have nφ : n2 U V φ ≤ n2 U V (GG κ e g g' H j) := n2_mono fun w w' => by
    rw [hφ]; simp only [abs_mul, abs_of_nonneg (ω0 w w')]
    exact mul_le_of_le_one_left (abs_nonneg _) (ω1 w w')
  obtain ⟨b1, b2⟩ := h.free2 f h1 h2 (hω.mul (sees_GG (H := H) j))
  have ρ0 : 0 ≤ rfr a s A.card A'.card := Real.sqrt_nonneg _
  have c1 := (abs_le.1 (b1.trans (mul_le_mul_of_nonneg_right nφ ρ0))).1
  have c2 := (abs_le.1 (b2.trans (mul_le_mul_of_nonneg_right nφ ρ0))).2
  have up : E2 U V (fun w w' => ω w w' * (GG κ e g g' H j w w' ^ 2 - GG κ e g g' H (j - 1) w w' ^ 2)) ≤
      E2 U V fun w w' => 2 * (φ w w' * dd κ e H j (g.trans w) (g'.trans w')) - 2 * (φ w w' * dd κ e H j w w') := by
    refine E2_mono fun w w' => ?_
    have := mul_nonneg (ω0 w w') (sq_nonneg (GG κ e g g' H j w w' - GG κ e g g' H (j - 1) w w'))
    have e1 : dd κ e H j (g.trans w) (g'.trans w') - dd κ e H j w w' = GG κ e g g' H j w w' - GG κ e g g' H (j - 1) w w' := by unfold dd GG; ring
    have e2 : 2 * (φ w w' * dd κ e H j (g.trans w) (g'.trans w')) - 2 * (φ w w' * dd κ e H j w w') =
        2 * φ w w' * (GG κ e g g' H j w w' - GG κ e g g' H (j - 1) w w') := by rw [← e1]; ring
    rw [e2]; simp only [hφ]; nlinarith
  rw [E2_sub, E2_mul, E2_mul] at up
  linarith

/-- the norm of `H(πX_j) - H(X_j)` at every rank of the clip and at the cutoff -/
theorem Ste.GG_bound (h : Ste U V κ e B H A₄ a s) (f : Fre U V κ e B g g' A A') :
    (∀ k : ℕ, (k : ℤ) ≤ 2 * B → n2 U V (GG κ e g g' H (-B + k)) ≤ n2 U V (GG κ e g g' H (-B)) + 4 * rfr a s A.card A'.card * k) ∧
    ∀ T : Od U → Od V → ℤ, (∀ w w', -B ≤ T w w' ∧ T w w' ≤ B) → (∀ j, -B < j → j ≤ B → Sees κ e j g g' fun w w' => if j ≤ T w w' then 1 else 0) →
      n2 U V (fun w w' => GG κ e g g' H (T w w') w w') ≤ n2 U V (GG κ e g g' H (-B)) + 8 * B * rfr a s A.card A'.card := by
  have ρ0 : 0 ≤ rfr a s A.card A'.card := Real.sqrt_nonneg _
  set ρ := rfr a s A.card A'.card
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast f.B0
  have one : ∀ k : ℕ, (k : ℤ) ≤ 2 * B → n2 U V (GG κ e g g' H (-B + k)) ≤ n2 U V (GG κ e g g' H (-B)) + 4 * ρ * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk
      have i1 := ih (by linarith)
      have kk : (0 : ℤ) ≤ k := by positivity
      have t := h.GG_step f (j := -B + (k + 1 : ℕ)) (by push_cast; linarith) (by push_cast; linarith) (ω := fun _ _ => 1) (fun _ _ _ _ _ => rfl) (fun _ _ => by norm_num) fun _ _ => le_refl _
      have ej : -B + ((k + 1 : ℕ) : ℤ) - 1 = -B + k := by push_cast; ring
      rw [ej] at t
      simp only [one_mul] at t
      rw [E2_sub, ← n2_sq, ← n2_sq] at t
      have y0 := n2_nonneg (U := U) (V := V) (GG κ e g g' H (-B + (k + 1 : ℕ)))
      have z0 := n2_nonneg (U := U) (V := V) (GG κ e g g' H (-B + k))
      have : n2 U V (GG κ e g g' H (-B + (k + 1 : ℕ))) ≤ n2 U V (GG κ e g g' H (-B + k)) + 4 * ρ := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg z0 ρ0]
      push_cast at this ⊢
      linarith
  refine ⟨one, fun T hT sT => ?_⟩
  set x := n2 U V (GG κ e g g' H (-B)) with hx
  have x0 : 0 ≤ x := n2_nonneg _
  have tel : ∀ (w : Od U) (w' : Od V), GG κ e g g' H (T w w') w w' ^ 2 = GG κ e g g' H (-B) w w' ^ 2 +
      ∑ j ∈ Ioc (-B) B, (if j ≤ T w w' then (1 : ℝ) else 0) * (GG κ e g g' H j w w' ^ 2 - GG κ e g g' H (j - 1) w w' ^ 2) := fun w w' =>
    tele_max (fun j => GG κ e g g' H j w w' ^ 2) (hT w w').1 (hT w w').2
  have key : E2 U V (fun w w' => GG κ e g g' H (T w w') w w' ^ 2) ≤ (x + 8 * B * ρ) ^ 2 := by
    simp only [tel]
    rw [E2_add, E2_sum, ← n2_sq, ← hx]
    have b1 : ∀ j ∈ Ioc (-B) B, E2 U V (fun w w' => (if j ≤ T w w' then (1 : ℝ) else 0) * (GG κ e g g' H j w w' ^ 2 - GG κ e g g' H (j - 1) w w' ^ 2)) ≤
        4 * ρ * (x + 8 * B * ρ) := by
      intro j hj
      obtain ⟨j1, j2⟩ := mem_Ioc.1 hj
      refine (h.GG_step f j1 j2 (sT j j1 j2) (fun w w' => by split_ifs <;> norm_num) (fun w w' => by split_ifs <;> norm_num)).trans ?_
      have o := one (j + B).toNat (by omega)
      have e1 : -B + ((j + B).toNat : ℤ) = j := by omega
      rw [e1] at o
      have e2 : (((j + B).toNat : ℕ) : ℝ) ≤ 2 * B := by
        have : ((j + B).toNat : ℤ) ≤ 2 * B := by omega
        exact_mod_cast this
      refine mul_le_mul_of_nonneg_left (o.trans ?_) (by positivity)
      have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 4 * ρ)
      linarith
    have b2 := sum_le_sum b1
    have cB : (((Ioc (-B) B).card : ℕ) : ℝ) = 2 * B := by
      have : (((Ioc (-B) B).card : ℕ) : ℤ) = 2 * B := by rw [Int.card_Ioc]; have := f.B0; omega
      exact_mod_cast this
    rw [sum_const, nsmul_eq_mul, cB] at b2
    have : 0 ≤ B * ρ * x := by positivity
    nlinarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, key⟩

end Last
