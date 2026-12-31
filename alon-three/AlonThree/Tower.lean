module

public import AlonThree.RiseStep

@[expose] public section

/-! # Uniform induction for the filled blocks -/
namespace AlonThree
open Filter

structure Stage (c : ℝ) (v : ℕ) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  G : SimpleGraph V
  s : ℕ
  L : ℕ
  loss : ℕ
  A : Block V G s L loss
  wide : 32 ≤ Fintype.card V
  size : Fintype.card V ≤ 2^v
  reserve : 10^7*v^2 ≤ L
  pay : 4 * ScaleBounds.decoderCost (16*v) ≤ loss
  density : (c + 1 / 2^v) * Fintype.card V < (s : ℝ)

attribute [instance] Stage.fin Stage.dec

namespace Stage

theorem density_step {v w s a D : ℕ} {c : ℝ} (hv : 1 ≤ v) (hw : v < w)
    (hd : 0 < D) (hs : s ≤ a)
    (h : (c + 1 / 2^v) * a < (s : ℝ)) :
    (c + 1 / 2^w) * ((2^(16*v) * (D*a) : ℕ) : ℝ) <
      (((2^(16*v)-2^(8*v)) * (D*s) : ℕ) : ℝ) := by
  have sub : 2^(8*v) ≤ (2:ℕ)^(16*v) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub]
  push_cast
  have loss : (2:ℝ)^(8*v) ≤ 2^(16*v) / 2^(v+1) := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have gap : 1 / (2:ℝ)^w + 1 / 2^(v+1) ≤ 1 / 2^v := by
    have h' := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(v+1))
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw)
    refine (add_le_add h' le_rfl).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
  have step := mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℝ)^(16*v) * D)
  have bound := mul_le_mul_of_nonneg_right gap
    (by positivity : 0 ≤ (2:ℝ)^(16*v) * D * a)
  have omitted := mul_le_mul loss (show (s:ℝ) ≤ a by exact_mod_cast hs)
    (by positivity) (by positivity)
  have cost := mul_le_mul_of_nonneg_right omitted (by positivity : 0 ≤ (D:ℝ))
  simp only [div_eq_mul_inv] at *
  linarith only [step, bound, cost]

variable {v b C : ℕ} {c : ℝ}

abbrev units (v : ℕ) := 2^(16*v)
abbrev omitCount (v : ℕ) := 2^(8*v)
abbrev Sites (b v : ℕ) (V : Type) := Fin (units v) × Fin ((units v)^b) × V

/-- Keep the fault identity as part of the transition, for induction on erasures. -/
structure Step (b C : ℕ) (a : Stage c v) where
  graph : SimpleGraph (Sites b v a.V)
  block : Block _ graph ((units v - omitCount v)*((units v)^b*a.s)) (omitCount v/4) (units v)
  faults : ∀ E, block.bad E ↔ omitCount v/4 < (Rise.faults a.A E).card
  realized : Rise.Realizes a.A v b graph block.color
  grows : v < C*v
  bound : Fintype.card (Sites b v a.V) ≤ 2^((20*(b+1))*v)
  fit : 20*(b+1)*v ≤ C*v
  reserve : 10^7*(C*v)^2 ≤ omitCount v/4
  pay : 4*ScaleBounds.decoderCost (16*(C*v)) ≤ units v

theorem sites_card (a : Stage c v) :
    Fintype.card (Sites b v a.V) = units v * ((units v)^b * Fintype.card a.V) := by
  simp [Sites]

def Step.next {a : Stage c v} (r : Step b C a) : Stage c (C*v) where
  V := Sites b v a.V
  G := r.graph
  s := _
  L := _
  loss := _
  A := r.block
  wide := by
    rw [sites_card]
    exact a.wide.trans ((Nat.le_mul_of_pos_left _ (by unfold units; positivity)).trans
      (Nat.le_mul_of_pos_left _ (by unfold units; positivity)))
  size := r.bound.trans (Nat.pow_le_pow_right (by decide) r.fit)
  reserve := r.reserve
  pay := r.pay
  density := by
    rw [sites_card]
    have hv : 1 ≤ v := Nat.pos_of_ne_zero fun h => by simpa [h] using r.grows
    obtain ⟨I, hi, _⟩ := a.A.select ∅ a.A.good_empty ∅ (by simp) 0
    have hs : a.s ≤ Fintype.card a.V := hi.card_eq ▸ Finset.card_le_univ I
    exact density_step hv r.grows (by unfold units; positivity) hs a.density

theorem eventual_step (hb : 500000 ≤ b) (hc : 20*(b+1) ≤ C) :
    ∀ᶠ v : ℕ in atTop, ∀ (c : ℝ) (a : Stage c v), Nonempty (Step b C a) := by
  filter_upwards [Rise.eventual_realized, eventually_ge_atTop (16*C),
    ScaleBounds.eventual_monomial (4*10^7*C^2) 2, ScaleBounds.eventual_decoderCost 2]
    with v step hv reserve cost
  intro c a
  obtain ⟨g, A, h, real⟩ := step a.V a.G a.s a.L a.loss b a.A a.wide a.size a.reserve hb a.pay
  have hcv := Nat.mul_le_mul_right v hc
  have h2 : 2*v ≤ C*v := Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨g, A, h, real, by omega, ?_, hcv, ?_, ?_⟩⟩
  · rw [sites_card]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.size)).trans ?_
    unfold units
    rw [← pow_mul, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr
    rw [show 10^7*(C*v)^2*4 = 4*10^7*C^2*v^2 by ring]
    exact reserve.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have sqv : 16*(C*v) ≤ v^2 := by
      rw [← mul_assoc, sq]
      exact Nat.mul_le_mul_right _ hv
    exact (cost _ (by omega) sqv).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

def scale (C v : ℕ) : ℕ → ℕ
  | 0 => v
  | i+1 => C * scale C v i

theorem scale_eq (C v i : ℕ) : scale C v i = C^i * v := by
  induction i with
  | zero => simp [scale]
  | succ i ih => rw [scale, ih, pow_succ', mul_assoc]

structure Tower (b C : ℕ) (a : Stage c v) where
  level : ∀ i, Stage c (scale C v i)
  start : level 0 = a
  link : ∀ i, ∃ r : Step b C (level i), level (i+1) = r.next

theorem towers (hb : 500000 ≤ b) (hc : 20*(b+1) ≤ C) :
    ∀ᶠ v : ℕ in atTop, ∀ (c : ℝ) (a : Stage c v), Nonempty (Tower b C a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_step hb hc)
  filter_upwards [eventually_ge_atTop N] with v hv c a
  have large (i : ℕ) : N ≤ scale C v i := by
    rw [scale_eq]
    exact hv.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  let next (i : ℕ) (x : Stage c (scale C v i)) : Step b C x :=
    Classical.choice (hN _ (large i) c x)
  let level : ∀ i, Stage c (scale C v i) :=
    Nat.rec (motive := fun i => Stage c (scale C v i)) a fun i x => (next i x).next
  exact ⟨⟨level, rfl, fun i => ⟨next i (level i), rfl⟩⟩⟩

theorem Tower.propagate {a : Stage c v} (t : Tower b C a)
    (P : ∀ {u : ℕ}, Stage c u → Prop) (base : P a)
    (step : ∀ {u : ℕ} (x : Stage c u) (r : Step b C x), P x → P r.next)
    (i : ℕ) : P (t.level i) := by
  induction i with
  | zero => rw [t.start]; exact base
  | succ i ih =>
    obtain ⟨r,h⟩ := t.link i
    rw [h]
    exact step _ r ih

end Stage
end AlonThree
