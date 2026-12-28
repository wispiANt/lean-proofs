module

public import FixedProof.Scores.ExE
public import FixedProof.Scores.L39D

@[expose] public section

/-! # Lemma 45, steps (1) and (2): the cutoffs of two chains that differ by an exchange -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {κ e B L : ℤ}
variable {g : Equiv.Perm (Fin U.card)} {g' : Equiv.Perm (Fin V.card)} {A : Finset (Fin U.card)} {A' : Finset (Fin V.card)}
variable {H : Finset α → Finset α → ℝ} {A₄ a s : ℝ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ}

/-- `1 + 1/2 + ... + 1/N` -/
noncomputable def har (N : ℕ) : ℝ := ∑ i ∈ range N, 1 / (1 + (i : ℝ))

theorem one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ |x| := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.neg_one_le_cos x
  rcases le_total |x| 2 with h3 | h3
  · have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  · linarith

/-- an integer `k` near `z`, with an error proportional to `|k|` -/
theorem cos_near (k : ℤ) {z E W ρ : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W) (hρ : 0 < ρ) (h : |(k : ℝ) - z| ≤ E + |(k : ℝ)| * W) :
    1 - Real.cos (2 * Real.pi * z) ≤ 14 * E + 14 * (ρ + 1) * W + 2 * (z ^ 2 / ρ ^ 2) := by
  have c2 : 1 - Real.cos (2 * Real.pi * z) ≤ 2 := by linarith [Real.neg_one_le_cos (2 * Real.pi * z)]
  have z0 : 0 ≤ z ^ 2 / ρ ^ 2 := by positivity
  have pW : 0 ≤ ρ * W := by positivity
  rcases le_total (1 / 2) W with h1 | h1
  · nlinarith
  rcases le_total |z| ρ with h2 | h2
  · have k1 : |(k : ℝ)| ≤ |(k : ℝ) - z| + |z| := by have := abs_add_le ((k : ℝ) - z) z; rwa [sub_add_cancel] at this
    have k2 : |(k : ℝ)| ≤ 2 * |z| + 2 * E := by nlinarith [abs_nonneg (k : ℝ)]
    have k3 : |(k : ℝ) - z| ≤ 2 * E + 2 * (ρ * W) := by
      have := mul_le_mul_of_nonneg_right k2 hW
      have := mul_le_mul_of_nonneg_right h2 hW
      nlinarith
    have e : Real.cos (2 * Real.pi * z) = Real.cos (2 * Real.pi * (z - k)) := by
      rw [← Real.cos_sub_int_mul_two_pi _ k]; congr 1; ring
    have b := one_sub_cos_le (2 * Real.pi * (z - k))
    rw [← e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_sub_comm] at b
    have p := Real.pi_lt_d2
    have : 2 * Real.pi * |(k : ℝ) - z| ≤ 7 * |(k : ℝ) - z| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    nlinarith
  · have : 1 ≤ z ^ 2 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs z]; exact pow_le_pow_left₀ hρ.le h2 2
    nlinarith

/-- the steps of `H` below the larger one of two cutoffs, with weights -/
noncomputable def WW (κ e B L : ℤ) (f : ℤ → Finset α → Finset α → Prop) (g : Equiv.Perm (Fin U.card)) (g' : Equiv.Perm (Fin V.card)) (H : Finset α → Finset α → ℝ)
    (w : Od U) (w' : Od V) : ℝ :=
  ∑ i ∈ range (2 * B).toNat, 1 / (1 + (i : ℝ)) * |dd κ e H (max (max (co f κ e B L w w') (co f κ e B L (g.trans w) (g'.trans w')) - i) (-B + 1)) w w'|

theorem sees_co (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) {j : ℤ} (h1 : -B < j) :
    Sees (U := U) (V := V) κ e j g g' fun w w' => if j ≤ co f κ e B L w w' then (1 : ℝ) else 0 := by
  by_cases h2 : j ≤ L
  · have := sees_row (U := U) (V := V) (g := g) (g' := g') (le_refl (α := ℤ) j) (fun X Y => ii (f j X Y)) (κ := κ) (e := e)
    intro s s' q w w'
    have t := this s s' q w w'
    simp only [co_iff h hr _ _ h1 h2]
    exact t
  · intro s s' q w w'
    simp only
    rw [ite_eq_right_iff.2, ite_eq_right_iff.2]
    · intro h3; exact absurd (h3.trans (co_mem hr _ _).2) h2
    · intro h3; exact absurd (h3.trans (co_mem hr _ _).2) h2

theorem sees_co' (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) {j : ℤ} (h1 : -B < j) :
    Sees (U := U) (V := V) κ e j g g' fun w w' => if j ≤ co f κ e B L (g.trans w) (g'.trans w') then (1 : ℝ) else 0 := by
  by_cases h2 : j ≤ L
  · have := sees_row' (U := U) (V := V) (g := g) (g' := g') (le_refl (α := ℤ) j) (fun X Y => ii (f j X Y)) (κ := κ) (e := e)
    intro s s' q w w'
    have t := this s s' q w w'
    simp only [co_iff h hr _ _ h1 h2]
    exact t
  · intro s s' q w w'
    simp only
    rw [ite_eq_right_iff.2, ite_eq_right_iff.2]
    · intro h3; exact absurd (h3.trans (co_mem hr _ _).2) h2
    · intro h3; exact absurd (h3.trans (co_mem hr _ _).2) h2

theorem ite01 {p q : Prop} [Decidable p] [Decidable q] (h : (if p then (1 : ℝ) else 0) = if q then 1 else 0) : p ↔ q := by
  by_cases a : p <;> by_cases b : q <;> simp_all

theorem Ste.WW_mean (hs : Ste U V κ e B H A₄ a s) (hf : Fre U V κ e B g g' A A') (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (B1 : 1 ≤ B) :
    E2 U V (WW κ e B L f g g' H) ≤ har (2 * B).toNat * √(s + 2 * B * (4 * √s * rfr a s A.card A'.card)) := by
  unfold WW har
  rw [E2_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [E2_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have st : ∀ j, -B + 2 ≤ j → j ≤ B → Sees (U := U) (V := V) κ e j g g' fun w w' =>
      if j ≤ max (co f κ e B L w w') (co f κ e B L (g.trans w) (g'.trans w')) then (1 : ℝ) else 0 := by
    intro j h1 h2 s s' q w w'
    have t1 := sees_co (g := g) (g' := g') h hr (by linarith : -B < j) s s' q w w'
    have t2 := sees_co' (g := g) (g' := g') h hr (by linarith : -B < j) s s' q w w'
    have i1 := ite01 t1
    have i2 := ite01 t2
    simp only [le_max_iff]
    exact if_congr (or_congr i1 i2) rfl rfl
  have t := hs.stopped hf B1 (τ := fun w w' => max (co f κ e B L w w') (co f κ e B L (g.trans w) (g'.trans w')))
    (fun w w' => max_le ((co_mem hr _ _).2.trans hr.hLB) ((co_mem hr _ _).2.trans hr.hLB)) st i
  have c := E2_cs (U := U) (V := V) (fun w w' => |dd κ e H (max (max (co f κ e B L w w') (co f κ e B L (g.trans w) (g'.trans w')) - i) (-B + 1)) w w'|) fun _ _ => 1
  simp only [mul_one, one_pow, E2_const, Real.sqrt_one, sq_abs] at c
  exact (le_abs_self _).trans (c.trans (Real.sqrt_le_sqrt t))

theorem steps_sum {N : ℤ} (φ : ℤ → ℝ) (k : ℕ) (T : ℤ) (hk : (k : ℤ) ≤ N) :
    |φ T - φ (T - k)| ≤ k * ∑ i ∈ range N.toNat, 1 / (1 + (i : ℝ)) * |φ (T - i) - φ (T - i - 1)| := by
  have e : φ T - φ (T - k) = ∑ i ∈ range k, (φ (T - i) - φ (T - i - 1)) := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ← ih]; push_cast; rw [show T - ((k : ℤ) + 1) = T - k - 1 by ring]; ring
  rw [e, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have s1 : range k ⊆ range N.toNat := range_subset_range.2 (by omega)
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg s1 fun i _ _ => by positivity)
  have : (i : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hi
  have a0 := abs_nonneg (φ (T - i) - φ (T - i - 1))
  rw [← mul_assoc, mul_one_div]
  refine le_mul_of_one_le_left a0 ?_
  rw [le_div_iff₀ (by positivity)]; linarith

/-- the values of `H` on one chain at two cutoffs -/
theorem two_ranks (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (w : Od U) (w' : Od V) :
    |atR κ e (co f κ e B L w w') H w w' - atR κ e (co f κ e B L (g.trans w) (g'.trans w')) H w w'| ≤
      |(co f κ e B L w w' : ℝ) - co f κ e B L (g.trans w) (g'.trans w')| * WW κ e B L f g g' H w w' := by
  obtain ⟨a1, a2⟩ := co_mem (f := f) hr w w'
  obtain ⟨b1, b2⟩ := co_mem (f := f) hr (g.trans w) (g'.trans w')
  have hLB := hr.hLB
  unfold WW
  set T := co f κ e B L w w'
  set T' := co f κ e B L (g.trans w) (g'.trans w')
  -- below the lowest rank the function is continued by the constant value
  set φ : ℤ → ℝ := fun j => atR κ e j H w w'
  have main : ∀ x y : ℤ, -B ≤ y → y ≤ x → x ≤ L → |φ x - φ y| ≤ |(x : ℝ) - y| * ∑ i ∈ range (2 * B).toNat, 1 / (1 + (i : ℝ)) * |dd κ e H (max (x - i) (-B + 1)) w w'| := by
    intro x y h1 h2 h3
    have t := steps_sum (N := x - y) φ (x - y).toNat x (by omega)
    have e1 : (((x - y).toNat : ℕ) : ℤ) = x - y := by omega
    have e2 : (((x - y).toNat : ℕ) : ℝ) = x - y := by exact_mod_cast e1
    rw [e1, e2, sub_sub_cancel] at t
    have xy : (0 : ℝ) ≤ x - y := by exact_mod_cast sub_nonneg.2 h2
    rw [abs_of_nonneg xy]
    refine t.trans (mul_le_mul_of_nonneg_left ?_ xy)
    have s1 : range (x - y).toNat ⊆ range (2 * B).toNat := range_subset_range.2 (by omega)
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (sum_le_sum_of_subset_of_nonneg s1 fun i _ _ => by positivity)
    have hi' := mem_range.1 hi
    have : max (x - i) (-B + 1) = x - i := max_eq_left (by omega)
    rw [this]; rfl
  rcases le_total T T' with h | h
  · rw [max_eq_right h, abs_sub_comm, abs_sub_comm (T : ℝ)]; exact main T' T a1 h b2
  · rw [max_eq_left h]; exact main T T' b1 h a2

/-- **Lemma 45, steps (1) and (2).** `c` is a vector of scores, `Δ` the change of the score under the exchange, the same at all ranks of the clip.
If `T - F(X_T)` is small in probability, `Δ` is close to an integer. -/
theorem delta_near_int {F : Finset α → Finset α → ℝ} {c : α → ℝ} {A₅ a₁ s₁ : ℝ} (hF : Ste U V κ e B F A₄ a s) (hH : Ste U V κ e B (fun X Y => F X Y - zs c X Y) A₅ a₁ s₁)
    (hf : Fre U V κ e B g g' A A') (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (B1 : 1 ≤ B) {Δ : Od U → Od V → ℝ}
    (hΔ : ∀ j, -B ≤ j → j ≤ B → ∀ w w', atR κ e j (zs c) (g.trans w) (g'.trans w') - atR κ e j (zs c) w w' = Δ w w') {ρ : ℝ} (hρ : 0 < ρ) :
    1 - E2 U V (fun w w' => Real.cos (2 * Real.pi * Δ w w')) ≤
      14 * (2 * E2 U V (fun w w' => min |(co f κ e B L w w' : ℝ) - F (XT f κ e B L w w') (YT f κ e B L w w')| 1) +
        (n2 U V (GG κ e g g' (fun X Y => F X Y - zs c X Y) (-B)) + 8 * B * rfr a₁ s₁ A.card A'.card)) +
      14 * (ρ + 1) * (har (2 * B).toNat * √(s + 2 * B * (4 * √s * rfr a s A.card A'.card))) + 2 * (E2 U V (fun w w' => Δ w w' ^ 2) / ρ ^ 2) := by
  set T : Od U → Od V → ℤ := co f κ e B L with hT
  set e0 : Od U → Od V → ℝ := fun w w' => |(T w w' : ℝ) - F (XT f κ e B L w w') (YT f κ e B L w w')| with he0
  set e1 : Od U → Od V → ℝ := fun w w' => min (e0 w w') 1 with he1
  set HH : Finset α → Finset α → ℝ := fun X Y => F X Y - zs c X Y with hHH
  have bT : ∀ w w', -B ≤ T w w' ∧ T w w' ≤ B := fun w w' => ⟨(co_mem hr w w').1, (co_mem hr w w').2.trans hr.hLB⟩
  -- pointwise
  have pt : ∀ w w', 1 - Real.cos (2 * Real.pi * Δ w w') ≤ 14 * (e1 w w' + e1 (g.trans w) (g'.trans w') + |GG κ e g g' HH (T w w') w w'|) +
      14 * (ρ + 1) * WW κ e B L f g.symm g'.symm F (g.trans w) (g'.trans w') + 2 * (Δ w w' ^ 2 / ρ ^ 2) := by
    intro w w'
    have W0 : 0 ≤ WW κ e B L f g.symm g'.symm F (g.trans w) (g'.trans w') := sum_nonneg fun _ _ => by positivity
    have e00 : ∀ w w', 0 ≤ e0 w w' := fun _ _ => abs_nonneg _
    have G0 := abs_nonneg (GG κ e g g' HH (T w w') w w')
    have c2 : 1 - Real.cos (2 * Real.pi * Δ w w') ≤ 2 := by linarith [Real.neg_one_le_cos (2 * Real.pi * Δ w w')]
    have r1 : 0 ≤ 14 * (ρ + 1) * WW κ e B L f g.symm g'.symm F (g.trans w) (g'.trans w') := by positivity
    have r2 : 0 ≤ 2 * (Δ w w' ^ 2 / ρ ^ 2) := by positivity
    suffices hh : 1 - Real.cos (2 * Real.pi * Δ w w') ≤ 14 * (e0 w w' + e0 (g.trans w) (g'.trans w') + |GG κ e g g' HH (T w w') w w'|) +
        14 * (ρ + 1) * WW κ e B L f g.symm g'.symm F (g.trans w) (g'.trans w') + 2 * (Δ w w' ^ 2 / ρ ^ 2) by
      simp only [he1]
      have x1 := e00 w w'
      have x2 := e00 (g.trans w) (g'.trans w')
      rcases min_cases (e0 w w') 1 with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases min_cases (e0 (g.trans w) (g'.trans w')) 1 with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith
    refine cos_near (T (g.trans w) (g'.trans w') - T w w') (by have := e00 w w'; have := e00 (g.trans w) (g'.trans w'); positivity) W0 hρ ?_
    have t := two_ranks (f := f) (H := F) (g := g.symm) (g' := g'.symm) hr (g.trans w) (g'.trans w')
    have q1 : g.symm.trans (g.trans w) = w := by rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
    have q2 : g'.symm.trans (g'.trans w') = w' := by rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
    rw [q1, q2] at t
    have d := hΔ (T w w') (bT w w').1 (bT w w').2 w w'
    have G1 : GG κ e g g' HH (T w w') w w' = atR κ e (T w w') F (g.trans w) (g'.trans w') - atR κ e (T w w') F w w' - Δ w w' := by
      rw [← d]; unfold GG atR; simp only [hHH]; ring
    have u1 : F (XT f κ e B L w w') (YT f κ e B L w w') = atR κ e (T w w') F w w' := rfl
    have u2 : F (XT f κ e B L (g.trans w) (g'.trans w')) (YT f κ e B L (g.trans w) (g'.trans w')) = atR κ e (T (g.trans w) (g'.trans w')) F (g.trans w) (g'.trans w') := rfl
    rw [G1]; simp only [he0]; rw [u1, u2]
    push_cast
    rw [← hT] at t
    generalize |(T (g.trans w) (g'.trans w') : ℝ) - T w w'| * WW κ e B L f g.symm g'.symm F (g.trans w) (g'.trans w') = Y at t ⊢
    have x1 := abs_le.1 t
    have x2 := abs_le.1 (le_refl |(T w w' : ℝ) - atR κ e (T w w') F w w'|)
    have x3 := abs_le.1 (le_refl |(T (g.trans w) (g'.trans w') : ℝ) - atR κ e (T (g.trans w) (g'.trans w')) F (g.trans w) (g'.trans w')|)
    have x4 := abs_le.1 (le_refl |atR κ e (T w w') F (g.trans w) (g'.trans w') - atR κ e (T w w') F w w' - Δ w w'|)
    rw [abs_le]
    constructor
    · linarith [x1.1, x2.2, x3.1, x4.1]
    · linarith [x1.2, x2.1, x3.2, x4.2]
  have m := E2_mono pt
  have e00' : E2 U V (fun w w' => 1 - Real.cos (2 * Real.pi * Δ w w')) = 1 - E2 U V fun w w' => Real.cos (2 * Real.pi * Δ w w') := by rw [E2_sub, E2_const]
  have e2 : E2 U V (fun w w' => 14 * (e1 w w' + e1 (g.trans w) (g'.trans w') + |GG κ e g g' HH (T w w') w w'|) +
      14 * (ρ + 1) * WW κ e B L f g.symm g'.symm F (g.trans w) (g'.trans w') + 2 * (Δ w w' ^ 2 / ρ ^ 2)) =
      14 * (E2 U V e1 + E2 U V e1 + E2 U V fun w w' => |GG κ e g g' HH (T w w') w w'|) + 14 * (ρ + 1) * E2 U V (WW κ e B L f g.symm g'.symm F) +
        2 * (E2 U V (fun w w' => Δ w w' ^ 2) / ρ ^ 2) := by
    have e3 : ∀ w w', Δ w w' ^ 2 / ρ ^ 2 = 1 / ρ ^ 2 * Δ w w' ^ 2 := fun w w' => by ring
    simp only [e3]
    rw [E2_add, E2_add, E2_mul, E2_mul, E2_mul, E2_mul, E2_add, E2_add, E2_act g g' e1, E2_act g g' (WW κ e B L f g.symm g'.symm F)]
    ring
  rw [e00', e2] at m
  have w1 := hF.WW_mean hf.symm h hr B1
  have g1 := (hH.GG_bound hf).2 T bT fun j h1 _ => sees_co h hr h1
  have c := E2_cs (U := U) (V := V) (fun w w' => |GG κ e g g' HH (T w w') w w'|) fun _ _ => 1
  simp only [mul_one, one_pow, E2_const, Real.sqrt_one, sq_abs] at c
  have g2 : E2 U V (fun w w' => |GG κ e g g' HH (T w w') w w'|) ≤ n2 U V (GG κ e g g' HH (-B)) + 8 * B * rfr a₁ s₁ A.card A'.card :=
    (le_abs_self _).trans (c.trans g1)
  have w2 := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ 14 * (ρ + 1))
  linarith

end Last
