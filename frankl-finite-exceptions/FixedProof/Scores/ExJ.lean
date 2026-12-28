module

public import FixedProof.Scores.ExF
public import FixedProof.Scores.ExG
public import FixedProof.Scores.ExI
public import FixedProof.Scores.L41

@[expose] public section

/-! # Lemma 45, steps (1) and (2), for independent swaps on one side -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {c : Fin n → ℝ} {Q β : ℝ}

/-- the score of a row after swaps with every `i s` inside the row and every `j s` outside -/
theorem swp_sum {W : Finset (Fin n)} {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι → Fin W.card} (h : Dis i j) (w : Od W) {P : Finset (Fin W.card)}
    (hi : ∀ s, i s ∈ P) (hj : ∀ s, j s ∉ P) (S : Finset ι) :
    ∑ x ∈ Od.im ((swp i j S).trans w : Od W) P, c x = ∑ x ∈ w.im P, c x + ∑ s ∈ S, (c (w (j s)) - c (w (i s))) := by
  have g : ∀ (v : Od W) (S : Finset (Fin W.card)), ∑ x ∈ v.im S, c x = ∑ i ∈ S, c (v i) := fun v S => sum_image fun a _ b _ h => v.inj h
  rw [g, g, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
  have sub : S.image i ⊆ P := image_subset_iff.2 fun s _ => hi s
  rw [← sum_subset sub, sum_image fun a _ b _ q => h.ii q]
  · refine sum_congr rfl fun s hs => ?_
    rw [Equiv.trans_apply, swp_i h, if_pos hs]
  · intro x hx hxS
    rw [Equiv.trans_apply]
    have : swp i j S x = x := by
      by_cases hy : ∃ s, x = i s
      · obtain ⟨s, rfl⟩ := hy
        rw [swp_i h, if_neg fun hs => hxS (mem_image_of_mem _ hs)]
      · exact swp_fix h (fun s e => hy ⟨s, e⟩) fun s e => hj s (e ▸ hx)
    rw [this, sub_self]

/-- the error of steps (1), (2): `W = ‖T - Z₀‖²`-term `x`, step bounds `a, s` for `F` and `a₁, s₁` for `F - Z` -/
noncomputable def err45 (E x a s a₁ s₁ y ρ : ℝ) (B : ℤ) (k : ℕ) : ℝ :=
  14 * (2 * E + (√x + 8 * B * rfr a₁ s₁ k k)) + 14 * (ρ + 1) * (har (2 * B).toNat * √(s + 2 * B * (4 * √s * rfr a s k k))) + 2 * (y / ρ ^ 2)

theorem rfr_mono {a s x y k : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (hx : k ≤ x) (hy : k ≤ y) : rfr a s x y ≤ rfr a s k k := by
  unfold rfr
  refine Real.sqrt_le_sqrt ?_
  have h1 := one_div_le_one_div_of_le hk hx
  have h2 := one_div_le_one_div_of_le hk hy
  have := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hs
  nlinarith

/-- averaging over the random set of swaps -/
theorem avg_swaps {k k₀ : ℕ} {F : Finset (Fin n) → Finset (Fin n) → ℝ} {A₄ a s A₅ a₁ s₁ : ℝ} (hF : Ste U V κ e B F A₄ a s)
    (hH : Ste U V κ e B (fun X Y => F X Y - zs c X Y) A₅ a₁ s₁) (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (B1 : 1 ≤ B) (hk : 0 < k₀)
    {gg : Finset (Fin k) → Equiv.Perm (Fin U.card)} {gg' : Finset (Fin k) → Equiv.Perm (Fin V.card)} {A : Finset (Fin U.card)} {A' : Finset (Fin V.card)}
    (hf : ∀ S, Fre U V κ e B (gg S) (gg' S) A A') (kA : k₀ ≤ A.card) (kA' : k₀ ≤ A'.card) {Δ : Finset (Fin k) → Od U → Od V → ℝ}
    (hΔ : ∀ S j, -B ≤ j → j ≤ B → ∀ w w', atR κ e j (zs c) ((gg S).trans w) ((gg' S).trans w') - atR κ e j (zs c) w w' = Δ S w w') {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2) {x y : ℝ}
    (hx : ∑ S, Sc.wt p S * E2 U V (fun w w' => GG κ e (gg S) (gg' S) (fun X Y => F X Y - zs c X Y) (-B) w w' ^ 2) ≤ x)
    (hy : ∑ S, Sc.wt p S * E2 U V (fun w w' => Δ S w w' ^ 2) ≤ y) :
    1 - err45 (E2 U V fun w w' => min |(co f κ e B L w w' : ℝ) - F (XT f κ e B L w w') (YT f κ e B L w w')| 1) x a s a₁ s₁ y ρ B k₀ ≤
      E2 U V fun w w' => ∑ S, Sc.wt p S * Real.cos (2 * Real.pi * Δ S w w') := by
  set E := E2 U V fun w w' => min |(co f κ e B L w w' : ℝ) - F (XT f κ e B L w w') (YT f κ e B L w w')| 1
  have w0 : ∀ S : Finset (Fin k), 0 ≤ Sc.wt p S := Sc.wt_nonneg p0 p1
  have w1 : ∑ S : Finset (Fin k), Sc.wt p S = 1 := Sc.wt_sum p
  have k0 : (0 : ℝ) < k₀ := by exact_mod_cast hk
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast (by linarith : (0 : ℤ) ≤ B)
  have ka : (k₀ : ℝ) ≤ A.card := by exact_mod_cast kA
  have ka' : (k₀ : ℝ) ≤ A'.card := by exact_mod_cast kA'
  set N : Finset (Fin k) → ℝ := fun S => n2 U V (GG κ e (gg S) (gg' S) (fun X Y => F X Y - zs c X Y) (-B)) with hN
  have H0 : 0 ≤ har (2 * B).toNat := sum_nonneg fun _ _ => by positivity
  set c1 := 14 * (2 * E + 8 * B * rfr a₁ s₁ k₀ k₀) + 14 * (ρ + 1) * (har (2 * B).toNat * √(s + 2 * B * (4 * √s * rfr a s k₀ k₀)))
  have one : ∀ S, 1 - E2 U V (fun w w' => Real.cos (2 * Real.pi * Δ S w w')) ≤ c1 + 14 * N S + 2 / ρ ^ 2 * E2 U V fun w w' => Δ S w w' ^ 2 := by
    intro S
    have t := delta_near_int hF hH (hf S) h hr B1 (hΔ S) hρ
    have m1 := mul_le_mul_of_nonneg_left (rfr_mono (a := a₁) k0 hH.s0 ka ka') (by positivity : 0 ≤ 8 * (B : ℝ))
    have m2 : √(s + 2 * B * (4 * √s * rfr a s A.card A'.card)) ≤ √(s + 2 * B * (4 * √s * rfr a s k₀ k₀)) := by
      have := rfr_mono (a := a) k0 hF.s0 ka ka'
      gcongr
    have m3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m2 H0) (by positivity : 0 ≤ 14 * (ρ + 1))
    refine t.trans ?_
    have e : 2 * (E2 U V (fun w w' => Δ S w w' ^ 2) / ρ ^ 2) = 2 / ρ ^ 2 * E2 U V fun w w' => Δ S w w' ^ 2 := by ring
    rw [e]
    simp only [c1, hN]
    linarith
  have two := sum_le_sum fun S (_ : S ∈ univ) => mul_le_mul_of_nonneg_left (one S) (w0 S)
  have l : ∑ S, Sc.wt p S * (1 - E2 U V (fun w w' => Real.cos (2 * Real.pi * Δ S w w'))) = 1 - E2 U V fun w w' => ∑ S, Sc.wt p S * Real.cos (2 * Real.pi * Δ S w w') := by
    rw [E2_sum]
    simp only [mul_sub, mul_one]
    rw [sum_sub_distrib, w1]
    simp only [E2_mul]
  have rr : ∑ S, Sc.wt p S * (c1 + 14 * N S + 2 / ρ ^ 2 * E2 U V fun w w' => Δ S w w' ^ 2) =
      c1 + 14 * ∑ S, Sc.wt p S * N S + 2 / ρ ^ 2 * ∑ S, Sc.wt p S * E2 U V fun w w' => Δ S w w' ^ 2 := by
    rw [mul_sum, mul_sum]
    conv_rhs => rw [← mul_one c1, ← w1, mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by ring
  have jen : ∑ S, Sc.wt p S * N S ≤ √x := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hx)
    have := sum_mul_sq_le_sq_mul_sq univ (fun S => √(Sc.wt p S)) fun S => √(Sc.wt p S) * N S
    simp only [Real.sq_sqrt (w0 _), w1, one_mul, mul_pow] at this
    have e : ∑ S, √(Sc.wt p S) * (√(Sc.wt p S) * N S) = ∑ S, Sc.wt p S * N S := sum_congr rfl fun S _ => by rw [← mul_assoc, Real.mul_self_sqrt (w0 S)]
    rw [e] at this
    refine this.trans (le_of_eq (sum_congr rfl fun S _ => ?_))
    rw [hN]; simp only; rw [n2_sq]
  rw [l, rr] at two
  have := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 / ρ ^ 2)
  have e : 2 / ρ ^ 2 * y = 2 * (y / ρ ^ 2) := by ring
  rw [e] at this
  unfold err45
  simp only [c1] at two
  linarith

end Last
