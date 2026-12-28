module

public import FixedProof.Scores.CrossB

@[expose] public section

/-!
# Lemma 39, step (1): the row inequality for a fixed accepted row

`Num` collects the numbers: `U`, `V` are the inside and outside labels, a row of offset `l` has `κ + l` inside and `e - l` outside labels
(the paper: `κ = K`, `e = d - K`), and `B ≥ (r - 1) L`.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

/-- the numbers of Lemma 39 -/
structure Num (r M N : ℕ) (B L κ e : ℤ) (p₁ : ℝ) (R : ℤ) : Prop where
  hr : 3 ≤ r
  hL : 0 ≤ L
  hB : (r - 1) * L ≤ B
  hR : 2 * r * B + r + 3 ≤ R
  hp : 0 < p₁
  k1 : p₁ * M + R + B ≤ κ
  k2 : r * κ + 1 ≤ M
  e1 : R + B ≤ e
  e2 : (r - 1) * e + R + B ≤ N
  e3 : N + 1 ≤ r * e

/-- Condition (ii) for a test: there are no `r` accepted rows with offsets of sum one that cover the outside labels and all but
`|U| - r κ - 1 = t - 1` of the inside labels. Offsets `≤ -B` do not count as accepted here. -/
def NoCover (r : ℕ) (U V : Finset α) (B κ e : ℤ) (f : ℤ → Finset α → Finset α → Prop) : Prop :=
  ¬ ∃ (l : Fin r → ℤ) (X Y : Fin r → Finset α), ∑ i, l i = 1 ∧
    (∀ i, -B < l i ∧ X i ⊆ U ∧ Y i ⊆ V ∧ ((X i).card : ℤ) = κ + l i ∧ ((Y i).card : ℤ) = e - l i ∧ f (l i) (X i) (Y i)) ∧
    ((U \ univ.biUnion X).card : ℤ) + r * κ + 1 ≤ U.card ∧ V ⊆ univ.biUnion Y

theorem Num.LB {M N : ℕ} (h : Num r M N B L κ e p₁ R) : 0 ≤ B ∧ L ≤ B := by
  have hr : (3 : ℤ) ≤ r := by exact_mod_cast h.hr
  have := h.hL; have := h.hB
  constructor <;> nlinarith

/-- the numbers for the complement of a row -/
theorem Num.compl {M N M' N' : ℕ} (h : Num r M N B L κ e p₁ R) {j : ℤ} (hj : |j| ≤ B) (hM : (M' : ℤ) = M - κ - j) (hN : (N' : ℤ) = N - e + j) :
    Room (r - 3) M' N' B L κ e (-j) p₁ R := by
  obtain ⟨h0, h1⟩ := h.LB
  obtain ⟨hr, hL, hB, hR, hp, k1, k2, e1, e2, e3⟩ := h
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
  have hr'' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨j1, j2⟩ := abs_le.1 hj
  have ca : ((r - 3 : ℕ) : ℤ) = r - 3 := by push_cast [Nat.cast_sub hr]; ring
  have car : ((r - 3 : ℕ) : ℝ) = r - 3 := by push_cast [Nat.cast_sub hr]; ring
  have rB : 0 ≤ (r : ℤ) * B := by positivity
  have R0 : 0 ≤ R := by nlinarith
  have hM'r : (M' : ℝ) = M - κ - j := by exact_mod_cast hM
  have pM : 0 ≤ p₁ * M := by positivity
  have hκ : (R : ℝ) + B ≤ κ := by linarith
  have hκ' : R + B ≤ κ := by exact_mod_cast hκ
  have hM' : (M' : ℝ) ≤ M := by
    rw [hM'r]
    have : (0 : ℝ) ≤ κ + j := by exact_mod_cast (by linarith : 0 ≤ κ + j)
    linarith
  have pM' : p₁ * M' ≤ p₁ * M := mul_le_mul_of_nonneg_left hM' hp.le
  have j2r : (j : ℝ) ≤ B := by exact_mod_cast j2
  have k2r : (r : ℝ) * κ ≤ M := by exact_mod_cast (by linarith : r * κ ≤ (M : ℤ))
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast h0
  refine ⟨h0, hL, h1, ?_, hp, by linarith, ?_, by linarith, ?_⟩
  · rw [ca, abs_neg]; nlinarith
  · rw [car, hM'r] ; rw [hM'r] at pM'; nlinarith
  · rw [ca, hN]; nlinarith

theorem Num.room (h : Num r U.card V.card B L κ e p₁ R) : Room 1 U.card V.card B L κ e 0 p₁ R := by
  obtain ⟨h0, h1⟩ := h.LB
  obtain ⟨hr, hL, hB, hR, hp, k1, k2, e1, e2, e3⟩ := h
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
  have hr'' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have rB : 0 ≤ (r : ℤ) * B := by positivity
  have R0 : 0 ≤ R := by nlinarith
  have pM : 0 ≤ p₁ * U.card := by positivity
  have k2r : (r : ℝ) * κ ≤ U.card := by exact_mod_cast (by linarith : r * κ ≤ (U.card : ℤ))
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast h0
  have R0r : (0 : ℝ) ≤ R := by exact_mod_cast R0
  refine ⟨h0, hL, h1, ?_, hp, by linarith, ?_, by linarith, ?_⟩
  · rw [abs_zero]; push_cast; nlinarith
  · push_cast; nlinarith
  · push_cast; nlinarith

theorem co_step' (h : Nest V B L f) {a : ℕ} {τ : ℤ} (hr : Room a U.card V.card B L κ e τ p₁ R) (w : Od U) (w' : Od V) :
    ∀ j, -B < j - 1 → j ≤ L → f j (w.im (pI U κ j)) (w'.im (pO V e j)) → f (j - 1) (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))) := by
  intro j h1 h2 h3
  have := pre_step h hr (c := 0) (by omega) w w' j (by push_cast; linarith) (by push_cast; linarith [hr.hLB]) (Pre_zero.2 h3)
  exact Pre_zero.1 this

theorem co_iff (h : Nest V B L f) {a : ℕ} {τ : ℤ} (hr : Room a U.card V.card B L κ e τ p₁ R) (w : Od U) (w' : Od V) {j : ℤ} (h1 : -B < j)
    (h2 : j ≤ L) : j ≤ co f κ e B L w w' ↔ f j (w.im (pI U κ j)) (w'.im (pO V e j)) := le_cut (co_step' h hr w w') h1 h2

theorem co_mem {a : ℕ} {τ : ℤ} (hr : Room a U.card V.card B L κ e τ p₁ R) (w : Od U) (w' : Od V) :
    -B ≤ co f κ e B L w w' ∧ co f κ e B L w w' ≤ L := ⟨cut_ge _ _ _, cut_le _ (by linarith [hr.hL, hr.hB])⟩

/-- functions of the cutoff by layers -/
theorem co_layers (h : Nest V B L f) {a : ℕ} {τ : ℤ} (hr : Room a U.card V.card B L κ e τ p₁ R) (g : ℤ → ℝ) (w : Od U) (w' : Od V) :
    g (co f κ e B L w w') = g 0 + ∑ l ∈ Ioc (-B) L, (g l - g (l - 1)) * (ii (f l (w.im (pI U κ l)) (w'.im (pO V e l))) - st l) := by
  have := telesc (J := co f κ e B L w w') hr.hB hr.hL (co_mem (f := f) hr w w').1 (co_mem hr w w').2 g
  rw [sub_eq_iff_eq_add'] at this
  refine this.trans ?_
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_Ioc.1 hl
  have e1 : (if l ≤ co f κ e B L w w' then (1 : ℝ) else 0) = ii (f l (w.im (pI U κ l)) (w'.im (pO V e l))) := by
    unfold ii; exact if_congr (co_iff h hr w w' hl'.1 hl'.2) rfl rfl
  rw [e1, mul_comm]

/-- a layer is bounded by the fourth power of the cutoff, and by its twelfth power -/
theorem err_le (h : Nest V B L f) {a : ℕ} {τ : ℤ} (hr : Room a U.card V.card B L κ e τ p₁ R) (k : ℕ) {l : ℤ} (h1 : -B < l) (h2 : l ≤ L) :
    err U V f κ e l * (1 + |(l : ℝ)|) ^ k ≤ E2 U V fun w w' => (2 * |(co f κ e B L w w' : ℝ)|) ^ k := by
  rw [err_def, mul_comm, ← E2_mul]
  refine E2_mono fun w w' => ?_
  have hc := co_iff h hr w w' h1 h2
  set T := co f κ e B L w w'
  have nn : 0 ≤ (2 * |(T : ℝ)|) ^ k := by positivity
  by_cases hT : l ≤ T <;> by_cases hl : l ≤ 0
  · rw [ii_true (hc.1 hT), st, if_pos hl]; simpa using nn
  · rw [ii_true (hc.1 hT), st, if_neg hl]
    have : (1 : ℝ) + |(l : ℝ)| ≤ 2 * |(T : ℝ)| := by
      have : 1 + |l| ≤ 2 * |T| := by rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega
      exact_mod_cast this
    have := pow_le_pow_left₀ (by positivity) this k
    simpa using this
  · rw [ii_false (fun hf => hT (hc.2 hf)), st, if_pos hl]
    have : (1 : ℝ) + |(l : ℝ)| ≤ 2 * |(T : ℝ)| := by
      have : 1 + |l| ≤ 2 * |T| := by rw [abs_of_nonpos hl, abs_of_neg (by omega)]; omega
      exact_mod_cast this
    have := pow_le_pow_left₀ (by positivity) this k
    simpa using this
  · rw [ii_false (fun hf => hT (hc.2 hf)), st, if_neg hl]; simpa using nn

theorem err_le_one (l : ℤ) : err U V f κ e l ≤ 1 := by
  rw [err_def, ← E2_const (U := U) (V := V) 1]
  exact E2_mono fun w w' => ii_sub_st_sq_le _ _

theorem err_nonneg (l : ℤ) : 0 ≤ err U V f κ e l := E2_nonneg fun _ _ => sq_nonneg _

theorem err_low (h : Nest V B L f) (hB : 0 ≤ B) {l : ℤ} (hl : l ≤ -B) : err U V f κ e l = 0 := by
  rw [err_def, ← E2_const (U := U) (V := V) 0]
  congr 1; funext w w'
  rw [ii_true (h.bot l _ _ hl), st, if_pos (by linarith)]; norm_num

theorem Nest.mono_side (h : Nest V B L f) {V' : Finset α} (hV : V' ⊆ V) : Nest V' B L f :=
  ⟨fun l X Y x y hx hy => h.step l X Y x y hx (hV hy), h.bot, h.top⟩

end Last
