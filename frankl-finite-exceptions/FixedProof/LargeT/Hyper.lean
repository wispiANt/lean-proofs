module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace LargeT

theorem root3 {x : ℝ} (hx : 0 ≤ x) : ∃ y, 0 ≤ y ∧ y ^ 3 = x :=
  ⟨x ^ ((3:ℕ):ℝ)⁻¹, Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx (by norm_num)⟩

theorem root4 {x : ℝ} (hx : 0 ≤ x) : ∃ y, 0 ≤ y ∧ y ^ 4 = x :=
  ⟨x ^ ((4:ℕ):ℝ)⁻¹, Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx (by norm_num)⟩

theorem poly12 {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    3 * (u ^ 6 + 2 * u ^ 3 * z ^ 3 + 3 * z ^ 6) ^ 2 ≤ 4 * (u ^ 4 + 2 * z ^ 4) ^ 3 := by
  have h : 0 ≤ (u - z) ^ 2 * (u ^ 10 + 3 * u ^ 8 * z ^ 2 + 5 * u ^ 6 * z ^ 4 + u ^ 4 * z ^ 6 + 15 * u ^ 2 * z ^ 8 + 5 * z ^ 10 +
      2 * u ^ 5 * z * ((u ^ 2 - 2 * z ^ 2) ^ 2 + z ^ 4) + 2 * u * z ^ 5 * (4 * (u ^ 2 - z ^ 2) ^ 2 + z ^ 4)) := by positivity
  have e : 4 * (u ^ 4 + 2 * z ^ 4) ^ 3 - 3 * (u ^ 6 + 2 * u ^ 3 * z ^ 3 + 3 * z ^ 6) ^ 2 =
      (u - z) ^ 2 * (u ^ 10 + 3 * u ^ 8 * z ^ 2 + 5 * u ^ 6 * z ^ 4 + u ^ 4 * z ^ 6 + 15 * u ^ 2 * z ^ 8 + 5 * z ^ 10 +
      2 * u ^ 5 * z * ((u ^ 2 - 2 * z ^ 2) ^ 2 + z ^ 4) + 2 * u * z ^ 5 * (4 * (u ^ 2 - z ^ 2) ^ 2 + z ^ 4)) := by ring
  linarith

theorem bit_third {u z x y : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    ((u ^ 3 * y + z ^ 3 * x + z ^ 3 * y) / 3) ^ 4 ≤ ((u ^ 4 + 2 * z ^ 4) / 3) ^ 3 * ((x ^ 2 + 2 * y ^ 2) / 3) ^ 2 := by
  have h1 : ((u ^ 3 * y + z ^ 3 * x + z ^ 3 * y) / 3) ^ 2 ≤
      (u ^ 6 + 2 * u ^ 3 * z ^ 3 + 3 * z ^ 6) / 6 * ((x ^ 2 + 2 * y ^ 2) / 3) := by
    have h : 0 ≤ ((u ^ 3 + z ^ 3) * x - 2 * z ^ 3 * y) ^ 2 := sq_nonneg _
    nlinarith
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 := poly12 hu hz
  calc _ = (((u ^ 3 * y + z ^ 3 * x + z ^ 3 * y) / 3) ^ 2) ^ 2 := by ring
    _ ≤ _ := h2
    _ = (3 * (u ^ 6 + 2 * u ^ 3 * z ^ 3 + 3 * z ^ 6) ^ 2) * (((x ^ 2 + 2 * y ^ 2) / 3) ^ 2 / 108) := by ring
    _ ≤ (4 * (u ^ 4 + 2 * z ^ 4) ^ 3) * (((x ^ 2 + 2 * y ^ 2) / 3) ^ 2 / 108) := by gcongr
    _ = _ := by ring

/-- the inequality for one label -/
theorem one_bit {p u z x y : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 3) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    (p * (u ^ 3 * y) + p * (z ^ 3 * x) + (1 - 2 * p) * (z ^ 3 * y)) ^ 4 ≤
      (p * u ^ 4 + (1 - p) * z ^ 4) ^ 3 * (p * x ^ 2 + (1 - p) * y ^ 2) ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = 3 * p := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by linarith
  have q1 : 0 ≤ 1 - q := by linarith
  obtain ⟨v, v0, hv⟩ := root3 (show 0 ≤ q * u ^ 3 + (1 - q) * z ^ 3 by positivity)
  have key : ∀ s : ℝ, 0 ≤ s → v ^ 4 + 4 / 3 * v * (s ^ 3 - v ^ 3) ≤ s ^ 4 := fun s hs => by
    have : 0 ≤ (s - v) ^ 2 * (3 * s ^ 2 + 2 * s * v + v ^ 2) := by positivity
    linarith
  have hv4 : v ^ 4 ≤ q * u ^ 4 + (1 - q) * z ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left (key u hu) q0
    have h2 := mul_le_mul_of_nonneg_left (key z hz) q1
    have h3 : q * (4 / 3 * v * (u ^ 3 - v ^ 3)) + (1 - q) * (4 / 3 * v * (z ^ 3 - v ^ 3)) = 0 := by
      rw [show q * (4 / 3 * v * (u ^ 3 - v ^ 3)) + (1 - q) * (4 / 3 * v * (z ^ 3 - v ^ 3)) =
        4 / 3 * v * ((q * u ^ 3 + (1 - q) * z ^ 3) - v ^ 3) by ring, ← hv]; ring
    linarith
  have hx2 : (q * x + (1 - q) * y) ^ 2 ≤ q * x ^ 2 + (1 - q) * y ^ 2 := by
    have : 0 ≤ q * (1 - q) * (x - y) ^ 2 := by positivity
    linarith
  have h := bit_third (x := q * x + (1 - q) * y) (y := y) v0 hz
  calc _ = ((v ^ 3 * y + z ^ 3 * (q * x + (1 - q) * y) + z ^ 3 * y) / 3) ^ 4 := by rw [hv, hq]; ring
    _ ≤ _ := h
    _ ≤ ((q * u ^ 4 + (1 - q) * z ^ 4 + 2 * z ^ 4) / 3) ^ 3 * ((q * x ^ 2 + (1 - q) * y ^ 2 + 2 * y ^ 2) / 3) ^ 2 := by gcongr
    _ = _ := by rw [hq]; ring

/-- the class of colour `i` -/
def cl {r n : ℕ} (χ : Fin n → Fin r) (i : Fin r) : Finset ℕ := (range n).filter fun x => ∃ h : x < n, χ ⟨x, h⟩ = i

variable {r n : ℕ}

theorem mem_cl {χ : Fin n → Fin r} {i : Fin r} {x : ℕ} : x ∈ cl χ i ↔ ∃ h : x < n, χ ⟨x, h⟩ = i := by
  unfold cl; rw [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem cl_sub (χ : Fin n → Fin r) (i : Fin r) : cl χ i ⊆ range n := filter_subset _ _

theorem cl_snoc (χ : Fin n → Fin r) (c i : Fin r) :
    cl (Fin.snoc (α := fun _ => Fin r) χ c) i = if c = i then insert n (cl χ i) else cl χ i := by
  ext x
  have h1 : x ∈ cl (Fin.snoc (α := fun _ => Fin r) χ c) i ↔ (x ∈ cl χ i ∨ (x = n ∧ c = i)) := by
    rw [mem_cl, mem_cl]
    constructor
    · rintro ⟨h, h2⟩
      rcases Nat.lt_or_ge x n with h3 | h3
      · left; refine ⟨h3, ?_⟩
        rw [← h2]; exact (Fin.snoc_castSucc (α := fun _ => Fin r) c χ ⟨x, h3⟩).symm
      · have : x = n := by omega
        subst this
        right; refine ⟨rfl, ?_⟩
        rw [← h2]; exact (Fin.snoc_last (α := fun _ => Fin r) c χ).symm
    · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
      · refine ⟨by omega, ?_⟩
        rw [← h2]; exact Fin.snoc_castSucc (α := fun _ => Fin r) c χ ⟨x, h⟩
      · subst h; refine ⟨by omega, ?_⟩
        rw [← h2]; exact Fin.snoc_last (α := fun _ => Fin r) c χ
  rw [h1]
  split
  · next h => rw [mem_insert]; tauto
  · next h => tauto

/-- expectation over a uniform colouring of `n` labels by `r` colours -/
noncomputable def Ex (r n : ℕ) (H : (Fin n → Fin r) → ℝ) : ℝ := (∑ χ, H χ) / r ^ n

theorem Ex_succ (H : (Fin (n+1) → Fin r) → ℝ) :
    Ex r (n+1) H = (∑ c : Fin r, Ex r n fun χ => H (Fin.snoc (α := fun _ => Fin r) χ c)) / r := by
  unfold Ex
  rw [← sum_div, div_div, ← pow_succ, ← (Fin.snocEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  rfl

theorem Ex_nonneg {H : (Fin n → Fin r) → ℝ} (h : ∀ χ, 0 ≤ H χ) : 0 ≤ Ex r n H :=
  div_nonneg (sum_nonneg fun χ _ => h χ) (by positivity)

theorem Ex_mono {H H' : (Fin n → Fin r) → ℝ} (h : ∀ χ, H χ ≤ H' χ) : Ex r n H ≤ Ex r n H' := by
  unfold Ex; gcongr with χ; exact h χ

theorem Ex_sum {ι : Type*} (s : Finset ι) (H : ι → (Fin n → Fin r) → ℝ) :
    Ex r n (fun χ => ∑ i ∈ s, H i χ) = ∑ i ∈ s, Ex r n (H i) := by
  unfold Ex; rw [sum_comm, sum_div]

theorem Ex_one (hr : 0 < r) : Ex r n (fun _ => 1) = 1 := by
  have : (0:ℝ) < r := by exact_mod_cast hr
  unfold Ex; rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; exact div_self (by positivity)

theorem Ex_mul (x : ℝ) (H : (Fin n → Fin r) → ℝ) : Ex r n (fun χ => x * H χ) = x * Ex r n H := by
  unfold Ex; rw [← mul_sum, mul_div_assoc]

/-- one class -/
theorem Ex_succ1 (hr : 1 ≤ r) (i : Fin r) (f : Finset ℕ → ℝ) :
    Ex r (n+1) (fun χ => f (cl χ i)) = 1 / r * Ex r n (fun χ => f (insert n (cl χ i))) +
      (1 - 1 / r) * Ex r n (fun χ => f (cl χ i)) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  rw [Ex_succ, ← add_sum_erase univ _ (mem_univ i),
    sum_congr (s₁ := univ.erase i) rfl (g := fun _ => Ex r n fun χ => f (cl χ i))
      (fun c hc => by simp only [cl_snoc, ne_of_mem_erase hc, ite_false])]
  simp only [cl_snoc, ite_true]
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hr]
  push_cast; field_simp

/-- two classes -/
theorem Ex_succ2 (hr : 2 ≤ r) {i l : Fin r} (hil : i ≠ l) (f g : Finset ℕ → ℝ) :
    Ex r (n+1) (fun χ => f (cl χ i) * g (cl χ l)) =
      1 / r * Ex r n (fun χ => f (insert n (cl χ i)) * g (cl χ l)) +
      1 / r * Ex r n (fun χ => f (cl χ i) * g (insert n (cl χ l))) +
      (1 - 2 * (1 / r)) * Ex r n (fun χ => f (cl χ i) * g (cl χ l)) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hl : l ∈ univ.erase i := mem_erase.mpr ⟨hil.symm, mem_univ _⟩
  rw [Ex_succ, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase _ _ hl,
    sum_congr (s₁ := (univ.erase i).erase l) rfl (g := fun _ => Ex r n fun χ => f (cl χ i) * g (cl χ l))
      (fun c hc => by
        have h1 := ne_of_mem_erase hc
        have h2 := ne_of_mem_erase (mem_of_mem_erase hc)
        simp only [cl_snoc, h1, h2, ite_false])]
  simp only [cl_snoc, ite_true, hil, hil.symm, ite_false]
  rw [sum_const, card_erase_of_mem hl, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.sub_sub, Nat.cast_sub hr]
  push_cast; field_simp; ring

theorem hyper_norm (hr : 3 ≤ r) {i l : Fin r} (hil : i ≠ l) (n : ℕ) : ∀ (φ g : Finset ℕ → ℝ), (∀ A, 0 ≤ φ A) → (∀ A, 0 ≤ g A) →
    Ex r n (fun χ => φ (cl χ i) ^ 3 * g (cl χ l)) ^ 4 ≤
      Ex r n (fun χ => φ (cl χ i) ^ 4) ^ 3 * Ex r n (fun χ => g (cl χ l) ^ 2) ^ 2 := by
  have hr0 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have p0 : (0:ℝ) ≤ 1 / r := by positivity
  have p1 : (1:ℝ) / r ≤ 1 / 3 := by gcongr
  induction n with
  | zero =>
    intro φ g _ _
    unfold Ex
    simp only [univ_unique, sum_singleton, pow_zero, div_one]
    exact le_of_eq (by ring)
  | succ n ih =>
    intro φ g hφ hg
    rw [Ex_succ2 (by omega) hil (fun A => φ A ^ 3) g, Ex_succ1 (by omega) i (fun A => φ A ^ 4),
      Ex_succ1 (by omega) l (fun A => g A ^ 2)]
    have h1 := ih (fun A => φ (insert n A)) g (fun _ => hφ _) hg
    have h2 := ih φ (fun A => g (insert n A)) hφ (fun _ => hg _)
    have h3 := ih φ g hφ hg
    obtain ⟨u, u0, hu⟩ := root4 (Ex_nonneg (H := fun χ : Fin n → Fin r => φ (insert n (cl χ i)) ^ 4) fun _ => by positivity)
    obtain ⟨z, z0, hz⟩ := root4 (Ex_nonneg (H := fun χ : Fin n → Fin r => φ (cl χ i) ^ 4) fun _ => by positivity)
    obtain ⟨x, x0, hx⟩ : ∃ x, 0 ≤ x ∧ x ^ 2 = Ex r n fun χ => g (insert n (cl χ l)) ^ 2 :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (Ex_nonneg fun _ => by positivity)⟩
    obtain ⟨y, y0, hy⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = Ex r n fun χ => g (cl χ l) ^ 2 :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (Ex_nonneg fun _ => by positivity)⟩
    simp only [← hu, ← hz, ← hx, ← hy] at h1 h2 h3 ⊢
    have root : ∀ {T u y : ℝ}, 0 ≤ u → 0 ≤ y → T ^ 4 ≤ (u ^ 4) ^ 3 * (y ^ 2) ^ 2 → T ≤ u ^ 3 * y := fun {T u y} hu hy h => by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (h.trans (le_of_eq (by ring)))
    have h1 := root u0 y0 h1
    have h2 := root z0 x0 h2
    have h3 := root z0 y0 h3
    refine le_trans (pow_le_pow_left₀ ?_ ?_ 4) (one_bit p0 p1 u0 z0)
    · have := fun (A B : (Fin n → Fin r) → Finset ℕ) => Ex_nonneg (H := fun χ => φ (A χ) ^ 3 * g (B χ)) fun χ =>
        mul_nonneg (pow_nonneg (hφ _) 3) (hg _)
      have a1 := this (fun χ => insert n (cl χ i)) (fun χ => cl χ l)
      have a2 := this (fun χ => cl χ i) (fun χ => insert n (cl χ l))
      have a3 := this (fun χ => cl χ i) (fun χ => cl χ l)
      exact add_nonneg (add_nonneg (mul_nonneg p0 a1) (mul_nonneg p0 a2)) (mul_nonneg (by linarith) a3)
    · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 p0) (mul_le_mul_of_nonneg_left h2 p0))
        (mul_le_mul_of_nonneg_left h3 (by linarith))

/-- `E f(X) g(Y) ≤ (E f)^(3/4) (E g)^(1/2)` for two classes `X, Y` and `0 ≤ f, g ≤ 1` -/
theorem hyper (hr : 3 ≤ r) {i l : Fin r} (hil : i ≠ l) (n : ℕ) (f g : Finset ℕ → ℝ) (hf : ∀ A, 0 ≤ f A ∧ f A ≤ 1)
    (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) :
    Ex r n (fun χ => f (cl χ i) * g (cl χ l)) ^ 4 ≤ Ex r n (fun χ => f (cl χ i)) ^ 3 * Ex r n (fun χ => g (cl χ l)) ^ 2 := by
  choose φ hφ hφ3 using fun A => root3 (hf A).1
  have hφ1 : ∀ A, φ A ≤ 1 := fun A => by
    by_contra h; push Not at h
    have : 1 < φ A ^ 3 := one_lt_pow₀ h (by norm_num)
    rw [hφ3] at this; linarith [(hf A).2]
  have h := hyper_norm hr hil n φ g hφ fun A => (hg A).1
  simp only [hφ3] at h
  refine h.trans ?_
  have h1 : Ex r n (fun χ => φ (cl χ i) ^ 4) ≤ Ex r n (fun χ => f (cl χ i)) := Ex_mono fun χ => by
    rw [← hφ3, pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (hφ _) _) (hφ1 _)
  have h2 : Ex r n (fun χ => g (cl χ l) ^ 2) ≤ Ex r n (fun χ => g (cl χ l)) := Ex_mono fun χ => by
    rw [sq]; exact mul_le_of_le_one_right (hg _).1 (hg _).2
  have h3 : 0 ≤ Ex r n (fun χ => φ (cl χ i) ^ 4) := Ex_nonneg fun χ => pow_nonneg (hφ _) _
  have h4 : 0 ≤ Ex r n (fun χ => g (cl χ l) ^ 2) := Ex_nonneg fun χ => by positivity
  exact mul_le_mul (pow_le_pow_left₀ h3 h1 _) (pow_le_pow_left₀ h4 h2 _) (pow_nonneg h4 _) (pow_nonneg (h3.trans h1) _)

end LargeT
