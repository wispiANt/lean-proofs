module

public import BoundProof.First45.Fam
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

open Finset
namespace First45
variable {ι : Type*} {m : ℕ}

theorem separate (S : Set (Fin m → ℝ)) (hS : S.Nonempty) (hc : Convex ℝ S) {e : ℝ} (h : ∀ y ∈ S, ∃ a, y a ≤ e) :
    ∃ π : Fin m → ℝ, (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧ ∀ y ∈ S, ∑ a, π a * y a ≤ e := by
  let O : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Ioi e
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hOc : Convex ℝ O := convex_pi fun _ _ => convex_Ioi e
  have hd : Disjoint O S := by
    rw [Set.disjoint_left]
    intro y hy hyS
    obtain ⟨a, ha⟩ := h y hyS
    exact absurd (hy a (Set.mem_univ _)) (not_lt.mpr ha)
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_open hOc hO hc hd
  set c : Fin m → ℝ := fun a => f (Pi.single a 1) with hcdef
  have hf : ∀ y : Fin m → ℝ, f y = ∑ a, c a * y a := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' y]
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hneg : ∀ a, c a ≤ 0 := by
    intro a
    by_contra hn
    push Not at hn
    -- move far in direction `a`
    let y : ℝ → Fin m → ℝ := fun s => (fun _ => e+1) + s • Pi.single a 1
    have hy : ∀ s, 0 ≤ s → y s ∈ O := by
      intro s hs b _
      have : (0:ℝ) ≤ s * (Pi.single a (1:ℝ) : Fin m → ℝ) b := by
        refine mul_nonneg hs ?_
        by_cases hb : b = a
        · subst hb; simp
        · simp [Pi.single_eq_of_ne hb]
      have e1 : y s b = (e+1) + s * (Pi.single a (1:ℝ) : Fin m → ℝ) b := rfl
      change e < y s b
      rw [e1]; linarith
    have h3 : ∀ s, 0 ≤ s → f (fun _ => e+1) + s * c a < u := by
      intro s hs
      have := h1 _ (hy s hs)
      rwa [map_add, map_smul, smul_eq_mul] at this
    have h4 := h3 (max 0 ((u - f fun _ => e+1)/c a)) (le_max_left _ _)
    have h5 := mul_le_mul_of_nonneg_right (le_max_right 0 ((u - f fun _ => e+1)/c a)) hn.le
    rw [div_mul_cancel₀ _ hn.ne'] at h5
    linarith
  have hlim : e * ∑ a, c a ≤ u := by
    have h3 : ∀ s > 0, (e+s) * ∑ a, c a < u := by
      intro s hs
      have := h1 (fun _ => e+s) fun b _ => by change e < e+s; linarith
      rw [hf, ← sum_mul] at this; linarith
    have hs0 : ∑ a, c a ≤ 0 := sum_nonpos fun a _ => hneg a
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h4 := h3 (ε/(1 - ∑ a, c a)) (by apply div_pos hε; linarith)
    have h5 : ε/(1 - ∑ a, c a) * (-∑ a, c a) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hS0 : 0 < -∑ a, c a := by
    by_contra hn
    push Not at hn
    have hs0 : ∑ a, c a ≤ 0 := sum_nonpos fun a _ => hneg a
    have hz : ∀ a, c a = 0 := by
      have : ∑ a, -c a = 0 := by rw [sum_neg_distrib]; linarith
      intro a
      have := (sum_eq_zero_iff_of_nonneg fun a _ => by have := hneg a; linarith).mp this a (mem_univ a)
      linarith
    have h3 := h1 (fun _ => e+1) fun b _ => by change e < e+1; linarith
    obtain ⟨y, hy⟩ := hS
    have h4 := h2 y hy
    rw [hf] at h3 h4
    simp only [hz, zero_mul, sum_const_zero] at h3 h4
    linarith
  refine ⟨fun a => -c a / (-∑ a, c a), fun a => div_nonneg (by have := hneg a; linarith) hS0.le, ?_, fun y hy => ?_⟩
  · rw [← sum_div, sum_neg_distrib, div_self hS0.ne']
  · have h3 := h2 y hy
    rw [hf] at h3
    have gen : ∀ q : ℝ, ∑ a, -c a/q * y a = (-∑ a, c a * y a)/q := fun q => by
      rw [neg_div, sum_div, ← sum_neg_distrib]; exact sum_congr rfl fun a _ => by ring
    rw [gen, div_le_iff₀ hS0]
    linarith

/-- rounding a convex combination to an `r`-tuple -/
theorem tuple {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (v : κ → Fin m → ℝ) {b : ℝ}
    (hb : ∀ i a, |v i a| ≤ b) (r : ℕ) : ∃ f : Fin r → κ, ∀ a, r * ∑ i, w i * v i a - 2*Fintype.card κ*b ≤ ∑ k, v (f k) a := by
  classical
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [sum_of_isEmpty] at h1; exact zero_ne_one h1
  obtain ⟨i₀⟩ := hne
  set fl : κ → ℕ := fun i => ⌊r * w i⌋₊ with hfl
  have f1 : ∀ i, (fl i : ℝ) ≤ r * w i := fun i => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i))
  have f2 : ∀ i, r * w i < fl i + 1 := fun i => Nat.lt_floor_add_one _
  have f3 : ∑ i, fl i ≤ r := by
    have : ((∑ i, fl i : ℕ):ℝ) ≤ r := by
      push_cast
      calc _ ≤ ∑ i, r * w i := sum_le_sum fun i _ => f1 i
        _ = r := by rw [← mul_sum, h1, mul_one]
    exact_mod_cast this
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le f3
  have f4 : (q:ℝ) ≤ Fintype.card κ := by
    have h2 : (r:ℝ) = ∑ i, (fl i:ℝ) + q := by exact_mod_cast hq
    have h3 : (r:ℝ) = ∑ i, r * w i := by rw [← mul_sum, h1, mul_one]
    have h4 : ∑ i, r * w i ≤ ∑ i, ((fl i:ℝ)+1) := sum_le_sum fun i _ => (f2 i).le
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h4
    linarith
  let N : κ → ℕ := fun i => fl i + if i = i₀ then q else 0
  have hN : ∑ i, N i = r := by
    simp only [N, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; exact hq.symm
  have hcard : Fintype.card (Σ i, Fin (N i)) = r := by rw [Fintype.card_sigma]; simpa using hN
  let g := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun k => (g k).1, fun a => ?_⟩
  have h2 : ∑ k, v (g k).1 a = ∑ i, (N i:ℝ) * v i a := by
    rw [Equiv.sum_comp g (fun x => v x.1 a), Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => by simp
  rw [h2]
  have h3 : ∑ i, (N i:ℝ) * v i a = ∑ i, (fl i:ℝ) * v i a + q * v i₀ a := by
    simp only [N, Nat.cast_add, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => absurd (mem_univ _) h)]; simp
  rw [h3, mul_sum]
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb i₀ a)
  have h4 : ∑ i, r * (w i * v i a) - Fintype.card κ * b ≤ ∑ i, (fl i:ℝ) * v i a := by
    have : ∑ i, r * (w i * v i a) - Fintype.card κ * b = ∑ i, (r * (w i * v i a) - b) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [this]
    refine sum_le_sum fun i _ => ?_
    have a1 := f1 i; have a2 := f2 i
    have a3 := abs_le.mp (hb i a)
    have a4 : (r * w i - fl i) * v i a ≤ 1 * b := by
      calc _ ≤ (r * w i - fl i) * b := by apply mul_le_mul_of_nonneg_left a3.2; linarith
        _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hb0; linarith
    linarith
  have h5 : -(Fintype.card κ * b) ≤ q * v i₀ a := by
    have a3 := (abs_le.mp (hb i₀ a)).1
    have : (q:ℝ) * -b ≤ q * v i₀ a := mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg _)
    have : (q:ℝ) * b ≤ Fintype.card κ * b := mul_le_mul_of_nonneg_right f4 hb0
    linarith
  linarith

/-- **the dichotomy** -/
theorem dual (S : Finset ι) (hS : S.Nonempty) (v : ι → Fin m → ℝ) {b e : ℝ} (hb : ∀ i ∈ S, ∀ a, |v i a| ≤ b) (r : ℕ)
    (hr : 2*((m:ℝ)+1)*b < r*e/2) (h : ∀ f : Fin r → ι, (∀ k, f k ∈ S) → ∃ a, ∑ k, v (f k) a ≤ r*e/2) :
    ∃ π : Fin m → ℝ, (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧ ∀ i ∈ S, ∑ a, π a * v i a ≤ e := by
  classical
  obtain ⟨π, h1, h2, h3⟩ := separate (convexHull ℝ (v '' S)) (Set.Nonempty.convexHull (Set.Nonempty.image _ hS)) (convex_convexHull ℝ _) (e := e) (by
    intro y hy
    by_contra hn
    push Not at hn
    obtain ⟨κ, hκ, z, w, z1, z2, z3, z4, z5⟩ := eq_pos_convex_span_of_mem_convexHull hy
    have z1' : ∀ i, ∃ x ∈ S, v x = z i := fun i => z1 ⟨i, rfl⟩
    choose x hx1 hx2 using z1'
    have hκne : Nonempty κ := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [sum_of_isEmpty] at z4; exact zero_ne_one z4
    obtain ⟨f, hf⟩ := tuple w (fun i => (z3 i).le) z4 z (b := b) (fun i a => by rw [← hx2]; exact hb _ (hx1 i) a) r
    obtain ⟨a, ha⟩ := h (fun k => x (f k)) fun k => hx1 _
    have h5 := hf a
    simp only [hx2] at ha
    have hy : y a = ∑ i, w i * z i a := by rw [← z5]; simp
    rw [← hy] at h5
    have hcard : (Fintype.card κ:ℝ) ≤ m+1 := by
      have := AffineIndependent.card_le_finrank_succ z2
      have h6 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      rw [Module.finrank_fin_fun] at h6
      exact_mod_cast this.trans (by omega)
    obtain ⟨i₀⟩ := hκne
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb _ (hx1 i₀) a)
    have h7 : 2*(Fintype.card κ:ℝ)*b ≤ 2*((m:ℝ)+1)*b := by gcongr
    have h8 : (r:ℝ)*e ≤ r*y a := mul_le_mul_of_nonneg_left (hn a).le (Nat.cast_nonneg _)
    linarith)
  exact ⟨π, h1, h2, fun i hi => h3 _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)⟩

end First45
