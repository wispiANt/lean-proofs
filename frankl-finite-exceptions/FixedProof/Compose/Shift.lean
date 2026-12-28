module

public import FixedProof.Compose.Two

@[expose] public section

/-! The steps of the list of a middle row at the start `J`, for the blocks of the rows. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}

/-- the row of an inside position -/
def rowI (r K : ℕ) (hr : 0 < r) (q : Fin M) : Fin r := ⟨min (q.val / K) (r - 1), by omega⟩
/-- the row of an outside position -/
def rowO (r : ℕ) (e : ℕ → ℕ) (hr : 0 < r) (q : Fin M') : Fin r :=
  ⟨((range (r - 1)).filter fun i => E e (i + 1) ≤ (q.val : ℤ)).card, by have := card_filter_le (range (r - 1)) fun i => E e (i + 1) ≤ (q.val : ℤ); rw [card_range] at this; omega⟩

/-- the direction of a row -/
def ev {r : ℕ} (i : Fin r) : Fin r → ℝ := Pi.single i 1

theorem ev_norm {r : ℕ} (i : Fin r) : ‖ev i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j; unfold ev; rw [Pi.single_apply]; split <;> simp

theorem ev_sub {r : ℕ} (i j : Fin r) : ‖ev i - ev j‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k; unfold ev; rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]; split <;> split <;> simp

theorem rowI_eq (hr : 0 < r) (hK : 0 < K) {a : ℕ} (ha : a < r) {q : Fin M} (h1 : a * K ≤ q.val) (h2 : a + 1 < r → q.val < a * K + K) :
    rowI r K hr q = ⟨a, ha⟩ := by
  unfold rowI; rw [Fin.mk.injEq]
  have h3 : a ≤ q.val / K := (Nat.le_div_iff_mul_le hK).mpr h1
  by_cases h : a + 1 < r
  · have h4 : q.val / K < a + 1 := (Nat.div_lt_iff_lt_mul hK).mpr (by rw [add_mul, one_mul]; exact h2 h)
    omega
  · omega

theorem rowO_eq (hr : 0 < r) {a : ℕ} (ha : a < r) {q : Fin M'} (h1 : E e a ≤ q.val) (h2 : a + 1 < r → (q.val : ℤ) < E e (a + 1)) :
    rowO r e hr q = ⟨a, ha⟩ := by
  unfold rowO; rw [Fin.mk.injEq]
  conv_rhs => rw [← card_range a]
  congr 1; ext i
  rw [mem_filter, mem_range, mem_range]
  constructor
  · rintro ⟨h3, h4⟩
    by_contra h5
    have := E_mono e (show a + 1 ≤ i + 1 by omega)
    have := h2 (by omega); omega
  · intro h; have := E_mono e (show i + 1 ≤ a by omega); exact ⟨by omega, by omega⟩

/-- the constant of one step -/
noncomputable def kst (r : ℕ) (A s : ℝ) (N : ℕ) : ℝ := 300 * (1 + A) ^ 2 * (1 + s) * (1 / ((1 / (4 * r ^ 2) : ℝ) ^ 5 * N))

theorem kst_nonneg {A s : ℝ} (hs : 0 ≤ s) (N : ℕ) : 0 ≤ kst r A s N := by unfold kst; positivity

section
variable (z : Sizes M M' r K B L e) {A s : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
include z hs hA

theorem step_in (hr : 0 < r) (hbig : 32 * (r : ℝ) ^ 4 ≤ M) {d : Fin M → ℝ} (hm : Mom d s) (hd : ∀ x, |d x| ≤ A / √M) {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 2 ≤ r) {j l : ℤ}
    (hj1 : -(a * B : ℤ) < j) (hj2 : j ≤ a * L) (hl1 : -(B : ℤ) < l) (hl2 : l ≤ L) :
    Step1 d (fun q => ev (rowI r K hr q)) (iv M 0 (a * K + j)) (iv M (a * K + j) (a * K + j + K + l)) (iv M (a * K + (j - 1)) (a * K + (j - 1) + K + l)) (kst r A s M) := by
  classical
  intro H C x0 φ ψ hH
  have a1 := z.rB; have a2 := z.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := a + 1) (by omega); have a4 := z.LB; have a5 := z.BK
  have a6 := Sizes.mulB (r := r) (B := B) (a := a) (by omega); have a7 := z.mulL (a := a) (by omega)
  have a8 : ((a + 1 : ℕ) : ℤ) * K = a * K + K := by push_cast; ring
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have b1 : (K : ℤ) ≤ a * K := by
    have : (1 : ℤ) * K ≤ a * K := by gcongr; exact_mod_cast h1
    linarith
  have b4 : ((r - 1 : ℕ) : ℤ) * K = r * K - K := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have b5 : (a : ℤ) * B + 2 * B ≤ r * B := by
    have : ((a : ℤ) + 2) * B ≤ r * B := by gcongr; exact_mod_cast h2
    linarith
  have b3 : (0 : ℤ) ≤ a * B := by positivity
  have hK : 0 < K := by omega
  set P := iv M 0 (a * K + j) with hP
  set Q := iv M (a * K + j) (a * K + j + K + l) with hQ
  have dPQ : Disjoint P Q := disjoint_left.mpr fun x h h' => by rw [hP, mem_iv] at h; rw [hQ, mem_iv] at h'; omega
  have M0 : 0 < M := by omega
  set u₀ : Fin M := ⟨(a * K + j - 1).toNat, by omega⟩ with hu₀
  set f : Fin M := ⟨(a * K + j + K + l - 1).toNat, by omega⟩ with hf
  have hQ₁ : iv M (a * K + (j - 1)) (a * K + (j - 1) + K + l) = insert u₀ (Q.erase f) := by
    ext x; rw [mem_insert, mem_erase, hQ, mem_iv, mem_iv, Ne, Fin.ext_iff, Fin.ext_iff]; simp only [hu₀, hf]; omega
  set X := iv M 0 (K - r * B) with hX
  set Y := iv M (a * K + B) (a * K + K - r * B) with hY
  set Z := iv M (r * K - K + 2 * B) M with hZ
  have cX : (X.card : ℤ) = K - r * B := by rw [hX, card_iv le_rfl (by omega) (by omega)]; ring
  have cY : (Y.card : ℤ) = K - r * B - B := by rw [hY, card_iv (by omega) (by omega) (by omega)]; ring
  have cZ : (Z.card : ℤ) = K - 2 * B + 1 := by rw [hZ, card_iv (by omega) (by omega) le_rfl]; omega
  have hp : (0 : ℝ) < 1 / (4 * r ^ 2) := by have : (0 : ℝ) < r := by exact_mod_cast hr
                                            positivity
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast z.hr
  have MR : (M : ℝ) = r * K + 1 := by exact_mod_cast a2
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- the sizes of the classes
  have size : (1 / (4 * r ^ 2) : ℝ) * M ≤ K - r * B - B := by
    have h3 : ((r : ℝ) + 2) * (B + r) ≤ K := by exact_mod_cast z.hK
    have h4 : ((r : ℝ) + 2) * (K - r * B - B) ≥ K := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ r by linarith) (show (0 : ℝ) ≤ r by linarith)]
    have h5 : (1 / (4 * r ^ 2) : ℝ) * M * (r + 2) ≤ K := by
      rw [MR, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ r - 3 by linarith) (show (0 : ℝ) ≤ K - 1 by linarith), mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ r - 3 by linarith) (show (0 : ℝ) ≤ r by linarith)) (show (0 : ℝ) ≤ K by linarith)]
    nlinarith
  have B0 : (0 : ℝ) ≤ B := by positivity
  have cXr : (X.card : ℝ) = K - r * B := by exact_mod_cast cX
  have cYr : (Y.card : ℝ) = K - r * B - B := by exact_mod_cast cY
  have cZr : (Z.card : ℝ) = K - 2 * B + 1 := by exact_mod_cast cZ
  obtain ⟨M₁, t, X', Y', hC, hM₁⟩ := Cls.of (κ := fun q => ev (rowI r K hr q)) (P := P) (Q := Q) hp M0 (X := X) (Y := Y) (Z := Z)
    (fun x h => by rw [hX, mem_iv] at h; rw [hP, mem_iv]; omega) (fun x h => by rw [hY, mem_iv] at h; rw [hQ, mem_iv]; omega) dPQ
    (disjoint_left.mpr fun x h h' => by rw [hZ, mem_iv] at h; rw [hP, mem_iv] at h'; omega)
    (disjoint_left.mpr fun x h h' => by rw [hZ, mem_iv] at h; rw [hQ, mem_iv] at h'; omega)
    (by rw [cXr]; linarith) (by rw [cYr]; exact size) (by rw [cZr]; nlinarith)
    (α := ev ⟨0, hr⟩) (β := ev ⟨a, by omega⟩) (γ := ev ⟨r - 1, by omega⟩)
    (fun q h => by rw [hX, mem_iv] at h; rw [rowI_eq hr hK hr (by omega) (by intro; rw [zero_mul, zero_add]; omega)])
    (fun q h => by rw [hY, mem_iv] at h; rw [rowI_eq hr hK (a := a) (by omega) (by zify; omega) (by intro; zify; omega)])
    (fun q h => by rw [hZ, mem_iv] at h; rw [rowI_eq hr hK (a := r - 1) (by omega) (by zify; rw [Nat.cast_sub (by omega)] at b4 ⊢; push_cast at b4 ⊢; omega) (by omega)])
    (ev_sub _ _) (j := ⟨a, by omega⟩)
    (by unfold ev; rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)]; ring)
    (by unfold ev; rw [Pi.sub_apply, Pi.single_eq_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega), Pi.single_eq_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)]; ring)
  have big : 2 ≤ (1 / (4 * r ^ 2) : ℝ) * M₁ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM₁ hp.le)
    have : (0 : ℝ) < r := by linarith
    rw [← mul_assoc, show (1 / (4 * r ^ 2) : ℝ) * (1 / (4 * r ^ 2)) = 1 / (16 * r ^ 4) by field_simp; norm_num, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have key := stepIn hC dPQ hM₁ big hs hA hm hd M0 (fun q => ev_norm _) hH (e := f) (u₀ := u₀) (φ := φ) (ψ := ψ)
    (by rw [hQ, mem_iv]; simp only [hf]; omega) (by rw [hP, mem_iv]; simp only [hu₀]; omega) x0
  rw [hQ₁]
  refine key.trans_eq ?_
  unfold kst; ring

theorem step_out (hr : 0 < r) (hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i) {d' : Fin M' → ℝ} (hm : Mom d' s) (hd : ∀ x, |d' x| ≤ A / √M') {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 2 ≤ r) {j l : ℤ}
    (hj1 : -(a * B : ℤ) < j) (hj2 : j ≤ a * L) (hl1 : -(B : ℤ) < l) (hl2 : l ≤ L) :
    Step1 d' (fun q => ev (rowO r e hr q)) (iv M' 0 (E e a - j)) (iv M' (E e a - j) (E e a - j + e a - l)) (iv M' (E e a - (j - 1)) (E e a - (j - 1) + e a - l)) (kst r A s M') := by
  classical
  intro H C x0 φ ψ hH
  have a4 := z.LB; have a5 := z.re (i := a) (by omega); have a5' := z.re (i := r - 1) (by omega)
  have a6 := Sizes.mulB (r := r) (B := B) (a := a) (by omega); have a7 := z.mulL (a := a) (by omega)
  have a8 := E_mono e (show a + 1 ≤ r - 1 by omega); have a9 := z.last; have b0 := z.hM'
  rw [E_succ] at a8
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have b2 := E_mono e (show 1 ≤ a by omega); rw [E_succ, E_zero] at b2
  have b3 := z.re (i := 0) (by omega)
  have b4 : (0 : ℤ) ≤ a * B := by positivity
  have b5 : (a : ℤ) * B + 2 * B ≤ r * B := by
    have : ((a : ℤ) + 2) * B ≤ r * B := by gcongr; exact_mod_cast h2
    linarith
  have M0 : 0 < M' := by omega
  set P := iv M' 0 (E e a - j) with hP
  set Q := iv M' (E e a - j) (E e a - j + e a - l) with hQ
  set f : Fin M' := ⟨(E e a - j).toNat, by omega⟩ with hf
  set u : Fin M' := ⟨(E e a - j + e a - l).toNat, by omega⟩ with hu
  have hQ₁ : iv M' (E e a - (j - 1)) (E e a - (j - 1) + e a - l) = insert u (Q.erase f) := by
    ext x; rw [mem_insert, mem_erase, hQ, mem_iv, mem_iv, Ne, Fin.ext_iff, Fin.ext_iff]; simp only [hu, hf]; omega
  set Z := iv M' (E e (r - 1) + r * B) M' with hZ
  have cQ : (Q.card : ℤ) = e a - l := by rw [hQ, card_iv (by omega) (by omega) (by omega)]; ring
  have cZ : (Z.card : ℤ) = e (r - 1) - 1 - r * B := by rw [hZ, card_iv (by omega) (by omega) le_rfl]; omega
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast z.hr
  have hp : (0 : ℝ) < 1 / (4 * r ^ 2) := by positivity
  have B0 : (0 : ℝ) ≤ B := by positivity
  have size : ∀ i < r, (1 / (4 * r ^ 2) : ℝ) * M' ≤ e i - r * B - B - 1 := fun i hi => by
    have h3 : ((r : ℝ) + 2) * (B + r) ≤ e i := by exact_mod_cast z.he i hi
    have h4 := hbal i hi
    have e0 : (0 : ℝ) ≤ e i := by positivity
    have h5 : ((r : ℝ) + 2) * (e i - r * B - B - 1) ≥ e i := by nlinarith
    have h6 : (1 / (4 * r ^ 2) : ℝ) * M' * (r + 2) ≤ e i := by
      rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (M' : ℝ) * (r + 2) ≤ 2 * r * e i * (r + 2) := by gcongr
      nlinarith [mul_nonneg (mul_nonneg e0 (show (0 : ℝ) ≤ r by linarith)) (show (0 : ℝ) ≤ r - 2 by linarith)]
    nlinarith
  have cQr : (Q.card : ℝ) = e a - l := by exact_mod_cast cQ
  have cZr : (Z.card : ℝ) = e (r - 1) - 1 - r * B := by exact_mod_cast cZ
  have lB : (l : ℝ) ≤ B := by exact_mod_cast hl2.trans (Int.ofNat_le.mpr a4)
  have p1 : (1 / (4 * r ^ 2) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have key := stepOut (κ := fun q => ev (rowO r e hr q)) (P := P) (Q := Q) (e := f) (u := u) (Z := Q) (Z' := Z) (φ := φ) (ψ := ψ) hs hA hm hd M0 hp p1 (fun q => ev_norm _) hH.bw
    (by rw [hQ, mem_iv]; simp only [hf]; omega) (by rw [hP, mem_iv]; simp only [hf]; omega) (by rw [hQ, mem_iv]; simp only [hu]; omega) (by rw [hP, mem_iv]; simp only [hu]; omega)
    (by rw [cQr]; have := size a (by omega); nlinarith) (by rw [cZr]; have := size (r - 1) (by omega); linarith)
    (fun w h => ⟨h, by rw [hQ, mem_iv] at h; rw [hP, mem_iv]; omega⟩) (fun w h => by rw [hZ, mem_iv] at h; rw [hQ, hP, mem_iv, mem_iv]; omega) x0
  rw [hQ₁]
  refine key.trans_eq ?_
  unfold kst; ring
end

end Last.Comp
