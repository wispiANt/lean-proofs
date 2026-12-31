module

public import SparseSpec
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! Sparse regular fibers avoiding closed walks of length `k`.

Construction (deterministic once a sample is fixed; existence by exact counting):
a Cayley digraph on `ZMod p`, `p` prime, `x → y` iff `y - x ∈ S`. Its normalized
rectangle discrepancy is at most `p² · max_{ξ≠0} |Ŝ(ξ)| / |S|` (`cut_bound`). A closed
walk of length `k` is a `k`-term zero sum in `S` (with repetition). `S` is obtained from
a sample `s : Fin d → ZMod p` by deleting the first index of every zero-sum word and both
indices of every collision. A finite Hoeffding count and exact fibre counts show that
some sample has few deletions and uniformly small Fourier sums (`good_sample`). -/

open Finset ComplexConjugate

namespace YK3.SparseFourier

variable {p : ℕ} [NeZero p]

/-- The character `x ↦ e(ξ x / p)`. -/
noncomputable def chi (ξ x : ZMod p) : ℂ := ZMod.stdAddChar (ξ * x)

lemma chi_add (ξ x y : ZMod p) : chi ξ (x + y) = chi ξ x * chi ξ y := by
  simp [chi, mul_add, AddChar.map_add_eq_mul]

lemma norm_chi (ξ x : ZMod p) : ‖chi ξ x‖ = 1 := AddChar.norm_apply _ _

lemma conj_chi (ξ x : ZMod p) : conj (chi ξ x) = chi ξ (-x) := by
  simp [chi, ← AddChar.map_neg_eq_conj]

lemma sum_chi_left (x : ZMod p) :
    ∑ ξ : ZMod p, chi ξ x = if x = 0 then (p : ℂ) else 0 := by
  split_ifs with hx
  · simp [chi, hx]
  · have h : (ZMod.stdAddChar (N := p)).mulShift x ≠ 1 :=
      ZMod.isPrimitive_stdAddChar p hx
    have := AddChar.sum_eq_zero_of_ne_one h
    simpa [chi, AddChar.mulShift_apply, mul_comm] using this

lemma sum_chi_right {ξ : ZMod p} (hξ : ξ ≠ 0) : ∑ x : ZMod p, chi ξ x = 0 := by
  have h : (ZMod.stdAddChar (N := p)).mulShift ξ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p hξ
  simpa [chi, AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one h

/-- Parseval for an indicator. -/
lemma sum_norm_sq (B : Finset (ZMod p)) :
    ∑ ξ : ZMod p, ‖∑ b ∈ B, chi ξ b‖ ^ 2 = p * B.card := by
  have key : ∀ ξ, ((‖∑ b ∈ B, chi ξ b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b ∈ B, ∑ b' ∈ B, chi ξ (b - b') := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    rw [conj_chi, ← chi_add, sub_eq_add_neg]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key]
  rw [sum_comm]
  have : ∀ b ∈ B, ∑ ξ : ZMod p, ∑ b' ∈ B, chi ξ (b - b') = p := by
    intro b hb
    rw [sum_comm]
    simp_rw [sum_chi_left, sub_eq_zero]
    simp [hb]
  rw [sum_congr rfl this]
  simp [mul_comm]


lemma chi_zero_left (x : ZMod p) : chi 0 x = 1 := by simp [chi]

lemma chi_neg (ξ x : ZMod p) : chi ξ (-x) = chi (-ξ) x := by simp [chi]

/-- The centered indicator of `S`. -/
noncomputable def cen (S : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  (if x ∈ S then 1 else 0) - S.card / p

noncomputable def coef (S : Finset (ZMod p)) (ξ : ZMod p) : ℂ :=
  ∑ y, cen S y * chi ξ (-y)

lemma coef_zero (S : Finset (ZMod p)) : coef S 0 = 0 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [coef, chi_zero_left, mul_one, cen, sum_sub_distrib, sum_ite_mem, univ_inter,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hp, sub_self]

lemma coef_ne_zero (S : Finset (ZMod p)) {ξ : ZMod p} (hξ : ξ ≠ 0) :
    coef S ξ = ∑ s ∈ S, chi (-ξ) s := by
  have h0 : ∑ y : ZMod p, chi ξ (-y) = 0 := by
    rw [show (∑ y : ZMod p, chi ξ (-y)) = ∑ y : ZMod p, chi ξ y from
      Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)]
    exact sum_chi_right hξ
  simp only [coef, cen, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_mem,
    univ_inter, ← mul_sum, chi_neg, sum_chi_right (neg_ne_zero.2 hξ), mul_zero, sub_zero]

lemma inversion (S A B : Finset (ZMod p)) :
    (p : ℂ) * ∑ a ∈ A, ∑ b ∈ B, cen S (b - a) =
      ∑ ξ, coef S ξ * (∑ a ∈ A, chi ξ (-a)) * ∑ b ∈ B, chi ξ b := by
  have pt : ∀ a b : ZMod p, (p : ℂ) * cen S (b - a) =
      ∑ y, ∑ ξ, cen S y * chi ξ (-y) * chi ξ (-a) * chi ξ b := by
    intro a b
    have : ∀ y, ∑ ξ, cen S y * chi ξ (-y) * chi ξ (-a) * chi ξ b =
        cen S y * (if b - a - y = 0 then (p : ℂ) else 0) := by
      intro y
      rw [← sum_chi_left, mul_sum]
      refine sum_congr rfl fun ξ _ => ?_
      rw [mul_assoc, mul_assoc, ← chi_add, ← chi_add]
      ring_nf
    simp_rw [this, sub_eq_zero, eq_comm (a := b - a)]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  simp_rw [mul_sum, pt, coef, sum_mul]
  rw [sum_comm (s := A), sum_comm (s := (univ : Finset (ZMod p))) (t := B)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := (univ : Finset (ZMod p))) (t := A)]
  refine sum_congr rfl fun a _ => ?_
  exact sum_comm

/-- Rectangle discrepancy of a Cayley digraph is controlled by its largest
nontrivial Fourier coefficient. -/
theorem cut_bound (S : Finset (ZMod p)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ ξ ≠ 0, ‖∑ s ∈ S, chi ξ s‖ ≤ M) (A B : Finset (ZMod p)) :
    |∑ a ∈ A, ∑ b ∈ B, ((if b - a ∈ S then (1 : ℝ) else 0) - S.card / p)| ≤ M * p := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have cast : ((∑ a ∈ A, ∑ b ∈ B, ((if b - a ∈ S then (1 : ℝ) else 0) - S.card / p) : ℝ) : ℂ)
      = ∑ a ∈ A, ∑ b ∈ B, cen S (b - a) := by
    push_cast [cen]
    simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero]
  have hG : ∀ ξ, ‖coef S ξ‖ ≤ M := by
    intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ, coef_zero, hM0]
    · rw [coef_ne_zero S hξ]; exact hM _ (neg_ne_zero.2 hξ)
  have hα : ∀ ξ, ‖∑ a ∈ A, chi ξ (-a)‖ = ‖∑ a ∈ A, chi ξ a‖ := by
    intro ξ
    rw [← RCLike.norm_conj, map_sum]
    simp_rw [conj_chi, neg_neg]
  have main : ‖(p : ℂ) * ∑ a ∈ A, ∑ b ∈ B, cen S (b - a)‖ ≤ M * (p * (A.card + B.card) / 2) := by
    rw [inversion]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ξ, ‖coef S ξ * (∑ a ∈ A, chi ξ (-a)) * ∑ b ∈ B, chi ξ b‖
        ≤ ∑ ξ, M * ((‖∑ a ∈ A, chi ξ a‖ ^ 2 + ‖∑ b ∈ B, chi ξ b‖ ^ 2) / 2) := by
          refine sum_le_sum fun ξ _ => ?_
          rw [norm_mul, norm_mul, hα, mul_assoc]
          refine mul_le_mul (hG ξ) ?_ (by positivity) hM0
          nlinarith [sq_nonneg (‖∑ a ∈ A, chi ξ a‖ - ‖∑ b ∈ B, chi ξ b‖)]
      _ = M * (p * (A.card + B.card) / 2) := by
          rw [← mul_sum, ← sum_div, sum_add_distrib, sum_norm_sq, sum_norm_sq]; ring
  rw [norm_mul, ← cast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at main
  have hA : (A.card : ℝ) ≤ p := by exact_mod_cast (card_le_univ A).trans_eq (ZMod.card p)
  have hB : (B.card : ℝ) ≤ p := by exact_mod_cast (card_le_univ B).trans_eq (ZMod.card p)
  have : (p : ℝ) * |∑ a ∈ A, ∑ b ∈ B, ((if b - a ∈ S then (1 : ℝ) else 0) - S.card / p)|
      ≤ p * (M * p) := main.trans (by
        have h2 : (p : ℝ) * (A.card + B.card) / 2 ≤ p * p := by nlinarith
        calc M * (p * (A.card + B.card) / 2) ≤ M * (p * p) := mul_le_mul_of_nonneg_left h2 hM0
          _ = p * (M * p) := by ring)
  exact le_of_mul_le_mul_left this hp

end YK3.SparseFourier

namespace YK3.SparseCount

/-- Exponential moment bound by counting: an exact finite Hoeffding estimate. -/
lemma tail_count {α : Type*} [Fintype α] (u : α → ℝ) (hu : ∀ x, |u x| ≤ 1)
    (h0 : ∑ x, u x = 0) (d : ℕ) (a l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ((univ.filter fun s : Fin d → α => a ≤ ∑ i, u (s i)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ d * Real.exp (l ^ 2 * d - l * a) := by
  classical
  have step1 : ((univ.filter fun s : Fin d → α => a ≤ ∑ i, u (s i)).card : ℝ) ≤
      ∑ s : Fin d → α, Real.exp (-(l * a)) * ∏ i, Real.exp (l * u (s i)) := by
    rw [Finset.natCast_card_filter]
    refine sum_le_sum fun s _ => ?_
    rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum]
    split_ifs with h
    · exact Real.one_le_exp (by nlinarith)
    · exact (Real.exp_pos _).le
  have step2 : ∑ s : Fin d → α, Real.exp (-(l * a)) * ∏ i, Real.exp (l * u (s i)) =
      Real.exp (-(l * a)) * (∑ x, Real.exp (l * u x)) ^ d := by
    rw [← mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun (_ : Fin d) x => Real.exp (l * u x)), prod_const, card_univ,
      Fintype.card_fin]
  have step3 : ∑ x, Real.exp (l * u x) ≤ Fintype.card α * Real.exp (l ^ 2) := by
    calc ∑ x, Real.exp (l * u x) ≤ ∑ x, (1 + l * u x + l ^ 2) := by
          refine sum_le_sum fun x _ => ?_
          have hx : |l * u x| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hl0]; nlinarith [hu x, abs_nonneg (u x)]
          have := Real.abs_exp_sub_one_sub_id_le hx
          have hsq : (l * u x) ^ 2 ≤ l ^ 2 := by
            have h1 : u x ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (u x), hu x]
            rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg l)]
          linarith [(abs_le.mp this).2]
      _ = Fintype.card α * (1 + l ^ 2) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0]; simp; ring
      _ ≤ Fintype.card α * Real.exp (l ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (l ^ 2)])
            (Nat.cast_nonneg _)
  rw [step2] at step1
  refine step1.trans ?_
  calc Real.exp (-(l * a)) * (∑ x, Real.exp (l * u x)) ^ d
      ≤ Real.exp (-(l * a)) * (Fintype.card α * Real.exp (l ^ 2)) ^ d := by
        gcongr
    _ = (Fintype.card α : ℝ) ^ d * Real.exp (l ^ 2 * d - l * a) := by
        rw [mul_pow, ← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add]; ring_nf

/-- All fibres of a surjective additive map onto `ZMod p` have the same size. -/
lemma fiber_card {p : ℕ} [NeZero p] {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (φ : G →+ ZMod p) (hφ : Function.Surjective φ) :
    (univ.filter fun x => φ x = 0).card * p = Fintype.card G := by
  have each : ∀ z : ZMod p, (univ.filter fun x => φ x = z).card =
      (univ.filter fun x => φ x = 0).card := by
    intro z
    obtain ⟨w, hw⟩ := hφ z
    refine card_nbij' (· - w) (· + w) ?_ ?_ ?_ ?_
    · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [map_sub, hx, hw, sub_self]
    · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [map_add, hx, hw, zero_add]
    · intro x _; simp
    · intro x _; simp
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := univ) (f := φ)
    (fun _ _ => mem_univ _)
  rw [card_univ] at h
  rw [h, sum_congr rfl fun z _ => each z]
  simp [ZMod.card, mul_comm]


open SparseFourier

variable {p : ℕ} [hp : Fact p.Prime]

lemma swap_count {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop) [DecidableRel P] :
    ∑ x, (univ.filter (P x)).card = ∑ y, (univ.filter fun x => P x y).card := by
  simp only [card_filter]; exact sum_comm

/-- The sum along an index word, as an additive map. -/
def tupleHom {d k : ℕ} (m : Fin k → Fin d) : (Fin d → ZMod p) →+ ZMod p where
  toFun s := ∑ j, s (m j)
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

lemma tupleHom_surj {d k : ℕ} (hk : 0 < k) (hkp : k < p) (m : Fin k → Fin d) :
    Function.Surjective (tupleHom (p := p) m) := by
  intro z
  set i0 := m ⟨0, hk⟩
  set c := (univ.filter fun j => m j = i0).card
  have hc1 : 1 ≤ c := card_pos.2 ⟨⟨0, hk⟩, by simp [i0]⟩
  have hck : c ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)
  have hc : (c : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd hc1 h; omega
  refine ⟨Pi.single i0 (z / c), ?_⟩
  have : ∀ u : ZMod p, tupleHom m (Pi.single i0 u) = c * u := by
    intro u
    simp only [tupleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [this, mul_div_cancel₀ _ hc]

def pairHom {d : ℕ} (i j : Fin d) : (Fin d → ZMod p) →+ ZMod p where
  toFun s := s i - s j
  map_zero' := by simp
  map_add' x y := by simp; ring

lemma pairHom_surj {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    Function.Surjective (pairHom (p := p) i j) := by
  intro z
  refine ⟨Pi.single i z, ?_⟩
  simp [pairHom, h.symm]

lemma card_space (d : ℕ) : Fintype.card (Fin d → ZMod p) = p ^ d := by simp [ZMod.card]

lemma sum_tuples {d k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (∑ s : Fin d → ZMod p, (univ.filter fun m : Fin k → Fin d => ∑ j, s (m j) = 0).card) * p
      = d ^ k * p ^ d := by
  rw [swap_count (fun (s : Fin d → ZMod p) (m : Fin k → Fin d) => ∑ j, s (m j) = 0), sum_mul]
  have : ∀ m : Fin k → Fin d,
      (univ.filter fun s : Fin d → ZMod p => ∑ j, s (m j) = 0).card * p = p ^ d := by
    intro m
    rw [← card_space d]
    exact fiber_card (p := p) (tupleHom m) (tupleHom_surj hk hkp m)
  rw [sum_congr rfl fun m _ => this m]
  simp

lemma sum_pairs (d : ℕ) :
    (∑ s : Fin d → ZMod p,
      (univ.filter fun ij : Fin d × Fin d => ij.1 ≠ ij.2 ∧ s ij.1 = s ij.2).card) * p
      ≤ d ^ 2 * p ^ d := by
  rw [swap_count (fun (s : Fin d → ZMod p) (ij : Fin d × Fin d) => ij.1 ≠ ij.2 ∧ s ij.1 = s ij.2),
    sum_mul]
  have : ∀ ij : Fin d × Fin d,
      (univ.filter fun s : Fin d → ZMod p => ij.1 ≠ ij.2 ∧ s ij.1 = s ij.2).card * p ≤ p ^ d := by
    rintro ⟨i, j⟩
    by_cases h : i = j
    · simp [h]
    · rw [← card_space d]
      refine le_of_eq ?_
      rw [← fiber_card (p := p) (pairHom i j) (pairHom_surj h)]
      congr 2
      ext s
      simp [pairHom, h, sub_eq_zero]
  refine (sum_le_sum fun ij _ => this ij).trans ?_
  simp [sq]

/-- Indices to delete: the first index of every zero-sum word, and both indices of a collision. -/
def badIdx {d k : ℕ} (hk : 0 < k) (s : Fin d → ZMod p) : Finset (Fin d) :=
  (univ.filter fun m : Fin k → Fin d => ∑ j, s (m j) = 0).image (fun m => m ⟨0, hk⟩) ∪
    (univ.filter fun ij : Fin d × Fin d => ij.1 ≠ ij.2 ∧ s ij.1 = s ij.2).image Prod.fst

lemma fourier_tail {ξ : ZMod p} (hξ : ξ ≠ 0) (d : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 4) :
    ((univ.filter fun s : Fin d → ZMod p => δ * d < ‖∑ i, chi ξ (s i)‖).card : ℝ) ≤
      4 * (p : ℝ) ^ d * Real.exp (-(δ ^ 2 * d / 16)) := by
  set a := δ * d / 2
  have hre : ∀ x : ZMod p, |(chi ξ x).re| ≤ 1 := fun x =>
    (Complex.abs_re_le_norm _).trans_eq (norm_chi ξ x)
  have him : ∀ x : ZMod p, |(chi ξ x).im| ≤ 1 := fun x =>
    (Complex.abs_im_le_norm _).trans_eq (norm_chi ξ x)
  have s0 : ∑ x : ZMod p, chi ξ x = 0 := sum_chi_right hξ
  have sre : ∑ x : ZMod p, (chi ξ x).re = 0 := by rw [← Complex.re_sum, s0]; simp
  have sim : ∑ x : ZMod p, (chi ξ x).im = 0 := by rw [← Complex.im_sum, s0]; simp
  have T : ∀ u : ZMod p → ℝ, (∀ x, |u x| ≤ 1) → ∑ x, u x = 0 →
      ((univ.filter fun s : Fin d → ZMod p => a ≤ ∑ i, u (s i)).card : ℝ) ≤
        (p : ℝ) ^ d * Real.exp (-(δ ^ 2 * d / 16)) := by
    intro u hu h0
    have := tail_count u hu h0 d a (δ / 4) (by linarith) (by linarith)
    rw [ZMod.card] at this
    refine this.trans_eq ?_
    congr 2; simp only [a]; ring
  have sub : (univ.filter fun s : Fin d → ZMod p => δ * d < ‖∑ i, chi ξ (s i)‖) ⊆
      ((univ.filter fun s : Fin d → ZMod p => a ≤ ∑ i, (chi ξ (s i)).re) ∪
        univ.filter fun s : Fin d → ZMod p => a ≤ ∑ i, -(chi ξ (s i)).re) ∪
      ((univ.filter fun s : Fin d → ZMod p => a ≤ ∑ i, (chi ξ (s i)).im) ∪
        univ.filter fun s : Fin d → ZMod p => a ≤ ∑ i, -(chi ξ (s i)).im) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and, mem_union, sum_neg_distrib] at hs ⊢
    have h := (hs.trans_le (Complex.norm_le_abs_re_add_abs_im _))
    rw [Complex.re_sum, Complex.im_sum] at h
    by_cases h1 : a ≤ |∑ i, (chi ξ (s i)).re|
    · left; rcases le_abs'.1 h1 with h2 | h2
      · right; linarith
      · left; exact h2
    · right
      have h1' : a ≤ |∑ i, (chi ξ (s i)).im| := by simp only [a] at h1 ⊢; linarith
      rcases le_abs'.1 h1' with h2 | h2
      · right; linarith
      · left; exact h2
  refine (Nat.cast_le.2 (card_le_card sub)).trans ?_
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
  push_cast
  refine (add_le_add (Nat.cast_le.2 (card_union_le _ _)) (Nat.cast_le.2 (card_union_le _ _))).trans ?_
  push_cast
  have e1 := T _ hre sre
  have e2 := T (fun x => -(chi ξ x).re) (fun x => by simpa using hre x) (by simp [sre])
  have e3 := T _ him sim
  have e4 := T (fun x => -(chi ξ x).im) (fun x => by simpa using him x) (by simp [sim])
  linarith

lemma card_badIdx {d k : ℕ} (hk : 0 < k) (s : Fin d → ZMod p) :
    (badIdx hk s).card ≤ (univ.filter fun m : Fin k → Fin d => ∑ j, s (m j) = 0).card +
      (univ.filter fun ij : Fin d × Fin d => ij.1 ≠ ij.2 ∧ s ij.1 = s ij.2).card :=
  (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

/-- Some outcome has few deleted indices and all nontrivial Fourier sums small. -/
theorem good_sample {d k : ℕ} (hk : 0 < k) (hkp : k < p) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (h1 : 2 * ((d : ℝ) ^ k + d ^ 2) < δ * d * p)
    (h2 : 8 * (p : ℝ) * Real.exp (-(δ ^ 2 * d / 16)) < 1) :
    ∃ s : Fin d → ZMod p, ((badIdx hk s).card : ℝ) ≤ δ * d ∧
      ∀ ξ ≠ 0, ‖∑ i, chi ξ (s i)‖ ≤ δ * d := by
  set B1 := univ.filter fun s : Fin d → ZMod p => δ * d < (badIdx hk s).card
  set B2 := (univ.erase (0 : ZMod p)).biUnion fun ξ =>
    univ.filter fun s : Fin d → ZMod p => δ * d < ‖∑ i, chi ξ (s i)‖
  have hpd : (0 : ℝ) < (p : ℝ) ^ d := by
    have := hp.out.pos; positivity
  have hpos : 0 < δ * d * p := lt_of_le_of_lt (by positivity) h1
  -- Markov for the deleted indices
  have hT := sum_tuples (p := p) (d := d) hk hkp
  have hC := sum_pairs (p := p) d
  have hsum : (p : ℝ) * ∑ s : Fin d → ZMod p, ((badIdx hk s).card : ℝ) ≤
      ((d : ℝ) ^ k + d ^ 2) * p ^ d := by
    have : ∑ s : Fin d → ZMod p, (badIdx hk s).card * p ≤ (d ^ k + d ^ 2) * p ^ d := by
      calc ∑ s : Fin d → ZMod p, (badIdx hk s).card * p
          ≤ ∑ s : Fin d → ZMod p,
              ((univ.filter fun m : Fin k → Fin d => ∑ j, s (m j) = 0).card +
              (univ.filter fun ij : Fin d × Fin d => ij.1 ≠ ij.2 ∧ s ij.1 = s ij.2).card) * p :=
            sum_le_sum fun s _ => Nat.mul_le_mul_right _ (card_badIdx hk s)
        _ = _ := by rw [← sum_mul, sum_add_distrib, add_mul]
        _ ≤ _ := by rw [add_mul, ← hT]; exact Nat.add_le_add_left hC _
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this
    rw [mul_sum]; simpa [mul_comm] using this
  have hB1 : (B1.card : ℝ) * 2 < (p : ℝ) ^ d := by
    have m1 : (B1.card : ℝ) * (δ * d) ≤ ∑ s : Fin d → ZMod p, ((badIdx hk s).card : ℝ) := by
      calc (B1.card : ℝ) * (δ * d) = ∑ s ∈ B1, δ * d := by simp [mul_comm]
        _ ≤ ∑ s ∈ B1, ((badIdx hk s).card : ℝ) := sum_le_sum fun s hs => by
            simp only [B1, mem_filter] at hs; exact hs.2.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    have : (B1.card : ℝ) * 2 * (δ * d * p) < (p : ℝ) ^ d * (δ * d * p) := by
      nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  have hB2 : (B2.card : ℝ) * 2 < (p : ℝ) ^ d := by
    have c1 : (B2.card : ℝ) ≤ ∑ ξ ∈ univ.erase (0 : ZMod p),
        ((univ.filter fun s : Fin d → ZMod p => δ * d < ‖∑ i, chi ξ (s i)‖).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have c2 : (B2.card : ℝ) ≤ p * (4 * (p : ℝ) ^ d * Real.exp (-(δ ^ 2 * d / 16))) := by
      refine c1.trans ((sum_le_sum fun ξ hξ =>
        fourier_tail (ne_of_mem_erase hξ) d hδ0.le (by linarith)).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      have hc : ((univ.erase (0 : ZMod p)).card : ℝ) ≤ p := by
        have := card_erase_le (s := (univ : Finset (ZMod p))) (a := 0)
        rw [card_univ, ZMod.card] at this
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    nlinarith
  have hunion : ((B1 ∪ B2).card : ℝ) < Fintype.card (Fin d → ZMod p) := by
    rw [card_space]; push_cast
    have := (Nat.cast_le (α := ℝ)).2 (card_union_le B1 B2)
    push_cast at this
    linarith
  obtain ⟨s, -, hs⟩ := exists_mem_notMem_of_card_lt_card (s := B1 ∪ B2) (t := univ)
    (by rw [card_univ]; exact_mod_cast hunion)
  refine ⟨s, ?_, ?_⟩
  · by_contra h
    exact hs (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by linarith⟩))
  · intro ξ hξ
    by_contra h
    exact hs (mem_union_right _ (mem_biUnion.2 ⟨ξ, mem_erase.2 ⟨hξ, mem_univ _⟩,
      mem_filter.2 ⟨mem_univ _, by linarith⟩⟩))

end YK3.SparseCount

namespace YK3.SparseBuild
open SparseFourier SparseCount

variable {p : ℕ} [hp : Fact p.Prime]

/-- The coordinate equivalence `Fin p ≃ ZMod p`. -/
noncomputable abbrev ev (p : ℕ) [NeZero p] : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv

/-- The Cayley digraph of `S`, normalized by its density. -/
noncomputable abbrev cayley (S : Finset (ZMod p)) (hS : 0 < S.card) : Fiber where
  t := p
  pos := hp.out.pos
  graph := ⟨fun i j => ev p j - ev p i ∈ S⟩
  q := (S.card : ℚ) / p
  qpos := div_pos (by exact_mod_cast hS) (by exact_mod_cast hp.out.pos)

lemma cayley_density (S : Finset (ZMod p)) (hS : 0 < S.card) (z : Fin p × Fin p) :
    (cayley S hS).density z = if ev p z.2 - ev p z.1 ∈ S then (p : ℝ) / S.card else 0 := by
  unfold Fiber.density
  by_cases h : ev p z.2 - ev p z.1 ∈ S
  · have h' : (cayley S hS).graph.Adj z.1 z.2 := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp
  · have h' : ¬ (cayley S hS).graph.Adj z.1 z.2 := h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

lemma row_sum (S : Finset (ZMod p)) (hS : 0 < S.card) (a : ZMod p) :
    ∑ y : ZMod p, (if y - a ∈ S then (p : ℝ) / S.card else 0) = p := by
  have hS' : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [show (∑ y : ZMod p, (if y - a ∈ S then (p : ℝ) / S.card else 0)) =
      ∑ y : ZMod p, (if y ∈ S then (p : ℝ) / S.card else 0) from
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

lemma col_sum (S : Finset (ZMod p)) (hS : 0 < S.card) (b : ZMod p) :
    ∑ y : ZMod p, (if b - y ∈ S then (p : ℝ) / S.card else 0) = p := by
  have hS' : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [show (∑ y : ZMod p, (if b - y ∈ S then (p : ℝ) / S.card else 0)) =
      ∑ y : ZMod p, (if y ∈ S then (p : ℝ) / S.card else 0) from
    Fintype.sum_equiv (Equiv.subLeft b) _ _ (fun _ => rfl)]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

theorem cayley_regular (S : Finset (ZMod p)) (hS : 0 < S.card) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ ξ ≠ 0, ‖∑ s ∈ S, chi ξ s‖ ≤ ε * S.card) : (cayley S hS).Regular ε := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS
  have tp : (cayley S hS).t = p := rfl
  refine ⟨?_, ?_, ?_⟩
  · classical
    intro P Q
    set A := ((univ : Finset (Fin p)).filter P).map (ev p).toEmbedding
    set B := ((univ : Finset (Fin p)).filter Q).map (ev p).toEmbedding
    have key : Cut.rect (fun z => (cayley S hS).density z - 1) P Q =
        (p / S.card) * ∑ a ∈ A, ∑ b ∈ B,
          ((if b - a ∈ S then (1 : ℝ) else 0) - S.card / p) := by
      unfold Cut.rect
      rw [Fintype.sum_prod_type, mul_sum]
      simp only [A, B, sum_map, Equiv.coe_toEmbedding, sum_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : P i
      · simp only [hi, true_and, ite_true]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : Q j
        · simp only [hj, ite_true, cayley_density]
          split_ifs <;> field_simp
          ring
        · simp [hj]
      · simp [hi]
    rw [key, abs_mul, abs_of_pos (div_pos hp0 hS0)]
    have := cut_bound S (ε * S.card) (by positivity) hM A B
    have hcard : (Fintype.card (Fin (cayley S hS).t × Fin (cayley S hS).t) : ℝ) = p * p := by
      simp
    rw [hcard]
    calc p / S.card * |∑ a ∈ A, ∑ b ∈ B, ((if b - a ∈ S then (1 : ℝ) else 0) - S.card / p)|
        ≤ p / S.card * (ε * S.card * p) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε * (p * p) := by field_simp
  · intro i
    show ∑ j : Fin p, (cayley S hS).density (i, j) ≤ 2 * (p : ℝ)
    simp only [cayley_density]
    rw [Fintype.sum_equiv (ev p) _ (fun y => if y - ev p i ∈ S then (p : ℝ) / S.card else 0)
      (fun _ => rfl), row_sum S hS]
    linarith
  · intro j
    show ∑ i : Fin p, (cayley S hS).density (i, j) ≤ 2 * (p : ℝ)
    simp only [cayley_density]
    rw [Fintype.sum_equiv (ev p) _ (fun y => if ev p j - y ∈ S then (p : ℝ) / S.card else 0)
      (fun _ => rfl), col_sum S hS]
    linarith

theorem cayley_avoids (S : Finset (ZMod p)) (hS : 0 < S.card) (k : ℕ)
    (hz : ∀ x : Fin k → ZMod p, (∀ j, x j ∈ S) → ∑ j, x j ≠ 0) : (cayley S hS).Avoids k := by
  intro a ha
  apply hz (fun i => ev p (a (finRotate k i)) - ev p (a i)) (fun i => ha i)
  rw [sum_sub_distrib, Equiv.sum_comp (finRotate k) (fun i => ev p (a i)), sub_self]

end YK3.SparseBuild

namespace YK3.SparseBuild
open SparseFourier SparseCount

/-- Explicit parameters: a large sample size and a Bertrand prime above the deletion threshold. -/
lemma params (k : ℕ) (hk : 3 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ d p : ℕ, p.Prime ∧ k < p ∧ 2 * ((d : ℝ) ^ k + d ^ 2) < δ * d * p ∧
      8 * (p : ℝ) * Real.exp (-(δ ^ 2 * d / 16)) < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set C : ℝ := 4 / δ + 1 + (m + 1 : ℕ)
  set r : ℝ := (δ ^ 2 / 16) ^ (m + 1)
  have hC : 0 < C := by positivity
  have hr : 0 < r := by positivity
  have hfac : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨d, hd⟩ := exists_nat_gt (16 * C * (m + 1).factorial / r)
  have hdpos : (0 : ℝ) < d := lt_of_le_of_lt (by positivity) hd
  have hd1 : (1 : ℝ) ≤ d := by
    have : 0 < d := by exact_mod_cast hdpos
    exact_mod_cast this
  set X : ℝ := 4 * (d : ℝ) ^ m / δ
  have hX : 0 ≤ X := by positivity
  set N := ⌈X⌉₊ + (m + 1)
  obtain ⟨p, hpr, hNp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have hpX : X < p := by
    have h1 : X ≤ ⌈X⌉₊ := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) < p := by exact_mod_cast (show ⌈X⌉₊ < p by omega)
    linarith
  have hdm : (1 : ℝ) ≤ (d : ℝ) ^ m := one_le_pow₀ hd1
  have hpup : (p : ℝ) ≤ 2 * (d : ℝ) ^ m * C := by
    have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX
    have h2 : (p : ℝ) ≤ 2 * (⌈X⌉₊ + (m + 1 : ℕ)) := by exact_mod_cast hp2
    have h3 : (1 : ℝ) + (m + 1 : ℕ) ≤ (d : ℝ) ^ m * (1 + (m + 1 : ℕ)) := by
      nlinarith [show (0 : ℝ) ≤ (m + 1 : ℕ) from Nat.cast_nonneg _]
    have h4 : X = (d : ℝ) ^ m * (4 / δ) := by simp only [X]; ring
    simp only [C]; nlinarith
  refine ⟨d, p, hpr, by omega, ?_, ?_⟩
  · have hsq : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (m + 1) := pow_le_pow_right₀ hd1 (by omega)
    have : δ * d * X = 4 * (d : ℝ) ^ (m + 1) := by
      simp only [X]; field_simp; ring
    have hlt : δ * d * X < δ * d * p := mul_lt_mul_of_pos_left hpX (by positivity)
    linarith
  · set y := δ ^ 2 * d / 16
    have hy : 0 ≤ y := by positivity
    have hexp := Real.pow_div_factorial_le_exp y hy (m + 1)
    have hyk : y ^ (m + 1) = r * (d : ℝ) ^ m * d := by
      simp only [y, r]; ring
    have hrd : 16 * C * (m + 1).factorial < r * d := by
      rw [div_lt_iff₀ hr] at hd; linarith [mul_comm (d : ℝ) r]
    have key : 8 * (p : ℝ) < Real.exp y := by
      refine lt_of_lt_of_le ?_ hexp
      rw [hyk, lt_div_iff₀ hfac]
      have : 16 * C * (m + 1).factorial * (d : ℝ) ^ m < r * d * (d : ℝ) ^ m :=
        mul_lt_mul_of_pos_right hrd (by positivity)
      nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact key

end YK3.SparseBuild

namespace YK3
open SparseFourier SparseCount SparseBuild

/-- Sparse regular fibers with no closed walk of length `k`. -/
theorem sparse_supply (k : ℕ) (hk : 3 ≤ k) : SparseSupply k := by
  intro ε hε
  set δ := min (ε / 4) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨d, p, hpr, hkp, h1, h2⟩ := params k hk hδ0
  have : Fact p.Prime := ⟨hpr⟩
  have hk0 : 0 < k := by omega
  obtain ⟨s, hR, hF⟩ := good_sample hk0 hkp hδ0 hδ1 h1 h2
  set R := badIdx hk0 s
  set S := (univ \ R).image s
  have hd0 : (0 : ℝ) < d := by
    have hpos : 0 < δ * d * p := lt_of_le_of_lt (by positivity) h1
    rcases (Nat.cast_nonneg (α := ℝ) d).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos; simp at hpos
  have inj : Set.InjOn s ↑(univ \ R) := by
    intro i hi j _ hij
    by_contra hne
    have : i ∈ R := mem_union_right _ (mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, hne, hij⟩, rfl⟩)
    exact (mem_sdiff.1 (mem_coe.1 hi)).2 this
  have hcard : (S.card : ℝ) = d - R.card := by
    rw [card_image_of_injOn inj, card_univ_sdiff, Fintype.card_fin,
      Nat.cast_sub ((card_le_univ R).trans_eq (Fintype.card_fin d))]
  have hSge : (d : ℝ) / 2 ≤ S.card := by rw [hcard]; nlinarith
  have hSpos : 0 < S.card := by
    have : (0 : ℝ) < S.card := by linarith
    exact_mod_cast this
  have hM : ∀ ξ ≠ 0, ‖∑ x ∈ S, chi ξ x‖ ≤ ε * S.card := by
    intro ξ hξ
    rw [sum_image inj]
    have hsplit := sum_sdiff (f := fun i => chi ξ (s i)) (subset_univ R)
    rw [← eq_sub_iff_add_eq] at hsplit
    rw [hsplit]
    have hRn : ‖∑ i ∈ R, chi ξ (s i)‖ ≤ R.card := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_chi]
    calc ‖∑ i, chi ξ (s i) - ∑ i ∈ R, chi ξ (s i)‖
        ≤ ‖∑ i, chi ξ (s i)‖ + ‖∑ i ∈ R, chi ξ (s i)‖ := norm_sub_le _ _
      _ ≤ δ * d + δ * d := add_le_add (hF ξ hξ) (hRn.trans hR)
      _ ≤ ε * S.card := by nlinarith
  have hz : ∀ x : Fin k → ZMod p, (∀ j, x j ∈ S) → ∑ j, x j ≠ 0 := by
    intro x hx hsum
    choose m hm using fun j => mem_image.1 (hx j)
    have hm0 : m ⟨0, hk0⟩ ∈ R := mem_union_left _ (mem_image.2 ⟨m, mem_filter.2 ⟨mem_univ _,
      by simp only [fun j => (hm j).2]; exact hsum⟩, rfl⟩)
    exact (mem_sdiff.1 (hm ⟨0, hk0⟩).1).2 hm0
  exact ⟨cayley S hSpos, cayley_regular S hSpos hε.le hM, cayley_avoids S hSpos k hz⟩

end YK3
