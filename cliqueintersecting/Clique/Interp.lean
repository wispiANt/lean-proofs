module
public import Clique.InterpRaw
public import Clique.InterpEnd
@[expose] public section
noncomputable section
open Finset
namespace Clique

private lemma gap_bound {a b x y N c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hN : 0 < N)
    (ha' : a ≤ N/x) (ha'' : N/x ≤ a+1)
    (hb' : b ≤ N/y) (hb'' : N/y ≤ b+1)
    (hxy : 1 ≤ |x-y|) (herr : x*y ≤ (1-c)*N) :
    1 / a ≠ 1 / b ∧
    c * |(Lagrange.basisDivisor (1/a) (1/b)).eval 0| * |x-y| ≤ y := by
  have hd : |N/x - N/y| = N * |x-y| / (x*y) := by
    rw [show N/x - N/y = N * (y-x) / (x*y) by field_simp,
      abs_div, abs_mul, abs_of_pos hN, abs_of_pos (mul_pos hx hy), abs_sub_comm]
  have he : 1 ≤ (1-c)*|N/x - N/y| := by
    rw [hd, ← mul_div_assoc, le_div_iff₀ (mul_pos hx hy), one_mul, ← mul_assoc]
    exact herr.trans (le_mul_of_one_le_right ((mul_pos hx hy).le.trans herr) hxy)
  have hf : |N/x - N/y| ≤ |a-b|+1 := by
    apply abs_le.mpr
    constructor
    · linarith [neg_le_abs (a-b)]
    · linarith [le_abs_self (a-b)]
  have hg : c * |N/x - N/y| ≤ |a-b| := by linarith only [he, hf]
  have hp : 0 < |a-b| :=
    lt_of_lt_of_le (mul_pos hc (by rw [hd]; exact div_pos (mul_pos hN (by linarith)) (mul_pos hx hy))) hg
  have hn : a-b ≠ 0 := abs_pos.mp hp
  have hi : 1/a ≠ 1/b := by simpa using (sub_ne_zero.mp hn)
  refine ⟨hi, ?_⟩
  have hj : (Lagrange.basisDivisor (1/a) (1/b)).eval 0 = a/(a-b) := by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hk := sub_ne_zero.mpr hi
    have hk' : b-a ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
    field_simp
    ring
  rw [hj, abs_div, abs_of_pos ha, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ hp]
  calc
    _ ≤ c * (N/x) * |x-y| := by gcongr
    _ = y * (c * |N/x - N/y|) := by rw [hd]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hy.le

theorem interpolation (L : ℕ) (hL : 4 ≤ L) :
    ∃ (a : Fin L → ℕ) (w : Fin L → ℝ),
      (∀ i, L^6 ≤ a i ∧ a i ≤ L^8) ∧ (∑ i, |w i|) ≤ 4 * (L:ℝ) ∧
      ∀ p : Polynomial ℝ, p.degree < (L : WithBot ℕ) →
        ∑ i, w i * p.eval (1 / (a i : ℝ)) = p.eval 0 := by
  let d := fun i : Fin L => (i.val + 1)^2
  let a := fun i => L^8 / d i
  let v := fun i => 1 / (a i : ℝ)
  let w := fun j => (Lagrange.basis univ v j).eval 0
  let c := 1 - 1 / (2*(L:ℝ))
  have h : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hl : 0 < L := by omega
  have hl' : 0 < (L:ℝ) := by positivity
  have hc : 0 < c := by unfold c; field_simp; linarith
  have hd (i) : 0 < d i := by unfold d; positivity
  have hd' (i) : d i ≤ L^2 := Nat.pow_le_pow_left i.isLt _
  have rangeA (i) : L^6 ≤ a i ∧ a i ≤ L^8 := by
    refine ⟨(Nat.le_div_iff_mul_le (hd i)).mpr ?_, Nat.div_le_self _ _⟩
    exact (Nat.mul_le_mul_left _ (hd' i)).trans_eq (pow_add L 6 2).symm
  have ha (i) : 0 < (a i:ℝ) := by exact_mod_cast (pow_pos hl 6).trans_le (rangeA i).1
  have hdR (i) : 0 < (d i:ℝ) := by exact_mod_cast hd i
  have ha' (i) : (a i:ℝ) ≤ (L:ℝ)^8/d i := by
    rw [le_div_iff₀ (hdR i)]
    exact_mod_cast Nat.div_mul_le_self (L^8) (d i)
  have ha'' (i) : (L:ℝ)^8/d i ≤ (a i:ℝ)+1 := by
    rw [div_le_iff₀ (hdR i)]
    have ht : L^8 ≤ (a i+1)*d i := by
      unfold a
      rw [add_mul, one_mul, mul_comm]
      have := Nat.div_add_mod (L^8) (d i)
      have := Nat.mod_lt (L^8) (hd i)
      omega
    exact_mod_cast ht
  have sep (i j) (hij : i ≠ j) : 1 ≤ |(d i:ℝ)-d j| := by
    have hne : d i ≠ d j := by
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hij (Fin.ext e)) with e|e
      · exact (Nat.pow_lt_pow_left (Nat.succ_lt_succ e) (by decide : 2 ≠ 0)).ne
      · exact (Nat.pow_lt_pow_left (Nat.succ_lt_succ e) (by decide : 2 ≠ 0)).ne'
    rcases lt_or_gt_of_ne hne with e|e
    · have he : (d i:ℝ)+1 ≤ d j := by exact_mod_cast e
      linarith [neg_le_abs ((d i:ℝ)-d j)]
    · have he : (d j:ℝ)+1 ≤ d i := by exact_mod_cast e
      linarith [le_abs_self ((d i:ℝ)-d j)]
  have err (i j) : (d i:ℝ)*d j ≤ (1-c)*(L:ℝ)^8 := by
    calc
      _ ≤ (L:ℝ)^2 * L^2 := by exact_mod_cast Nat.mul_le_mul (hd' i) (hd' j)
      _ ≤ _ := by
        unfold c
        rw [sub_sub_cancel]
        field_simp
        nlinarith [show (L:ℝ) ≤ (L:ℝ)^3 by exact le_self_pow₀ (by linarith) (by decide)]
  have pair (i j) (hne : i ≠ j) :=
    gap_bound (ha i) (ha j) (hdR i) (hdR j) hc (pow_pos hl' 8)
      (ha' i) (ha'' i) (ha' j) (ha'' j) (sep i j hne) (err i j)
  have hinj : Function.Injective v := fun i j he => by
    by_contra hne
    exact (pair i j hne).1 he
  refine ⟨a, w, rangeA, ?_, ?_⟩
  · have bound (j : Fin L) : |w j| ≤ 4 := by
      let s := univ.erase j
      have hs : s.card ≤ L := by
        simpa using card_le_univ s
      have hpow : (1:ℝ)/2 ≤ c^s.card := by
        unfold c
        rw [sub_eq_add_neg]
        apply le_trans _ (one_add_mul_le_pow (by field_simp; linarith) _)
        have he : (s.card:ℝ) ≤ L := by exact_mod_cast hs
        field_simp
        linarith
      have hp : 0 < ∏ i ∈ s, |(d i:ℝ)-d j| :=
        prod_pos fun i hi => lt_of_lt_of_le zero_lt_one (sep i j (mem_erase.mp hi).1)
      have raw : ∏ i ∈ s, (d i:ℝ) ≤ 2 * ∏ i ∈ s, |(d i:ℝ)-d j| := by
        simpa [d, rankI, s] using ideal_weights j
      have hh : (c^s.card * |w j|) * (∏ i ∈ s, |(d i:ℝ)-d j|) ≤ ∏ i ∈ s, (d i:ℝ) := by
        unfold w Lagrange.basis
        rw [Polynomial.eval_prod, abs_prod, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
        apply prod_le_prod₀ (fun i hi => by positivity)
        intro i hi
        rw [abs_sub_comm]
        exact (pair j i (mem_erase.mp hi).1.symm).2
      have ht := le_of_mul_le_mul_right (hh.trans raw) hp
      linarith [mul_le_mul_of_nonneg_right hpow (abs_nonneg (w j))]
    exact (sum_le_sum fun i _ => bound i).trans_eq (by simp [mul_comm])
  · intro p hp
    have he := Lagrange.eq_interpolate (s := univ) (f := p) hinj.injOn (by simpa using hp)
    have hf := congrArg (Polynomial.eval 0) he
    simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, mul_comm, w, v] using hf.symm
end Clique
