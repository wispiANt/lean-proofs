module
public import OneSixteenth.CertFar

@[expose] public section


/-! Certificates near a codimension four subcube, outside fraction `η ≤ 1/16`. -/
namespace FangHuang
open Finset

/-- Level masses of a family with outside fraction `η = η1+η2+η3+η4 ≤ 1/16` with respect to a
subcube; `η_k` is the part with `k` wrong signs and `V` the levels of the perturbation. -/
structure Near (n : ℕ) (w : ℕ → ℝ) (η1 η2 η3 η4 : ℝ) (V : ℕ → ℝ) : Prop where
  h1 : 0 ≤ η1
  h2 : 0 ≤ η2
  h3 : 0 ≤ η3
  h4 : 0 ≤ η4
  small : 16*(η1+η2+η3+η4) ≤ 1
  pos : ∀ j, 0 ≤ V j
  v0 : V 0 = 0
  total : ∑ j ∈ range (n+1), V j = 32*(η1+η2+η3+η4)
  w1 : w 1 = 4 - 2*(2*η1+4*η2+6*η3+8*η4) + V 1
  w2 : w 2 = 6 - 2*(6*η1+8*η2+6*η3) + V 2
  w3 : w 3 = 4 - 2*(6*η1+4*η2+2*η3+8*η4) + V 3
  w4 : w 4 = 1 - 2*(2*η1+2*η3) + V 4
  high : ∀ j, 5 ≤ j → w j = V j
  v1 : V 1 ≤ 3*(η1+η2+η3+η4)
  v12 : 2*V 1 + V 2 + V n ≤ 16*(η1+η2+η3+η4) + 16*(η2+η3+η4)
  vn : V n ≤ 4*(η1+η2+η3+η4)^2
  v1n : V 1 ≤ 4*n*(η1+η2+η3+η4)^2
  v2n : V 2 ≤ 2*n*(n-1)*(η1+η2+η3+η4)^2

structure NearCert where
  d : ℕ
  α : ℤ
  c1 : ℕ
  c12 : ℕ
  cn : ℕ
  c1n : ℕ
  c2n : ℕ
  ct : ℕ

/-- `d*l + s*(-1)^j ≤ α`, the last entry with allowance `e`. -/
def scanN (α d e : ℤ) : List ℤ → ℤ → Bool
  | [], _ => true
  | [l], s => decide (d*l + s ≤ α + e)
  | l :: l' :: ls, s => if d*l + s ≤ α then scanN α d e (l' :: ls) (-s) else false

theorem scanN_sound (α d e : ℤ) (ls : List ℤ) (k : ℕ) (hl : ls.length = k+1) (s : ℤ)
    (h : scanN α d e ls s = true) (i : ℕ) (hi : i ≤ k) :
    d * ls.getD i 0 + s * (-1)^i ≤ α + if i = k then e else 0 := by
  induction k generalizing ls s i with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp hl
    simpa [scanN] using h
  | succ k ih =>
    rcases ls with _ | ⟨l, _ | ⟨l', ls⟩⟩
    · simp at hl
    · simp at hl
    rw [scanN] at h
    split at h
    · next h0 =>
      rcases i with _ | i
      · simpa using h0
      · have := ih (l' :: ls) (by simpa using hl) (-s) h i (by omega)
        simp only [List.getD_cons_succ, Nat.add_right_cancel_iff]
        rw [pow_succ]; linarith
    · simp at h

/-- Multipliers: `α` for the total, `c1` for `v1`, `c12` for `v12`, `cn`, `c1n`, `c2n` for the
quadratic rows (with `16η ≤ 1`), `ct` for the parity row. -/
def nearCheck (n t : ℕ) (c : NearCert) : Bool :=
  match Shift.colZ (n-2) (t-1) with
  | l2 :: l3 :: l4 :: ls =>
    let b := binGo (n-2) (t-1)
    let l1 : ℤ := b.1 + 2 * b.2
    let e : ℤ := 32*c.α + 3*c.c1 + 16*c.c12 + c.cn + n*c.c1n + n*(n-1)*c.c2n
    decide (0 < c.d) &&
    decide (c.d*l1 - c.ct ≤ c.α + c.c1 + 2*c.c12 + 4*c.c1n) &&
    decide (c.d*l2 + c.ct ≤ c.α + c.c12 + 8*c.c2n) &&
    scanN c.α c.d (c.c12 + 4*c.cn) (l3 :: l4 :: ls) (-c.ct) &&
    decide (e ≤ c.d*(4*l1 + 12*l2 + 12*l3 + 4*l4)) &&
    decide (e + 16*c.c12 ≤ c.d*(8*l1 + 16*l2 + 8*l3)) &&
    decide (e + 16*c.c12 ≤ c.d*(12*l1 + 12*l2 + 4*l3 + 4*l4)) &&
    decide (e + 16*c.c12 + 32*c.ct ≤ c.d*(16*l1 + 16*l3))
  | _ => false

theorem nearCheck_sound (n t : ℕ) (c : NearCert) (hn : 6 ≤ n) (ht : 1 ≤ t)
    (h : nearCheck n t c = true) (w : ℕ → ℝ) (hw : Base n w) (η1 η2 η3 η4 : ℝ) (V : ℕ → ℝ)
    (H : Near n w η1 η2 η3 η4 V) : Good n t w := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+1+1+1+1+1 := ⟨n-5, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m+1 := ⟨t-1, by omega⟩
  obtain ⟨h1, h2, h3, h4, small, pos, v0, total, w1, w2, w3, w4, high, v1, v12, vn, v1n, v2n⟩ := H
  set η := η1+η2+η3+η4 with hη
  have η0 : 0 ≤ η := by positivity
  unfold nearCheck at h
  simp only [Shift.colZ_eq] at h
  simp only [show N+1+1+1+1+1-2 = N+3 by omega, Nat.add_sub_cancel] at h
  have hcol := col_get (N+3) m
  have hcl := col_length (N+3) m
  generalize col (N+3) m = L at *
  rcases L with _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, ls⟩⟩⟩ <;> try simp at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h
  have eL (i : ℕ) (hi : i ≤ N+3) : lam (N+5) (m+1) (i+2) = (l2 :: l3 :: l4 :: ls).getD i 0 := by
    rw [show N+5 = (N+3)+2 by rfl, lam_two_add (N+3) m i hi, ← hcol i hi]
  have e2 := eL 0 (by omega)
  have e3 := eL 1 (by omega)
  have e4 := eL 2 (by omega)
  norm_num at e2 e3 e4
  have e1 : lam (N+5) (m+1) 1 = ((binGo (N+3) m).1 : ℤ) + 2 * (binGo (N+3) m).2 := by
    rw [show N+5 = (N+3)+2 by rfl, lam_one, binGo_eq]; push_cast; rfl
  have hs := scanN_sound _ _ _ (l3 :: l4 :: ls) (N+2) (by simpa using hcl) _ k3
  rw [show N+1+1+1+1+1 = N+5 by rfl] at *
  rw [← e1] at k1 k4 k5 k6 k7
  rw [← e2] at k2 k4 k5 k6
  rw [← e3] at k4 k5 k6 k7
  rw [← e4] at k4 k6
  have hD : (0:ℝ) < c.d := by exact_mod_cast hd
  have s3 (g : ℕ → ℝ) : ∑ j ∈ range (N+5+1), g j = g 0 + g 1 + g 2 + ∑ i ∈ range (N+3), g (i+3) := by
    rw [sum_range_succ', sum_range_succ', sum_range_succ']; ring
  -- weights of the perturbation
  have pt : ∀ i ∈ range (N+3), ((c.d * lam (N+5) (m+1) (i+3) : ℤ) : ℝ) * V (i+3) ≤
      ((c.α + c.ct * (-1)^i : ℤ) : ℝ) * V (i+3) + if i = N+2 then (c.c12 + 4*c.cn) * V (N+5) else 0 := by
    intro i hi
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have := hs i hi
    rw [show ((l3 :: l4 :: ls).getD i 0 : ℤ) = lam (N+5) (m+1) (i+3) by
      rw [show i+3 = (i+1)+2 by omega, eL (i+1) (by omega)]; rfl] at this
    have hV := pos (i+3)
    by_cases hh : i = N+2
    · subst hh
      rw [if_pos rfl] at this ⊢
      rw [show N+2+3 = N+5 by omega] at *
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hV
      have := Int.cast_le (R := ℝ).mpr (by linarith : c.d * lam (N+5) (m+1) (N+5) ≤ c.α + c.ct * (-1)^(N+2) + (c.c12 + 4*c.cn))
      push_cast at this ⊢; linarith
    · rw [if_neg hh] at this ⊢
      rw [add_zero]
      refine mul_le_mul_of_nonneg_right ?_ hV
      exact Int.cast_le.mpr (by linarith)
  have pts := sum_le_sum pt
  rw [sum_add_distrib, sum_ite_eq' , if_pos (mem_range.mpr (by omega))] at pts
  have p1 : ((c.d * lam (N+5) (m+1) 1 : ℤ):ℝ) * V 1 ≤ ((c.α + c.c1 + 2*c.c12 + 4*c.c1n + c.ct : ℤ):ℝ) * V 1 :=
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by linarith)) (pos 1)
  have p2 : ((c.d * lam (N+5) (m+1) 2 : ℤ):ℝ) * V 2 ≤ ((c.α + c.c12 + 8*c.c2n - c.ct : ℤ):ℝ) * V 2 :=
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by linarith)) (pos 2)
  -- parity
  have par := hw.dist (N+5)
  have par' : 0 ≤ 32*η4 + (- V 1 + V 2 - ∑ i ∈ range (N+3), (-1)^i * V (i+3)) := by
    have e : ∑ j ∈ range (N+5+1), (kr j (N+5-j) (N+5) : ℝ) * w j =
        ∑ j ∈ range (N+5+1), (-1)^j * w j := by
      refine sum_congr rfl fun j hj => ?_
      have := kr_top j (N+5-j)
      rw [show j + (N+5-j) = N+5 by have := mem_range.mp hj; omega] at this
      rw [this]; push_cast; rfl
    rw [e, s3, hw.zero, w1, w2] at par
    have : ∑ i ∈ range (N+3), (-1:ℝ)^(i+3) * w (i+3) = -(w 3 - V 3) + (w 4 - V 4)
        - ∑ i ∈ range (N+3), (-1)^i * V (i+3) := by
      rw [sum_range_succ', sum_range_succ', sum_range_succ' _ (N+2), sum_range_succ' _ (N+1)]
      have : ∑ i ∈ range (N+1), (-1:ℝ)^(i+1+1+3) * w (i+1+1+3) =
          - ∑ i ∈ range (N+1), (-1)^(i+1+1) * V (i+1+1+3) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [high _ (by omega), pow_add _ (i+1+1) 3]; ring
      rw [this]; norm_num; ring
    rw [this, w3, w4] at par
    linarith
  have tot := total
  rw [s3, v0] at tot
  unfold Good
  rw [s3, hw.zero, w1, w2]
  have hi : ∑ i ∈ range (N+3), (lam (N+5) (m+1) (i+3) : ℝ) * w (i+3) =
      lam (N+5) (m+1) 3 * (w 3 - V 3) + lam (N+5) (m+1) 4 * (w 4 - V 4) +
      ∑ i ∈ range (N+3), (lam (N+5) (m+1) (i+3) : ℝ) * V (i+3) := by
    rw [sum_range_succ', sum_range_succ', sum_range_succ' _ (N+2), sum_range_succ' _ (N+1)]
    have : ∑ i ∈ range (N+1), (lam (N+5) (m+1) (i+1+1+3) : ℝ) * w (i+1+1+3) =
        ∑ i ∈ range (N+1), (lam (N+5) (m+1) (i+1+1+3) : ℝ) * V (i+1+1+3) :=
      sum_congr rfl fun i _ => by rw [high _ (by omega)]
    rw [this]; norm_num; ring
  rw [hi, w3, w4]
  refine le_of_mul_le_mul_left ?_ hD
  have sq1 : 16*η^2 ≤ η := by nlinarith
  have vn' : 4*V (N+5) ≤ η := by linarith
  have v1n' : 4*V 1 ≤ (N+5 : ℕ)*η := by
    have : ((N+5 : ℕ):ℝ)*(16*η^2) ≤ (N+5 : ℕ)*η := mul_le_mul_of_nonneg_left sq1 (by positivity)
    linarith
  have v2n' : 8*V 2 ≤ (N+5 : ℕ)*((N+5 : ℕ)-1)*η := by
    have : ((N+5 : ℕ)*((N+5 : ℕ)-1):ℝ)*(16*η^2) ≤ (N+5 : ℕ)*((N+5 : ℕ)-1)*η :=
      mul_le_mul_of_nonneg_left sq1 (by push_cast; ring_nf; positivity)
    linarith
  have g1 := mul_le_mul_of_nonneg_left v1 (Nat.cast_nonneg (α := ℝ) c.c1)
  have g2 := mul_le_mul_of_nonneg_left v12 (Nat.cast_nonneg (α := ℝ) c.c12)
  have g3 := mul_le_mul_of_nonneg_left vn' (Nat.cast_nonneg (α := ℝ) c.cn)
  have g4 := mul_le_mul_of_nonneg_left v1n' (Nat.cast_nonneg (α := ℝ) c.c1n)
  have g5 := mul_le_mul_of_nonneg_left v2n' (Nat.cast_nonneg (α := ℝ) c.c2n)
  have g6 := mul_nonneg (Nat.cast_nonneg (α := ℝ) c.ct) par'
  have r1 := mul_le_mul_of_nonneg_right (show ((_ : ℤ):ℝ) ≤ ((_ : ℤ):ℝ) by exact_mod_cast k4) h1
  have r2 := mul_le_mul_of_nonneg_right (show ((_ : ℤ):ℝ) ≤ ((_ : ℤ):ℝ) by exact_mod_cast k5) h2
  have r3 := mul_le_mul_of_nonneg_right (show ((_ : ℤ):ℝ) ≤ ((_ : ℤ):ℝ) by exact_mod_cast k6) h3
  have r4 := mul_le_mul_of_nonneg_right (show ((_ : ℤ):ℝ) ≤ ((_ : ℤ):ℝ) by exact_mod_cast k7) h4
  have E1 : ∑ i ∈ range (N+3), ((c.d * lam (N+5) (m+1) (i+3) : ℤ) : ℝ) * V (i+3) =
      c.d * ∑ i ∈ range (N+3), (lam (N+5) (m+1) (i+3) : ℝ) * V (i+3) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
  have E2 : ∑ i ∈ range (N+3), ((c.α + c.ct * (-1)^i : ℤ) : ℝ) * V (i+3) =
      c.α * ∑ i ∈ range (N+3), V (i+3) + c.ct * ∑ i ∈ range (N+3), (-1)^i * V (i+3) := by
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring
  rw [E1, E2, show ∑ i ∈ range (N+3), V (i+3) = 32*η - V 1 - V 2 by linarith] at pts
  rw [hη] at *
  push_cast at *
  linear_combination pts + p1 + p2 + g1 + g2 + g3 + g4 + g5 + g6 + r1 + r2 + r3 + r4

end FangHuang
