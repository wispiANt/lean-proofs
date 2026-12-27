module
public import OneSixteenth.Shift

@[expose] public section


/-! Certificates for families away from every subcube, using whole-cube rows only. -/
namespace FangHuang
open Finset

/-- Rows valid for the level masses of every down-closed family of density one sixteenth. -/
structure Base (n : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  zero : w 0 = 1
  total : ∑ j ∈ range (n+1), w j = 16
  dist : ∀ m, 0 ≤ ∑ j ∈ range (n+1), (kr j (n-j) m : ℝ) * w j
  mono : ∀ m, 0 ≤ ∑ j ∈ range (n+1), ((j * kr (j-1) (n-j) m : ℤ) : ℝ) * w j

/-- `w₁ ≤ A/1000`, all biases at most `B/1000`, two-level gap `G/1000`. -/
def Far (n A B : ℕ) (G : ℤ) (w : ℕ → ℝ) : Prop :=
  1000 * w 1 ≤ A ∧ 8000 * w 1 ≤ B * ∑ j ∈ range (n+1), (j : ℝ) * w j ∧
    w 1 + w 2 ≤ 10 - G/1000 + (∑ j ∈ range (n+1), (-1)^j * w j)/4

/-- The score of `w` is at most that of a codimension four subcube. -/
def Good (n t : ℕ) (w : ℕ → ℝ) : Prop :=
  ∑ j ∈ range (n+1), (lam n t j : ℝ) * w j ≤
    lam n t 0 + 4 * lam n t 1 + 6 * lam n t 2 + 4 * lam n t 3 + lam n t 4

/-! ### Evaluation -/

/-- Entrywise test of `d*l + r + j*q + B*j + s*(-1)^j ≤ α`, with `j` the running level. -/
def scan (α B d : ℤ) : List ℤ → List ℤ → List ℤ → ℤ → ℤ → Bool
  | l :: ls, r :: rs, q :: qs, j, s =>
    if d*l + r + j*q + B*j + s ≤ α then scan α B d ls rs qs (j+1) (-s) else false
  | _, _, _, _, _ => true

theorem scan_sound (α B d : ℤ) (ls rs qs : List ℤ) (k : ℕ) (hl : ls.length = k)
    (hr : rs.length = k) (hq : qs.length = k) (j s : ℤ) (h : scan α B d ls rs qs j s = true)
    (i : ℕ) (hi : i < k) :
    d * ls.getD i 0 + rs.getD i 0 + (j+i) * qs.getD i 0 + B * (j+i) + s * (-1)^i ≤ α := by
  induction k generalizing ls rs qs j s i with
  | zero => omega
  | succ k ih =>
    rcases ls with _ | ⟨l, ls⟩
    · simp at hl
    rcases rs with _ | ⟨r, rs⟩
    · simp at hr
    rcases qs with _ | ⟨q, qs⟩
    · simp at hq
    rw [scan] at h
    split at h
    · next h0 =>
      rcases i with _ | i
      · simpa using h0
      · have := ih ls rs qs (by simpa using hl) (by simpa using hr) (by simpa using hq) (j+1) (-s) h i
          (by omega)
        simp only [List.getD_cons_succ]
        push_cast at this ⊢
        rw [pow_succ]
        rw [show j + ((i:ℤ)+1) = j+1+i by ring]
        linarith
    · simp at h

/-- Multipliers: scale, bound on the residual, the three alternatives' rows, distance rows, boundary rows. -/
structure FarCert where
  d : ℕ
  α : ℤ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  P : List (ℕ × ℕ)
  Q : List (ℕ × ℕ)

def farCheck (n t A B : ℕ) (G : ℤ) (c : FarCert) : Bool :=
  match Shift.colZ (n-2) (t-1) with
  | l2 :: l3 :: l4 :: ls =>
    match Shift.combZ n c.P, Shift.combZ (n-1) c.Q with
    | r0 :: r1 :: r2 :: rs, q1 :: q2 :: qs =>
      let b := binGo (n-2) (t-1)
      let l1 : ℤ := b.1 + 2 * b.2
      let s : ℤ := 1000 * c.a3
      let B' : ℤ := B * c.a2
      decide (c.d*l1 + r1 + q1 + B' - s ≤ c.α + 1000*c.a1 + 8000*c.a2 + 4*s) &&
      decide (c.d*l2 + r2 + 2*q2 + B'*2 + s ≤ c.α + 4*s) &&
      scan c.α B' c.d (l3 :: l4 :: ls) rs qs 3 (-s) &&
      decide (15*c.α + r0 + A*c.a1 + c.a3*(41000 - 4*G) ≤ c.d*(4*l1 + 6*l2 + 4*l3 + l4))
    | _, _ => false
  | _ => false

theorem farCheck_sound (n t A B : ℕ) (G : ℤ) (c : FarCert) (hn : 6 ≤ n) (ht : 1 ≤ t) (hd : 0 < c.d)
    (h : farCheck n t A B G c = true) (w : ℕ → ℝ) (hw : Base n w) (hf : Far n A B G w) :
    Good n t w := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m+1 := ⟨t-1, by omega⟩
  obtain ⟨f1, f2, f3⟩ := hf
  unfold farCheck at h
  simp only [Shift.colZ_eq, Shift.combZ_eq] at h
  simp only [Nat.add_sub_cancel, show N+2-1 = N+1 by omega] at h
  have hcol := col_get N m
  have hcl := col_length N m
  have hP := comb_get (N+2) c.P
  have hPl := comb_length (N+2) c.P
  have hQ := comb_get (N+1) c.Q
  have hQl := comb_length (N+1) c.Q
  have hPn := comb_nonneg (N+2) c.P w hw.dist
  have hQn := comb_nonneg (N+1) c.Q (fun j => (j+1 : ℕ) * w (j+1)) (by
    intro k
    have := hw.mono k
    rw [sum_range_succ'] at this
    simp only [Nat.cast_zero, zero_mul, Int.cast_zero, add_zero] at this
    refine this.trans_eq (sum_congr rfl fun j _ => ?_)
    rw [show N+2-(j+1) = N+1-j by omega, Nat.add_sub_cancel]
    push_cast; ring)
  generalize hL : col N m = L at *
  generalize hR : comb (N+2) c.P = R at *
  generalize hK : comb (N+1) c.Q = K at *
  rcases L with _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, ls⟩⟩⟩ <;> try simp at h
  rcases R with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, rs⟩⟩⟩ <;> try simp at h
  rcases K with _ | ⟨q1, _ | ⟨q2, qs⟩⟩ <;> try simp at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hs := scan_sound _ _ _ (l3 :: l4 :: ls) rs qs N (by simpa using hcl) (by simpa using hPl)
    (by simpa using hQl) _ _ h3
  have e2 : lam (N+2) (m+1) 2 = l2 := by
    rw [show 2 = 0+2 by rfl, lam_two_add N m 0 (by omega), ← hcol 0 (by omega)]; rfl
  have e3 : lam (N+2) (m+1) 3 = l3 := by
    rw [show 3 = 1+2 by rfl, lam_two_add N m 1 (by omega), ← hcol 1 (by omega)]; rfl
  have e4 : lam (N+2) (m+1) 4 = l4 := by
    rw [show 4 = 2+2 by rfl, lam_two_add N m 2 (by omega), ← hcol 2 (by omega)]; rfl
  have e1 : lam (N+2) (m+1) 1 = ((binGo N m).1 : ℤ) + 2 * (binGo N m).2 := by
    rw [lam_one, binGo_eq]; push_cast; rfl
  rw [← e1] at h1 h4
  rw [← e2] at h2 h4
  rw [← e3, ← e4] at h4
  have pt : ∀ i ∈ range N, ((c.d * lam (N+2) (m+1) (i+3) : ℤ) : ℝ) * w (i+3) ≤
      ((c.α - rs.getD i 0 - (3+i) * qs.getD i 0 - B * c.a2 * (3+i) + 1000 * c.a3 * (-1)^i : ℤ) : ℝ) * w (i+3) := by
    intro i hi
    have hi := mem_range.mp hi
    refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg _)
    have := hs i hi
    have e : lam (N+2) (m+1) (i+3) = (l3 :: l4 :: ls).getD i 0 := by
      rw [show i+3 = (i+1)+2 by omega, lam_two_add N m (i+1) (by omega), ← hcol (i+1) (by omega)]
      rfl
    rw [e]
    exact Int.cast_le.mpr (by linarith)
  have pts := sum_le_sum pt
  have tot := hw.total
  have w0 := hw.zero
  have hD : (0:ℝ) < c.d := by exact_mod_cast hd
  have split (g : ℕ → ℝ) : ∑ j ∈ range (N+2+1), g j = g 0 + g 1 + g 2 + ∑ i ∈ range N, g (i+3) := by
    rw [show N+2+1 = N+3 by omega, sum_range_succ', sum_range_succ', sum_range_succ']; ring
  have splitQ (g : ℕ → ℝ) : ∑ j ∈ range (N+1+1), g j = g 0 + g 1 + ∑ i ∈ range N, g (i+2) := by
    rw [sum_range_succ', sum_range_succ']; ring
  have hτ : ∑ j ∈ range (N+2+1), (-1:ℝ)^j * w j =
      1 - w 1 + w 2 + ∑ i ∈ range N, (-1)^(i+3) * w (i+3) := by
    rw [split, w0]; ring
  have hJ : ∑ j ∈ range (N+2+1), (j:ℝ) * w j =
      w 1 + 2 * w 2 + ∑ i ∈ range N, ((i+3 : ℕ):ℝ) * w (i+3) := by
    rw [split]; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  unfold Good
  rw [split] at tot hPn ⊢
  rw [splitQ] at hQn
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hPn hQn
  change 0 ≤ (q1:ℝ) * (((1:ℕ):ℝ) * w 1) + (q2:ℝ) * (((2:ℕ):ℝ) * w 2) + _ at hQn
  have E : ∑ i ∈ range N, ((c.α - rs.getD i 0 - (3+i) * qs.getD i 0 - B * c.a2 * (3+i) +
      1000 * c.a3 * (-1)^i : ℤ) : ℝ) * w (i+3) =
      c.α * ∑ i ∈ range N, w (i+3) - ∑ i ∈ range N, ((rs.getD i 0 : ℤ):ℝ) * w (i+3)
      - ∑ i ∈ range N, ((qs.getD i 0 : ℤ):ℝ) * (((i+2+1 : ℕ):ℝ) * w (i+2+1))
      - B * c.a2 * ∑ i ∈ range N, ((i+3 : ℕ):ℝ) * w (i+3)
      - 1000 * c.a3 * ∑ i ∈ range N, (-1)^(i+3) * w (i+3) := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [show i+2+1 = i+3 by omega, pow_add]; ring
  rw [E] at pts
  have pt1 : ((c.d * lam (N+2) (m+1) 1 : ℤ):ℝ) * w 1 ≤ ((c.α + 1000*c.a1 + 8000*c.a2 + 4*(1000*c.a3)
      - r1 - q1 - B*c.a2 + 1000*c.a3 : ℤ):ℝ) * w 1 := by
    refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg _)
    exact Int.cast_le.mpr (by linarith)
  have pt2 : ((c.d * lam (N+2) (m+1) 2 : ℤ):ℝ) * w 2 ≤ ((c.α + 4*(1000*c.a3)
      - r2 - 2*q2 - B*c.a2*2 - 1000*c.a3 : ℤ):ℝ) * w 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg _)
    exact Int.cast_le.mpr (by linarith)
  have h4' : (15*c.α + r0 + A*c.a1 + c.a3*(41000 - 4*G) : ℝ) ≤ c.d*(4*lam (N+2) (m+1) 1
      + 6*lam (N+2) (m+1) 2 + 4*lam (N+2) (m+1) 3 + lam (N+2) (m+1) 4) := by exact_mod_cast h4
  have g1 := mul_le_mul_of_nonneg_left f1 (Nat.cast_nonneg (α := ℝ) c.a1)
  have g2 := mul_le_mul_of_nonneg_left f2 (Nat.cast_nonneg (α := ℝ) c.a2)
  have g3 := mul_le_mul_of_nonneg_left f3 (Nat.cast_nonneg (α := ℝ) c.a3)
  have pts' : (c.d:ℝ) * ∑ i ∈ range N, (lam (N+2) (m+1) (i+3) : ℝ) * w (i+3) =
      ∑ i ∈ range N, ((c.d * lam (N+2) (m+1) (i+3) : ℤ) : ℝ) * w (i+3) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
  rw [← pts'] at pts
  refine le_of_mul_le_mul_left ?_ hD
  have T : ∑ i ∈ range N, w (i+3) = 15 - w 1 - w 2 := by linarith
  rw [T] at pts
  rw [w0] at hPn ⊢
  rw [hτ] at g3
  rw [hJ] at g2
  push_cast at pts pt1 pt2 g1 g2 g3 hPn hQn
  linear_combination pts + pt1 + pt2 + hPn + hQn + h4' + g1 + g2 + 4000*g3

end FangHuang
