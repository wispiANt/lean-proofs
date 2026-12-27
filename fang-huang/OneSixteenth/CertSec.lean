module
public import OneSixteenth.CertFar

@[expose] public section


/-! Certificates after splitting on one coordinate of bias `b`. -/
namespace FangHuang
open Finset

/-- Level data of a family split along one coordinate: `X j`, `Y j`, `Z j` collect
`coe I ^ 2`, `coe (I ∪ i) ^ 2` and their product over `j`-sets `I` avoiding `i`. -/
structure Sect (n : ℕ) (b : ℝ) (w X Y Z : ℕ → ℝ) : Prop where
  x0 : X 0 = 1
  y0 : Y 0 = b^2
  z0 : Z 0 = b
  xn : X n = 0
  xpos : ∀ j, 0 ≤ X j
  ypos : ∀ j, 0 ≤ Y j
  psd : ∀ j, Z j ^ 2 ≤ X j * Y j
  xsum : ∑ j ∈ range n, X j = 16 - 8*b
  ysum : ∑ j ∈ range n, Y j = 8*b
  zsum : ∑ j ∈ range n, Z j = 8*b
  link : ∀ j, w (j+1) = X (j+1) + Y j
  hh : ∀ d, 0 ≤ ∑ j ∈ range n, (kr j (n-1-j) d : ℝ) * (X j + Y j - 2 * Z j)
  qq : ∀ d, 0 ≤ ∑ j ∈ range n, (kr j (n-1-j) d : ℝ) * Y j
  mg : ∀ m, 0 ≤ ∑ j ∈ range n, ((j * kr (j-1) (n-1-j) m : ℤ) : ℝ) * (X j + Y j + 2 * Z j)
  mm : ∀ m, 0 ≤ ∑ j ∈ range n, ((j * kr (j-1) (n-1-j) m : ℤ) : ℝ) * (X j - Y j)

theorem psd_term {x y z X Y Z : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (hz : z^2 ≤ 4*(x*y)) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hZ : Z^2 ≤ X*Y) : x*X + y*Y + z*Z ≤ 0 := by
  have h1 : (z*Z)^2 ≤ (x*X + y*Y)^2 := by
    calc (z*Z)^2 = z^2 * Z^2 := by ring
      _ ≤ (4*(x*y)) * (X*Y) := mul_le_mul hz hZ (sq_nonneg _) (by
          have := mul_nonneg_of_nonpos_of_nonpos hx hy; linarith)
      _ ≤ (x*X + y*Y)^2 := by nlinarith [sq_nonneg (x*X - y*Y)]
  have h2 : x*X + y*Y ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hx hX
    have := mul_nonpos_of_nonpos_of_nonneg hy hY
    linarith
  have := abs_le_abs_of_sq_le_sq h1
  rw [abs_of_nonpos h2] at this
  linarith [le_abs_self (z*Z)]
where
  abs_le_abs_of_sq_le_sq {a b : ℝ} (h : a^2 ≤ b^2) : |a| ≤ |b| := sq_le_sq.mp h

/-- A quadratic that is nonpositive at the ends (with a correction when concave). -/
theorem quad_nonpos {c0 c1 c2 l r B : ℝ} (hlr : l < r) (h1 : l ≤ B) (h2 : B ≤ r)
    (hl : c0 + c1*l + c2*l^2 ≤ 0)
    (hr : c0 + c1*r + c2*r^2 ≤ 0) (hc : c0 + c1*r + c2*r^2 - c2*(r-l)^2 ≤ 0) :
    c0 + c1*B + c2*B^2 ≤ 0 := by
  have h0 : 0 < r - l := by linarith
  have a1 : 0 ≤ B - l := by linarith
  have a2 : 0 ≤ r - B := by linarith
  refine le_of_mul_le_mul_left ?_ h0
  have k1 := mul_nonpos_of_nonneg_of_nonpos a2 hl
  rw [mul_zero]
  rcases le_total 0 c2 with h | h
  · have k2 := mul_nonpos_of_nonneg_of_nonpos a1 hr
    have k3 : 0 ≤ c2 * (r-l) * ((B-l)*(r-B)) := by positivity
    linarith
  · have k2 := mul_nonpos_of_nonneg_of_nonpos a1 hc
    have k3 : 0 ≤ (-c2) * (r-l) * ((B-l)*(B-l)) :=
      mul_nonneg (mul_nonneg (by linarith) h0.le) (mul_nonneg a1 a1)
    linarith

structure SecCert where
  b0 : ℕ
  b1 : ℕ
  d : ℕ
  αx : ℤ
  αy : ℤ
  αz : ℤ
  a1 : ℕ
  a3 : ℕ
  H : List (ℕ × ℕ)
  Q : List (ℕ × ℕ)
  M : List (ℕ × ℕ)
  K : List (ℕ × ℕ)

/-- Score weight minus the first-level and two-level rows, by level. -/
def uu (c : SecCert) (l : List ℤ) (l1 : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => c.d*l1 - 1000*c.a1 - 5000*c.a3
  | j+2 => c.d*l.getD j 0 - (if j = 0 then 4000*c.a3 else 0) + 1000*c.a3*(-1)^j

def rowShift (l : List ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => (j+1 : ℕ) * l.getD j 0

def rX (c : SecCert) (l : List ℤ) (l1 : ℤ) (h m k : List ℤ) (j : ℕ) : ℤ :=
  uu c l l1 j + h.getD j 0 + rowShift m j + rowShift k j - c.αx
def rY (c : SecCert) (l : List ℤ) (l1 : ℤ) (h q m k : List ℤ) (j : ℕ) : ℤ :=
  uu c l l1 (j+1) + h.getD j 0 + q.getD j 0 + rowShift m j - rowShift k j - c.αy
def rZ (c : SecCert) (h m : List ℤ) (j : ℕ) : ℤ := -2*h.getD j 0 + 2*rowShift m j - c.αz

def secTest (n A : ℕ) (G : ℤ) (c : SecCert) (l : List ℤ) (l1 : ℤ) (h q m k : List ℤ) : Bool :=
  (List.range (n-1)).all (fun i =>
    let x := rX c l l1 h m k (i+1)
    let y := rY c l l1 h q m k (i+1)
    let z := rZ c h m (i+1)
    decide (x ≤ 0) && decide (y ≤ 0) && decide (z*z ≤ 4*(x*y))) &&
  (let c0 : ℤ := 1000000 * (16*c.αx + rX c l l1 h m k 0 + A*c.a1 + c.a3*(41000 - 4*G) -
      c.d*(4*l1 + 6*l.getD 0 0 + 4*l.getD 1 0 + l.getD 2 0))
   let c1 : ℤ := 1000 * (-8*c.αx + 8*c.αy + 8*c.αz + rZ c h m 0)
   let c2 : ℤ := rY c l l1 h q m k 0
   decide (c.b0 < c.b1) && decide (0 < c.d) &&
   decide (c0 + c1*c.b0 + c2*(c.b0*c.b0) ≤ 0) && decide (c0 + c1*c.b1 + c2*(c.b1*c.b1) ≤ 0) &&
   decide (c0 + c1*c.b1 + c2*(c.b1*c.b1) - c2*((c.b1-c.b0)*(c.b1-c.b0)) ≤ 0))

/-- Stream the columns once. The running index is one below the tested level.
The signed oscillation is carried forward instead of recomputing its power. -/
def secScan (c : SecCert) : ℕ → ℕ → ℤ → ℤ →
    List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | 0, _, _, _, _, _, _, _, _ => true
  | count+1, i, u, s, l, h, q, m, k =>
    let v : ℤ := c.d * l.getD 0 0 - (if i = 0 then 4000*c.a3 else 0) + s
    let M : ℤ := (i+1:ℕ) * m.getD 0 0
    let K : ℤ := (i+1:ℕ) * k.getD 0 0
    let H := h.getD 0 0
    let x := u + H + M + K - c.αx
    let y := v + H + q.getD 0 0 + M - K - c.αy
    let z := -2*H + 2*M - c.αz
    (decide (x ≤ 0) && decide (y ≤ 0) && decide (z*z ≤ 4*(x*y))) &&
    secScan c count (i+1) v (-s) l.tail h.tail q.tail m.tail k.tail

theorem secScan_sound (c : SecCert) (l : List ℤ) (l1 : ℤ) (h q m k : List ℤ)
    (count i : ℕ) (hc : secScan c count i (uu c l l1 (i+1)) (1000*c.a3*(-1)^i)
      (l.drop i) (h.drop (i+1)) (q.drop (i+1)) (m.drop i) (k.drop i) = true)
    (j : ℕ) (hij : i ≤ j) (hj : j < i+count) :
    (let x := rX c l l1 h m k (j+1)
     let y := rY c l l1 h q m k (j+1)
     let z := rZ c h m (j+1)
     decide (x ≤ 0) && decide (y ≤ 0) && decide (z*z ≤ 4*(x*y))) = true := by
  have e (a : List ℤ) (b : ℕ) : (a.drop b).getD 0 0 = a.getD b 0 := by
    simp [List.getD, List.getElem?_drop]
  induction count generalizing i with
  | zero => omega
  | succ count ih =>
    rw [secScan, Bool.and_eq_true] at hc
    simp only [e, List.tail_drop] at hc
    rcases eq_or_lt_of_le hij with rfl | lt
    · exact hc.1
    · apply ih (i+1) _ lt (by omega)
      rw [pow_succ, mul_neg_one, mul_neg]
      exact hc.2

def secFast (n A : ℕ) (G : ℤ) (c : SecCert) (l : List ℤ) (l1 : ℤ) (h q m k : List ℤ) : Bool :=
  secScan c (n-1) 0 (uu c l l1 1) (1000*c.a3) l h.tail q.tail m k &&
  (let c0 : ℤ := 1000000 * (16*c.αx + rX c l l1 h m k 0 + A*c.a1 + c.a3*(41000 - 4*G) -
      c.d*(4*l1 + 6*l.getD 0 0 + 4*l.getD 1 0 + l.getD 2 0))
   let c1 : ℤ := 1000 * (-8*c.αx + 8*c.αy + 8*c.αz + rZ c h m 0)
   let c2 : ℤ := rY c l l1 h q m k 0
   decide (c.b0 < c.b1) && decide (0 < c.d) &&
   decide (c0 + c1*c.b0 + c2*(c.b0*c.b0) ≤ 0) && decide (c0 + c1*c.b1 + c2*(c.b1*c.b1) ≤ 0) &&
   decide (c0 + c1*c.b1 + c2*(c.b1*c.b1) - c2*((c.b1-c.b0)*(c.b1-c.b0)) ≤ 0))

theorem secFast_sound (n A : ℕ) (G : ℤ) (c : SecCert) (l : List ℤ) (l1 : ℤ) (h q m k : List ℤ)
    (hc : secFast n A G c l l1 h q m k = true) : secTest n A G c l l1 h q m k = true := by
  rw [secFast, Bool.and_eq_true] at hc
  rw [secTest, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, hc.2⟩
  intro j hj
  apply secScan_sound c l l1 h q m k (n-1) 0 _ j (Nat.zero_le _) (by simpa using hj)
  simpa only [Nat.zero_add, pow_zero, mul_one, List.drop_zero, List.drop_one] using hc.1

def secCheck (n t A : ℕ) (G : ℤ) (c : SecCert) : Bool :=
  let b := binGo (n-2) (t-1)
  secFast n A G c (Shift.colZ (n-2) (t-1)) (b.1 + 2 * b.2) (Shift.combZ (n-1) c.H) (Shift.combZ (n-1) c.Q)
    (Shift.combZ (n-2) c.M) (Shift.combZ (n-2) c.K)

theorem secCheck_sound (n t A : ℕ) (G : ℤ) (c : SecCert) (hn : 6 ≤ n) (ht : 1 ≤ t)
    (h : secCheck n t A G c = true) (w X Y Z : ℕ → ℝ) (b : ℝ) (hw : Base n w)
    (hs : Sect n b w X Y Z) (hb0 : (c.b0 : ℝ) ≤ 1000*b) (hb1 : 1000*b ≤ c.b1)
    (f1 : 1000 * w 1 ≤ A)
    (f3 : w 1 + w 2 ≤ 10 - G/1000 + (∑ j ∈ range (n+1), (-1)^j * w j)/4) :
    Good n t w := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m+1 := ⟨t-1, by omega⟩
  unfold secCheck at h
  replace h := secFast_sound _ _ _ _ _ _ _ _ _ _ h
  simp only [Shift.colZ_eq, Shift.combZ_eq] at h
  simp only [Nat.add_sub_cancel, show N+2-1 = N+1 by omega] at h
  have hcol := col_get N m
  have hHn := comb_nonneg (N+1) c.H (fun j => X j + Y j - 2 * Z j) (by
    intro d; simpa using hs.hh d)
  have hQn := comb_nonneg (N+1) c.Q Y (by intro d; simpa using hs.qq d)
  have sh (V : ℕ → ℝ) (P : List (ℕ × ℕ))
      (hV : ∀ m, 0 ≤ ∑ j ∈ range (N+2), ((j * kr (j-1) (N+2-1-j) m : ℤ) : ℝ) * V j) :
      0 ≤ ∑ j ∈ range (N+2), ((rowShift (comb N P) j : ℤ) : ℝ) * V j := by
    have := comb_nonneg N P (fun j => (j+1 : ℕ) * V (j+1)) (by
      intro k
      have := hV k
      rw [sum_range_succ'] at this
      simp only [Nat.cast_zero, zero_mul, Int.cast_zero, add_zero] at this
      refine this.trans_eq (sum_congr rfl fun j _ => ?_)
      rw [show N+2-1-(j+1) = N-j by omega, Nat.add_sub_cancel]
      push_cast; ring)
    rw [sum_range_succ']
    simp only [rowShift, Int.cast_zero, zero_mul, add_zero]
    refine this.trans_eq (sum_congr rfl fun j _ => ?_)
    push_cast; ring
  have hMn := sh _ c.M hs.mg
  have hKn := sh _ c.K hs.mm
  generalize col N m = l at *
  generalize comb (N+1) c.H = H at *
  generalize comb (N+1) c.Q = Q at *
  generalize comb N c.M = M at *
  generalize comb N c.K = K at *
  have e1 : lam (N+2) (m+1) 1 = ((binGo N m).1 : ℤ) + 2 * (binGo N m).2 := by
    rw [lam_one, binGo_eq]; push_cast; rfl
  rw [← e1] at h
  have eL (i : ℕ) (hi : i ≤ N) : lam (N+2) (m+1) (i+2) = l.getD i 0 := by
    rw [lam_two_add N m i hi, ← hcol i hi]
  have e2 : lam (N+2) (m+1) 2 = l.getD 0 0 := eL 0 (by omega)
  have e3 : lam (N+2) (m+1) 3 = l.getD 1 0 := eL 1 (by omega)
  have e4 : lam (N+2) (m+1) 4 = l.getD 2 0 := eL 2 (by omega)
  set l1 := lam (N+2) (m+1) 1 with hl1
  unfold secTest at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    show N+2-1 = N+1 by omega] at h
  obtain ⟨hj, ⟨⟨⟨hb, hd⟩, q0⟩, q1⟩, q2⟩ := h
  obtain ⟨C0, hC0⟩ : ∃ x : ℤ, x = 1000000 * (16*c.αx + rX c l l1 H M K 0 + A*c.a1 + c.a3*(41000 - 4*G) -
      c.d*(4*l1 + 6*l.getD 0 0 + 4*l.getD 1 0 + l.getD 2 0)) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ x : ℤ, x = 1000 * (-8*c.αx + 8*c.αy + 8*c.αz + rZ c H M 0) := ⟨_, rfl⟩
  rw [← hC0, ← hC1, ← sq] at q0 q1
  rw [← hC0, ← hC1, ← sq, ← sq] at q2
  have hD : (0:ℝ) < c.d := by exact_mod_cast hd
  -- the residual at positive levels is nonpositive
  have res : ∑ i ∈ range (N+1), ((rX c l l1 H M K (i+1) : ℝ) * X (i+1) +
      (rY c l l1 H Q M K (i+1) : ℝ) * Y (i+1) + (rZ c H M (i+1) : ℝ) * Z (i+1)) ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj i (mem_range.mp hi)
    refine psd_term (by exact_mod_cast h1) (by exact_mod_cast h2) ?_ (hs.xpos _) (hs.ypos _) (hs.psd _)
    rw [sq]; exact_mod_cast h3
  -- the full quadratic
  have quad := quad_nonpos (c0 := C0) (c1 := C1) (c2 := rY c l l1 H Q M K 0) (B := 1000*b) (l := c.b0) (r := c.b1) (by exact_mod_cast hb) hb0 hb1
    (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2)
  have hU : ∑ j ∈ range (N+2), ((uu c l l1 j : ℝ) * X j + (uu c l l1 (j+1) : ℝ) * Y j) =
      ∑ j ∈ range (N+3), (uu c l l1 j : ℝ) * w j := by
    have r1 := sum_range_succ' (fun j => (uu c l l1 j : ℝ) * w j) (N+2)
    have a1 := sum_range_succ (fun j => (uu c l l1 j : ℝ) * X j) (N+2)
    have a2 := sum_range_succ' (fun j => (uu c l l1 j : ℝ) * X j) (N+2)
    have u0 : ((uu c l l1 0 : ℤ):ℝ) = 0 := by simp [uu]
    have h : ∑ j ∈ range (N+2), (uu c l l1 (j+1) : ℝ) * w (j+1) =
        ∑ j ∈ range (N+2), (uu c l l1 (j+1) : ℝ) * X (j+1) + ∑ j ∈ range (N+2), (uu c l l1 (j+1) : ℝ) * Y j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [hs.link]; ring
    simp only [u0, zero_mul, add_zero, hs.xn, mul_zero] at r1 a1 a2
    rw [sum_add_distrib]
    linarith
  have lhs := sum_range_succ' (fun j => (rX c l l1 H M K j : ℝ) * X j +
      (rY c l l1 H Q M K j : ℝ) * Y j + (rZ c H M j : ℝ) * Z j) (N+1)
  rw [hs.x0, hs.y0, hs.z0] at lhs
  have comb1 : ∑ j ∈ range (N+2), ((rX c l l1 H M K j : ℝ) * X j +
      (rY c l l1 H Q M K j : ℝ) * Y j + (rZ c H M j : ℝ) * Z j) =
      ∑ j ∈ range (N+2), ((uu c l l1 j : ℝ) * X j + (uu c l l1 (j+1) : ℝ) * Y j) +
      ∑ j ∈ range (N+2), ((H.getD j 0 : ℤ) : ℝ) * (X j + Y j - 2 * Z j) +
      ∑ j ∈ range (N+2), ((Q.getD j 0 : ℤ) : ℝ) * Y j +
      ∑ j ∈ range (N+2), ((rowShift M j : ℤ) : ℝ) * (X j + Y j + 2 * Z j) +
      ∑ j ∈ range (N+2), ((rowShift K j : ℤ) : ℝ) * (X j - Y j) -
      c.αx * ∑ j ∈ range (N+2), X j - c.αy * ∑ j ∈ range (N+2), Y j - c.αz * ∑ j ∈ range (N+2), Z j := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold rX rY rZ; push_cast; ring
  rw [hs.xsum, hs.ysum, hs.zsum, hU] at comb1
  -- back to the score
  have hUw : ∑ j ∈ range (N+3), (uu c l l1 j : ℝ) * w j =
      c.d * (∑ j ∈ range (N+3), (lam (N+2) (m+1) j : ℝ) * w j - lam (N+2) (m+1) 0) -
      1000 * c.a1 * w 1 - 4000 * c.a3 * (w 1 + w 2) +
      1000 * c.a3 * (∑ j ∈ range (N+3), (-1)^j * w j - 1) := by
    have s3 (g : ℕ → ℝ) : ∑ j ∈ range (N+3), g j = g 0 + g 1 + g 2 + ∑ i ∈ range N, g (i+3) := by
      rw [sum_range_succ', sum_range_succ', sum_range_succ']; ring
    rw [s3, s3, s3]
    have : ∑ i ∈ range N, (uu c l l1 (i+3) : ℝ) * w (i+3) =
        c.d * ∑ i ∈ range N, (lam (N+2) (m+1) (i+3) : ℝ) * w (i+3) +
        1000 * c.a3 * ∑ i ∈ range N, (-1)^(i+3) * w (i+3) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [show i+3 = (i+1)+2 by omega, eL (i+1) (by omega)]
      simp only [uu, Nat.succ_ne_zero, if_false]
      push_cast; rw [pow_add _ (i+1) 2]; ring
    rw [this, hw.zero, e2]
    simp only [uu, if_true]
    push_cast; ring
  have g1 := mul_le_mul_of_nonneg_left f1 (Nat.cast_nonneg (α := ℝ) c.a1)
  have g3 := mul_le_mul_of_nonneg_left f3 (Nat.cast_nonneg (α := ℝ) c.a3)
  unfold Good
  rw [e2, e3, e4]
  refine le_of_mul_le_mul_left ?_ hD
  rw [hUw] at comb1
  have hC0r : (C0:ℝ) = 1000000 * (16*c.αx + rX c l l1 H M K 0 + A*c.a1 + c.a3*(41000 - 4*G) -
      c.d*(4*l1 + 6*l.getD 0 0 + 4*l.getD 1 0 + l.getD 2 0)) := by exact_mod_cast hC0
  have hC1r : (C1:ℝ) = 1000 * (-8*c.αx + 8*c.αy + 8*c.αz + rZ c H M 0) := by exact_mod_cast hC1
  rw [hC0r, hC1r] at quad
  linarith

end FangHuang
