module
public import OneSixteenth.Uniform.Tail

@[expose] public section

/-! Integer verification for the uniform dual. D is the common denominator.
X, Y, Z encode x, 1-y, 1-z respectively, R bounds |y| and L bounds Zv.
B encodes β+6ω so even a negative β needs no signed arithmetic.
We check the *outputs* of the search, including all divisions and data
identities. No correctness or exact-divisibility assumptions on the search. -/
namespace FangHuang.Fast

def valid (N q C S D X Y Z R L A B P M G H W : ℕ) : Bool :=
  let n := N+2
  decide (0 < D) &&
  decide (X*C = (C+2*S)*D) &&
  decide (Y*N = 2*q*D) &&
  decide (Z*N*N + 4*q*q*D = Z*N + 4*q*N*D) &&
  decide (D ≤ R+Y) && decide (Y ≤ R+D) &&
  decide (D ≤ L+Z) && decide (Z ≤ L+D) && decide (D+L ≤ L*N) &&
  decide (X+H+W ≤ A+P+M+G) && decide (D+4*W ≤ B+G) &&
  decide (8*B+4*G ≤ 8*A+48*W+3*P) &&
  decide (D+3*W ≤ A+Y) && decide (D+2*W ≤ B+Z) &&
  decide (L+N*W ≤ A) && decide (L ≤ B) &&
  (if n%2 = 1 then
    decide (D+n*W ≤ A+n*H) && decide (R+7*W ≤ B+n*W)
   else
    decide (R+n*W ≤ A+W) && decide (D+6*W ≤ B+n*H+n*W)) &&
  decide (1600*A+1400*B+800*P+796*M+1993*G+800*Y+200*Z ≤ 800*X+2200*D+8400*W)

def trial (N q C S D X Y Z R L W : ℕ) : Bool :=
  let n := N+2
  let odd := n%2 = 1
  let A := max (L+N*W) (if odd then D+3*W-Y else R+(n-1)*W)
  let B := max (max L (D+2*W-Z)) (if odd then max (4*W) (R+7*W-n*W) else 4*W)
  let G := D+4*W-B
  let H := (if odd then D+n*W-A else D+6*W-(B+n*W)) / n
  let P := (8*B+4*G-(8*A+48*W))/3
  let M := X+H+W-(A+P+G)
  valid N q C S D X Y Z R L A B P M G H W

def cell (N q : ℕ) (b : ℕ × ℕ) : Bool :=
  let n := N+2
  let T := 3*n*(n-5)*(n-7)*(n-1)*N*(N-1)
  let D := T*b.1
  let X := T*(b.1+2*b.2)
  let Y := 2*q*D/N
  let Z := 4*q*(N-q)*D/(N*(N-1))
  let R := max (Y-D) (D-Y)
  let L := max (D/(N-1)) (D-Z)
  let check := trial N q b.1 b.2 D X Y Z R L
  if n%2 = 1 then
    check ((R+Z-D)/(n-5)) || check 0 || check ((R-L)/(n-7)) || check ((R-L)/(n-1))
  else check 0

def go (N : ℕ) (ex : List ℕ) : ℕ → ℕ → ℕ × ℕ → Bool
  | 0, _, _ => true
  | k+1, q, b => (decide (q+1 ∈ ex) || cell N q b) &&
      go N ex k (q+1) (b.1 * (N-q) / (q+1), b.2 + b.1)

def row (N : ℕ) (ex : List ℕ) : Bool := go N ex (N-4) 2 (binGo N 2)

open Finset

/- Only the checked natural-number inequalities enter weak duality. -/
set_option maxHeartbeats 2000000 in
theorem valid_sound (N q : ℕ) (hN : 32 ≤ N) (hq : q ≤ N)
    (D X Y Z R L A B P M G H W : ℕ)
    (h : valid N q (binGo N q).1 (binGo N q).2 D X Y Z R L A B P M G H W = true) :
    Nonempty (UDual (N+2) (xv N q) (yv N q) (KK N q 2) (Zv N q) (35/1000) (398/100)) := by
  simp only [valid, binGo_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,hx⟩,hy⟩,hz⟩,hr1⟩,hr2⟩,hl1⟩,hl2⟩,hk⟩,hc1⟩,hc2⟩,ht⟩,hc3⟩,hc4⟩,hmo⟩,hme⟩,htop⟩,hb⟩ := h
  rify at hd hx hy hz hr1 hr2 hl1 hl2 hk hc1 hc2 ht hc3 hc4 hmo hme hb
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 : (0:ℝ) < N := by linarith
  have hx' : xv N q = (X:ℝ)/D := by
    rw [xv_eq N q hq]
    have hC := choose_pos' hq
    field_simp
    linarith only [hx]
  have hy' : yv N q = ((D:ℝ)-Y)/D := by
    unfold yv
    field_simp
    linarith only [hy]
  have hz' : KK N q 2 = ((D:ℝ)-Z)/D := by
    have e := KK_two N q hq (by omega)
    apply mul_left_cancel₀ (sub_pos.mpr hn).ne'
    rw [e, yv]
    field_simp
    linarith only [hz]
  have hr : |yv N q| ≤ (R:ℝ)/D := by
    rw [hy', abs_le]
    constructor <;> field_simp <;> linarith only [hr1,hr2]
  have hl : Zv N q ≤ (L:ℝ)/D := by
    rw [Zv_eq N q hN hq, hz', max_le_iff, abs_le]
    have hn1 := sub_pos.mpr hn
    refine ⟨⟨?_,?_⟩,?_⟩ <;> field_simp <;> linarith only [hl1,hl2,hk]
  refine ⟨⟨(A:ℝ)/D, ((B:ℝ)-6*W)/D, (P:ℝ)/D, (M:ℝ)/D, (G:ℝ)/D, (H:ℝ)/D, (W:ℝ)/D, 0,
    by positivity, by positivity, by positivity, by positivity, by positivity, le_rfl,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hx']; field_simp; linarith only [hc1]
  · field_simp; linarith only [hc2]
  · field_simp; linarith only [ht]
  · rw [hy']; field_simp; linarith only [hc3]
  · rw [hz']; field_simp; linarith only [hc4]
  · apply hl.trans; push_cast; field_simp; linarith only [hmo]
  · apply hl.trans; field_simp; linarith only [hme]
  · simp only [cTo, aTo, iTo, Nat.odd_iff]
    split <;> rename_i he
    · simp only [ite_eq_left he, Bool.and_eq_true, decide_eq_true_eq] at htop
      rify at htop
      push_cast; field_simp; linarith only [htop.1]
    · simp only [ite_eq_right he, Bool.and_eq_true, decide_eq_true_eq] at htop
      rify at htop
      apply hr.trans; push_cast; field_simp; linarith only [htop.1]
  · simp only [cTe, aTe, iTe, Nat.odd_iff]
    split <;> rename_i he
    · simp only [ite_eq_left he, Bool.and_eq_true, decide_eq_true_eq] at htop
      rify at htop
      apply hr.trans; push_cast; field_simp; linarith only [htop.2]
    · simp only [ite_eq_right he, Bool.and_eq_true, decide_eq_true_eq] at htop
      rify at htop
      push_cast; field_simp; linarith only [htop.2]
  · rw [hx', hy', hz']; field_simp; linarith only [hb]

theorem cell_sound (N q : ℕ) (hN : 32 ≤ N) (hq : q ≤ N)
    (h : cell N q (binGo N q) = true) :
    Nonempty (UDual (N+2) (xv N q) (yv N q) (KK N q 2) (Zv N q) (35/1000) (398/100)) := by
  unfold cell at h
  dsimp only at h
  split at h
  · simp only [Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h <;> exact valid_sound N q hN hq _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · exact valid_sound N q hN hq _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem go_sound (N : ℕ) (ex : List ℕ) (k q : ℕ)
    (h : go N ex k q (binGo N q) = true) (i : ℕ) (hi : i < k) :
    decide (q+i+1 ∈ ex) || cell N (q+i) (binGo N (q+i)) = true := by
  induction k generalizing q i with
  | zero => omega
  | succ k ih =>
    simp only [go, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · have := ih (q+1) h.2 i (by omega)
      rwa [show q+1+i = q+(i+1) by omega] at this

theorem row_sound (N : ℕ) (hN : 32 ≤ N) (ex : List ℕ) (h : row N ex = true)
    (t : ℕ) (h1 : 3 ≤ t) (h2 : t+4 ≤ N+2) (ht : t ∉ ex) :
    Nonempty (UDual (N+2) (xv N (t-1)) (yv N (t-1)) (KK N (t-1) 2) (Zv N (t-1))
      (35/1000) (398/100)) := by
  have := go_sound N ex (N-4) 2 h (t-3) (by omega)
  rw [show 2+(t-3)+1 = t by omega, show 2+(t-3) = t-1 by omega] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact cell_sound N (t-1) hN (by omega) (this.resolve_left ht)

end FangHuang.Fast
