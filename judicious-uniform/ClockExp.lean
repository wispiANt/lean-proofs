module

public import ExpChord
public import PowerFloor
public import Grid
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Enclose both exp and log using only lower estimates of exponentials.
Signed inputs are differences of two nonnegative fractions. -/
open Real Set
namespace TwoColours.Reduced.Fr

/-- The Taylor polynomial of degree five lies below exp on both sides of 0. -/
theorem taylor_le (w : ℝ) :
    1+w+w^2/2+w^3/6+w^4/24+w^5/120 ≤ exp w := by
  let f := fun w : ℝ => (1+w+w^2/2+w^3/6+w^4/24+w^5/120)*exp (-w)
  have hd (x : ℝ) : HasDerivAt f (-(x^5/120)*exp (-x)) x := by
    have h := ((((((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 4 x).div_const 24)).add ((hasDerivAt_pow 5 x).div_const 120)).mul
      ((hasDerivAt_neg x).exp)
    refine h.congr_deriv ?_
    simp only [Pi.add_apply,id]
    push_cast
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h1 : f w ≤ f 0 := by
    rcases le_total 0 w with h|h
    · have anti : AntitoneOn f (Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hc.continuousOn
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        have hx' : 0 < x := hx
        rw [(hd x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
      exact anti (show (0:ℝ) ∈ Ici 0 by simp) h h
    · have mono : MonotoneOn f (Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hc.continuousOn
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Iic] at hx
        have hx' : x < 0 := hx
        rw [(hd x).deriv]
        refine mul_nonneg ?_ (exp_pos _).le
        have : x^5 < 0 := Odd.pow_neg (by decide) hx'
        linarith
      exact mono h (show (0:ℝ) ∈ Iic 0 by simp) h
  have h2 : f 0 = 1 := by simp [f]
  rw [h2] at h1
  simp only [f] at h1
  rwa [exp_neg,mul_inv_le_iff₀ (exp_pos w),one_mul] at h1

/-- Even and odd part of 120 times the polynomial at a/D, times D^5. -/
def even (a D : ℕ) : ℕ :=
  (fun u v => Nat.mul D (Nat.add (Nat.mul 120 (Nat.mul v v))
    (Nat.mul u (Nat.add (Nat.mul 60 v) (Nat.mul 5 u))))) (Nat.mul a a) (Nat.mul D D)
def odd (a D : ℕ) : ℕ :=
  (fun u v => Nat.mul a (Nat.add (Nat.mul 120 (Nat.mul v v))
    (Nat.mul u (Nat.add (Nat.mul 20 v) u)))) (Nat.mul a a) (Nat.mul D D)

/-- Numerator over 2^100 of a lower bound for exp((x-y)/2^16). -/
def expBase (x y : Fr) : ℕ :=
  (fun p q d => Nat.div (Nat.shiftRight (cond (Nat.ble q p)
    ((fun a => Nat.add (even a (Nat.pow 2 100)) (odd a (Nat.pow 2 100)))
      (Nat.div (Nat.shiftLeft (Nat.sub p q) 84) d))
    ((fun a => Nat.sub (even a (Nat.pow 2 100)) (odd a (Nat.pow 2 100)))
      (Nat.succ (Nat.div (Nat.shiftLeft (Nat.sub q p) 84) d)))) 400) 120)
  (Nat.mul x.num y.den) (Nat.mul y.num x.den) (Nat.mul x.den y.den)

private lemma even_val (a D : ℕ) (hD : 0 < D) :
    (even a D:ℝ) = 120*(D:ℝ)^5*(1+((a:ℝ)/D)^2/2+((a:ℝ)/D)^4/24) := by
  have h : even a D = D*(120*(D*D*(D*D))+a*a*(60*(D*D)+5*(a*a))) := rfl
  have : (0:ℝ) < D := by exact_mod_cast hD
  rw [h]; push_cast; field_simp; ring

private lemma odd_val (a D : ℕ) (hD : 0 < D) :
    (odd a D:ℝ) = 120*(D:ℝ)^5*((a:ℝ)/D+((a:ℝ)/D)^3/6+((a:ℝ)/D)^5/120) := by
  have h : odd a D = a*(120*(D*D*(D*D))+a*a*(20*(D*D)+a*a)) := rfl
  have : (0:ℝ) < D := by exact_mod_cast hD
  rw [h]; push_cast; field_simp; ring

private lemma add_ok {a D : ℕ} (hD : 0 < D) {w : ℝ} (h : (a:ℝ)/D ≤ w) :
    ((Nat.add (even a D) (odd a D):ℕ):ℝ) ≤ 120*(D:ℝ)^5*exp w := by
  have ht := (taylor_le ((a:ℝ)/D)).trans (exp_le_exp.mpr h)
  rw [Nat.add_eq,Nat.cast_add,even_val _ _ hD,odd_val _ _ hD,← mul_add]
  exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) ht) (by positivity)

private lemma sub_ok {a D : ℕ} (hD : 0 < D) {w : ℝ} (h : -((a:ℝ)/D) ≤ w) :
    ((Nat.sub (even a D) (odd a D):ℕ):ℝ) ≤ 120*(D:ℝ)^5*exp w := by
  have ht := (taylor_le (-((a:ℝ)/D))).trans (exp_le_exp.mpr h)
  have h0 : 0 ≤ 120*(D:ℝ)^5*exp w := by positivity
  rcases le_total (odd a D) (even a D) with h|h
  · rw [Nat.sub_eq,Nat.cast_sub h,even_val _ _ hD,odd_val _ _ hD,← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) ht) (by positivity)
  · rw [Nat.sub_eq,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact h0

private lemma reduce_ok {n s : ℕ} {e : ℝ} (h : (n:ℝ) ≤ 120*((2^s:ℕ):ℝ)^5*e) :
    ((Nat.div (Nat.shiftRight n (s*4)) 120:ℕ):ℝ)/((2^s:ℕ):ℝ) ≤ e := by
  have h1 : Nat.div (Nat.shiftRight n (s*4)) 120 = n/((2^s)^4*120) := by
    change (n >>> (s*4))/120 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_mul]
  have hs : 0 < 2^s := by positivity
  rw [h1]
  generalize 2^s = D at *
  have hD : (0:ℝ) < D := by exact_mod_cast hs
  rw [div_le_iff₀ hD]
  refine (Nat.cast_div_le (α := ℝ)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

private lemma down_ok (u k : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Nat.div (Nat.shiftLeft u k) d:ℕ):ℝ)/((2^(k+16):ℕ):ℝ) ≤ (u:ℝ)/d/2^16 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : ((Nat.div (Nat.shiftLeft u k) d:ℕ):ℝ) ≤ ((u*2^k:ℕ):ℝ)/d := by
    rw [← Nat.shiftLeft_eq]; exact Nat.cast_div_le
  rw [pow_add,Nat.cast_mul,show ((2^16:ℕ):ℝ) = (2:ℝ)^16 by norm_num,← div_div]
  refine div_le_div_of_nonneg_right ?_ (pow_pos two_pos 16).le
  push_cast at h ⊢
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  ring

private lemma up_ok (u k : ℕ) {d : ℕ} (hd : 0 < d) :
    (u:ℝ)/d/2^16 ≤ ((Nat.succ (Nat.div (Nat.shiftLeft u k) d):ℕ):ℝ)/((2^(k+16):ℕ):ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : ((u*2^k:ℕ):ℝ) ≤ (Nat.succ (Nat.div (Nat.shiftLeft u k) d):ℕ)*d := by
    rw [← Nat.shiftLeft_eq]
    have h2 := Nat.lt_div_mul_add (a := u <<< k) hd
    exact_mod_cast (show u <<< k ≤ (u <<< k/d+1)*d by rw [add_mul,one_mul]; exact h2.le)
  rw [pow_add,Nat.cast_mul,show ((2^16:ℕ):ℝ) = (2:ℝ)^16 by norm_num,← div_div]
  rw [Nat.cast_mul] at h
  refine div_le_div_of_nonneg_right ?_ (pow_pos two_pos 16).le
  push_cast at h ⊢
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ hd']
  exact h

theorem expBase_ok (x y : Fr) :
    (expBase x y:ℝ)/((2^100:ℕ):ℝ) ≤ exp ((x.val-y.val)/2^16) := by
  have hx := x.den_pos
  have hy := y.den_pos
  have hd : 0 < x.den*y.den := Nat.mul_pos x.pos y.pos
  have hv : x.val-y.val = ((x.num*y.den:ℕ)-(y.num*x.den:ℕ):ℝ)/(x.den*y.den:ℕ) := by
    simp only [Fr.val]; push_cast; field_simp
  have hD : 0 < 2^100 := by positivity
  unfold expBase
  dsimp only [nmul]
  refine reduce_ok (s := 100) ?_
  cases h : Nat.ble (Nat.mul y.num x.den) (Nat.mul x.num y.den) with
  | true =>
    have h' : y.num*x.den ≤ x.num*y.den := Nat.le_of_ble_eq_true h
    refine add_ok hD ?_
    refine (down_ok _ 84 hd).trans (le_of_eq ?_)
    rw [hv,nsub,Nat.cast_sub h']
  | false =>
    have h' : x.num*y.den ≤ y.num*x.den := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (show Nat.mul y.num x.den ≤ Nat.mul x.num y.den from by
        change y.num*x.den ≤ x.num*y.den; omega)] at h
      exact Bool.noConfusion h
    refine sub_ok hD ?_
    refine le_trans (neg_le_neg (up_ok _ 84 hd)) (le_of_eq ?_)
    rw [hv,nsub,Nat.cast_sub h']
    ring

/-- The step count and scale of the data are no longer needed: a base with
error of sixth order needs only 2^16 multiplications, at 100 bits. -/
def expLo (_steps _scale : ℕ) (x y : Fr) : Fr :=
  ⟨digits (expBase x y) 100 5 (Nat.pow 2 16),Nat.pow 2 100,Nat.pow_pos (by decide)⟩

theorem expLo_ok (steps scale : ℕ) (x y : Fr) :
    (expLo steps scale x y).val ≤ exp (x.val-y.val) := by
  refine (digits_le (expBase x y) 100 5 (2^16) (by norm_num)).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (expBase_ok x y) _).trans (le_of_eq ?_)
  rw [← exp_natCast_mul]
  congr 1
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]

def expCheck (steps scale : ℕ) (a b c d l h : Fr) :=
  l.le (expLo steps scale a b) &&
    (nat 1).le (h.mul (expLo steps scale d c))

def logCheck (steps scale : ℕ) (l h a b c d : Fr) :=
  (nat 1).le (l.mul (expLo steps scale b a)) &&
    h.le (expLo steps scale c d)

variable {steps scale : ℕ} {l h a b c d : Fr} {z : ℝ}

private lemma reverse_exp {x y w : ℝ} (h : 1 ≤ w*exp (y-x)) :
    exp (x-y) ≤ w := by
  rw [← neg_sub x y,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h
  simpa using h

theorem expCheck_ok (hz : z ∈ Icc (a.val-b.val) (c.val-d.val))
    (ok : expCheck steps scale a b c d l h = true) :
    exp z ∈ Icc l.val h.val := by
  simp only [expCheck,Bool.and_eq_true,vle,vnat,Nat.cast_one,vmul] at ok
  exact ⟨ok.1.trans ((expLo_ok _ _ _ _).trans (exp_le_exp.mpr hz.1)),
    (exp_le_exp.mpr hz.2).trans (reverse_exp
      (ok.2.trans (mul_le_mul_of_nonneg_left (expLo_ok _ _ _ _) h.nn)))⟩

theorem logCheck_ok (hz : z ∈ Icc l.val h.val)
    (ok : logCheck steps scale l h a b c d = true) :
    log z ∈ Icc (a.val-b.val) (c.val-d.val) := by
  simp only [logCheck,Bool.and_eq_true,vle,vnat,Nat.cast_one,vmul] at ok
  have he : exp (a.val-b.val) ≤ z := (reverse_exp
    (ok.1.trans (mul_le_mul_of_nonneg_left (expLo_ok _ _ _ _) l.nn))).trans hz.1
  have hp := (exp_pos _).trans_le he
  exact ⟨(le_log_iff_exp_le hp).mpr he,
    (log_le_iff_le_exp hp).mpr (hz.2.trans (ok.2.trans (expLo_ok _ _ _ _)))⟩

end TwoColours.Reduced.Fr
