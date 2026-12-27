module

public import PriceAtlas

@[expose] public section

/-! Fixed-point check of the price trees.

`PriceStrip.check` evaluates every leaf in exact, unreduced fractions. With
30th powers in each leaf the numerators reach 16000 bits. Here each cut
coordinate gets six numbers rounded to 48 binary places in the safe
direction, and a leaf only combines those. `strip_ok` shows that a passing
fixed-point run forces `PriceStrip.check` itself to be `true`. Nothing is
assumed about the size of the rounding error, so a tree whose margin is too
small would merely fail here. -/
namespace TwoColours.Reduced.Fast
open Cells

/-- Exponent, end points and slack as fractions, scaled ceiling and constants. -/
structure Par where
  m : ℕ
  ln : ℕ
  ld : ℕ
  rn : ℕ
  rd : ℕ
  fn : ℕ
  fd : ℕ
  K : ℕ
  c1 : ℕ
  c2 : ℕ

/-- Data of one cut in the first coordinate. All are lower bounds. -/
structure SV where
  x : ℕ
  y : ℕ
  a : ℕ
  g : ℕ
  q : ℕ
  e : ℕ

/-- Data of one cut in the second coordinate. `c` and `u` are upper bounds. -/
structure TV where
  h : ℕ
  b : ℕ
  w : ℕ
  c : ℕ
  v : ℕ
  u : ℕ

noncomputable section

/-! Explicit recursors keep the kernel from unfolding compiled matches. -/
abbrev sh (n : ℕ) : ℕ := Nat.shiftRight n 48
abbrev up (n : ℕ) : ℕ := Nat.shiftLeft n 48
abbrev mx (a b : ℕ) : ℕ := Bool.rec a b (Nat.ble a b)
abbrev mn (a b : ℕ) : ℕ := Bool.rec b a (Nat.ble a b)
abbrev both (a b : Bool) : Bool := Bool.rec false b a

def sdat (P : Par) (i M : ℕ) : SV :=
  Par.rec (fun m ln ld rn rd fn fd _ _ _ =>
    SV.mk (Nat.div (up i) M) (Nat.div (up (Nat.mul ln i)) (Nat.mul ld M))
      (Nat.div (up (Nat.mul M (Nat.sub (Nat.pow M m) (Nat.pow (Nat.sub M i) m)))) (Nat.mul i (Nat.pow M m)))
      (Nat.div (up (Nat.mul (Nat.mul rn i) (Nat.pow (Nat.mul rd M) m)))
        (Nat.sub (Nat.pow (Nat.add (Nat.mul rn i) (Nat.mul rd M)) (Nat.succ m)) (Nat.pow (Nat.mul rd M) (Nat.succ m))))
      (Nat.div (up M) (Nat.sub M i)) (Nat.div (up (Nat.mul fn M)) (Nat.mul fd i))) P

def tdat (P : Par) (j n : ℕ) : TV :=
  Par.rec (fun m ln ld rn rd fn fd _ _ _ =>
    (fun p q z d =>
    TV.mk (Nat.div (up (Nat.mul p (Nat.pow q (Nat.pred m)))) (Nat.sub (Nat.pow (Nat.add p q) m) (Nat.pow q m)))
      (Nat.div (up (Nat.mul d (Nat.sub (Nat.pow d (Nat.succ m)) (Nat.pow (Nat.sub d z) (Nat.succ m))))) (Nat.mul z (Nat.pow d (Nat.succ m))))
      (Nat.div (up (Nat.mul rd (Nat.sub (Nat.pow d (Nat.succ m)) (Nat.pow (Nat.sub d z) (Nat.succ m))))) (Nat.mul rn (Nat.pow d (Nat.succ m))))
      (Nat.succ (Nat.div (up q) (Nat.add p q)))
      (Nat.div (up (Nat.mul fn q)) (Nat.mul fd p))
      (Nat.succ (Nat.div (up (Nat.sub n j)) n)))
     (Nat.mul j ld) (Nat.mul n ln) (mn (Nat.mul (Nat.mul j ld) rn) (Nat.mul (Nat.mul n ln) rd)) (Nat.mul (Nat.mul n ln) rd)) P

/-- One of the two square tests, for the lower bound `h` of the ratio. -/
def half (Q KW A M u v h : ℕ) : Bool :=
  (fun H A => both (Nat.ble H A) ((fun v c => (fun D => Nat.ble (Nat.mul D D) (Nat.mul 4 (Nat.mul v c)))
     (Nat.sub u (Nat.add v c))) (sh (Nat.mul Q h)) (sh (Nat.mul KW (Nat.sub A H)))))
   (Nat.add 2 (sh (Nat.mul (Nat.add h 1024) M))) (Nat.add A (sh (Nat.mul h v)))

def leaf (K c1 c2 : ℕ) (s1 s2 : SV) (t1 t2 : TV) : Bool :=
  SV.rec (fun x1 y1 a1 g1 q1 _ => SV.rec (fun _ _ a2 g2 _ e2 =>
  TV.rec (fun h1 _ w1 c _ u => TV.rec (fun h2 b2 _ _ v _ =>
    (fun Q KW A M => both (half Q KW A M u v (sh (Nat.mul a2 h2))) (half Q KW A M u v (sh (Nat.mul a1 h1))))
      (Nat.add y1 (sh (Nat.mul b2 g2))) (sh (Nat.mul K (Nat.add x1 (sh (Nat.mul w1 g1)))))
      (mx (Nat.add q1 e2) c1) (mn c (Nat.add c2 v))) t2) t1) s2) s1

/-- Walk the two-bit code. Returns the remaining code plus one, or zero on failure. -/
def run (P : Par) (K c1 c2 : ℕ) (base : SV → TV → ℕ → ℕ → ℕ → ℕ → Bool) (fuel : ℕ) :
    ℕ → SV → SV → TV → TV → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ => 0) (fun _ ih code s1 s2 t1 t2 i M j n =>
    (fun rest => Nat.rec (Bool.rec 0 (Nat.succ rest) (leaf K c1 c2 s1 s2 t1 t2))
      (fun o _ => Nat.rec (Bool.rec 0 (Nat.succ rest) (base s2 t2 (Nat.succ i) M (Nat.succ j) n)) (fun o _ => Nat.rec
         ((fun i1 M2 => (fun s => Nat.rec 0 (fun r _ => ih r s s2 t1 t2 i1 M2 j n) (ih rest s1 s t1 t2 (Nat.mul 2 i) M2 j n)) (sdat P i1 M2))
           (Nat.succ (Nat.mul 2 i)) (Nat.mul 2 M))
         (fun _ _ => (fun j1 n2 => (fun t => Nat.rec 0 (fun r _ => ih r s1 s2 t t2 i M j1 n2) (ih rest s1 s2 t1 t i M (Nat.mul 2 j) n2)) (tdat P j1 n2))
           (Nat.succ (Nat.mul 2 j)) (Nat.mul 2 n)) o) o) (Nat.land code 3)) (Nat.shiftRight code 2)) fuel

/-- The leaf at the origin when the slack is positive. Beyond `r*t = 1` the
geometric sum at the second cut is exactly one. The constants are parameters:
with literals here, kernels would count in unary while checking `corner_of`. -/
def cornerAt (U W E : ℕ) (P : Par) (s : SV) (t : TV) (j n : ℕ) : Bool :=
  Par.rec (fun _ ln ld rn rd fn fd K _ _ => SV.rec (fun _ _ a g _ _ => TV.rec (fun h b _ _ _ _ =>
    (fun J H => both (Nat.ble (Nat.mul (Nat.add J E) (Nat.add H E)) W)
      ((fun v c => (fun D => Nat.ble (Nat.mul D D) (Nat.mul 4 (Nat.mul v c)))
        (Nat.sub U (Nat.add v c))) (sh (Nat.mul J H)) (Nat.div (Nat.mul K fn) fd)))
      (sh (Nat.mul (Bool.rec U b (Nat.ble (Nat.mul (Nat.mul j ld) rn) (Nat.mul (Nat.mul n ln) rd))) g))
      (sh (Nat.mul a h))) t) s) P

def corner (P : Par) (s : SV) (t : TV) (_ _ j n : ℕ) : Bool :=
  cornerAt (up 1) (Nat.shiftLeft 1 96) 1024 P s t j n

/-- The box at the origin when the slack is zero, against the witness `dn/dd`. -/
def origin (P : Par) (dn dd : ℕ) (_ : SV) (_ : TV) (i M j n : ℕ) : Bool :=
  Par.rec (fun _ ln ld _ _ _ _ _ _ _ => both (Nat.ble (Nat.mul i dd) (Nat.mul dn M))
    (Nat.ble (Nat.mul (Nat.mul j ld) dd) (Nat.mul dn (Nat.mul n ln)))) P

def par (m : ℕ) (l r f K d : Fr) : Par :=
  Par.mk m l.num l.den r.num r.den f.num f.den (Nat.div (up K.num) K.den)
    (Nat.div (up (Nat.add (Nat.add (Nat.mul f.den d.den) (Nat.mul f.num d.den)) (Nat.mul 2 (Nat.mul d.num f.den)))) (Nat.mul f.den d.den))
    (Nat.succ (Nat.div (up (Nat.sub (Nat.add (Nat.mul f.den d.den) (Nat.mul f.num d.den)) (Nat.mul 2 (Nat.mul d.num f.den)))) (Nat.mul f.den d.den)))

def start (P : Par) (base : SV → TV → ℕ → ℕ → ℕ → ℕ → Bool) (code : ℕ) : Bool :=
  Nat.ble 1 (run P P.K P.c1 P.c2 base 64 code
    (SV.mk 0 0 (up P.m) (Nat.div (up 1) (Nat.succ P.m)) (up 1) 0) (sdat P 1 1)
    (TV.mk (Nat.div (up 1) P.m) (up (Nat.succ P.m)) 0 (up 1) 0 (up 1)) (tdat P 1 1) 0 1 0 1)

def tree (m : ℕ) (l r : Fr) (p : PriceTree) : Bool :=
  Bool.rec
    (both ((p.d.pow 2).le p.slack)
      ((fun P => start P (corner P) p.code) (par m l r p.slack p.ceiling p.d)))
    (both (Fr.originTest m l r p.ceiling p.d p.z)
      ((fun P => start P (origin P p.d.num p.d.den) p.code) (par m l r p.slack p.ceiling (Fr.nat 0))))
    (p.slack.le (Fr.nat 0))

/-- Rank and end point conditions of a strip. -/
def ends (b : PriceStrip) (m : ℕ) : Bool :=
  both (both (Nat.ble 1 m) (Nat.ble m 999)) (both (Nat.ble 1 b.lower.num) (Nat.ble 1 b.upper.num))

open Fr

section
/-- The scale. -/
def N : ℝ := 2^48
lemma N_pos : 0 < N := by norm_num [N]
lemma N_one : 1 ≤ N := by norm_num [N]

lemma sh_eq (n : ℕ) : sh n = n / 2^48 := Nat.shiftRight_eq_div_pow n 48
lemma up_eq (n : ℕ) : ((up n : ℕ) : ℝ) = N * n := by
  have h : up n = n * 2^48 := Nat.shiftLeft_eq n 48
  rw [h]; push_cast; unfold N; ring

lemma sh_le (n : ℕ) : ((sh n : ℕ) : ℝ) ≤ n / N := by
  rw [sh_eq]; exact (Nat.cast_div_le).trans (by norm_num [N])
lemma lt_sh (n : ℕ) : (n : ℝ) / N < (sh n : ℕ) + 1 := by
  rw [sh_eq, div_lt_iff₀ N_pos]
  have h := Nat.lt_mul_div_succ n (show 0 < 2^48 by norm_num)
  have h' : (n:ℝ) < (2^48 : ℕ) * ((n / 2^48 : ℕ) + 1) := by exact_mod_cast h
  unfold N; push_cast at h' ⊢; linarith

lemma dn_le (a b : ℕ) : ((Nat.div (up a) b : ℕ) : ℝ) ≤ N * (a / b) := by
  refine (Nat.cast_div_le (α := ℝ)).trans (le_of_eq ?_)
  rw [up_eq]; ring
lemma lt_dn (a : ℕ) {b : ℕ} (hb : 0 < b) : N * (a / b) < ((Nat.div (up a) b : ℕ) : ℝ) + 1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h := Nat.lt_mul_div_succ (up a) hb
  have h' : ((up a : ℕ) : ℝ) < b * (((up a) / b : ℕ) + 1) := by exact_mod_cast h
  rw [up_eq] at h'
  rw [← mul_div_assoc, div_lt_iff₀ hb', mul_comm _ (b:ℝ)]
  exact h'

lemma both_ok {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [both]
lemma mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by simp [Nat.ble_eq.mpr h'] at h
    exact (max_eq_left (not_le.mp this).le).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm
lemma mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by simp [Nat.ble_eq.mpr h'] at h
    exact (min_eq_right (not_le.mp this).le).symm
  · exact (min_eq_left (Nat.ble_eq.mp h)).symm

lemma sec_le {n : ℕ} {v : ℝ} (h : v ≤ 1) : sec n v ≤ n := by
  unfold sec
  calc _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ (le_max_left _ _) (max_le zero_le_one h)
    _ = n := by simp
lemma one_le_sec {n : ℕ} (hn : 0 < n) (v : ℝ) : 1 ≤ sec n v := by
  have h := Finset.single_le_sum (f := fun i => (max 0 v)^i)
    (fun i _ => pow_nonneg (le_max_left _ _) i) (Finset.mem_range.mpr hn)
  simpa [sec] using h
lemma sec_one (n : ℕ) : sec n 1 = n := by simp [sec]
lemma sec_zero {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : v ≤ 0) : sec n v = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [sec, max_eq_left hv, Finset.sum_range_succ']

/-- Product of two rounded factors, with the total rounding error. -/
lemma prod_le {a b : ℕ} {x y : ℝ} (hx : 0 ≤ x) (ha : a ≤ N*x) (hb : b ≤ N*y) :
    ((sh (Nat.mul a b) : ℕ) : ℝ) ≤ N*(x*y) := by
  refine (sh_le _).trans ?_
  rw [div_le_iff₀ N_pos]
  have h := mul_le_mul ha hb (Nat.cast_nonneg b) (mul_nonneg N_pos.le hx)
  have h' : ((Nat.mul a b : ℕ):ℝ) = a*b := Nat.cast_mul a b
  rw [h']; linarith
lemma le_prod {a b : ℕ} {x y : ℝ} (hy : 0 ≤ y) (hx1 : x ≤ 1001) (hy1 : y ≤ 1)
    (ha' : a ≤ N*x) (hb' : b ≤ N*y) (ha : N*x ≤ a+1) (hb : N*y ≤ b+1) :
    N*(x*y) ≤ ((sh (Nat.mul a b) : ℕ) : ℝ) + 1024 := by
  have h := lt_sh (Nat.mul a b)
  have h' : ((Nat.mul a b : ℕ):ℝ) = a*b := Nat.cast_mul a b
  rw [h', div_lt_iff₀ N_pos] at h
  have h1 := mul_le_mul ha hb (mul_nonneg N_pos.le hy) (by positivity)
  have h2 : N*x ≤ N*1001 := mul_le_mul_of_nonneg_left hx1 N_pos.le
  have h3 : N*y ≤ N*1 := mul_le_mul_of_nonneg_left hy1 N_pos.le
  have h4 := N_one
  have h5 : N*(N*(x*y)) ≤ N*(((sh (Nat.mul a b) : ℕ) : ℝ) + 1024) := by nlinarith
  exact le_of_mul_le_mul_left h5 N_pos

variable (m : ℕ) (l r f : ℝ)

structure SOK (z : ℝ) (S : SV) : Prop where
  x : S.x ≤ N*z
  y : S.y ≤ N*(l*z)
  a : S.a ≤ N*sec m (1-z)
  a' : N*sec m (1-z) ≤ S.a+1
  g : S.g ≤ N*(sec (m+1) (1+r*z))⁻¹
  g' : N*(sec (m+1) (1+r*z))⁻¹ ≤ S.g+1
  q : S.q ≤ N*(1-z)⁻¹
  e : S.e ≤ N*(f/z)

structure TOK (z : ℝ) (T : TV) : Prop where
  h : T.h ≤ N*(sec m (1+z))⁻¹
  h' : N*(sec m (1+z))⁻¹ ≤ T.h+1
  b : T.b ≤ N*sec (m+1) (1-r*z)
  b' : r*z ≤ 1 → N*sec (m+1) (1-r*z) ≤ T.b+1
  w : T.w ≤ N*(min z (1/r) * sec (m+1) (1-r*min z (1/r)))
  c : N*(1+z)⁻¹ ≤ T.c
  v : T.v ≤ N*(f/z)
  u : N*(1-l*z) ≤ T.u

variable {m l r f}

/-- One square test, with everything already in real terms. -/
lemma half_ok {Q KW A M u v h : ℕ} {q kw a c g y x hh U : ℝ}
    (hq0 : 0 ≤ q) (hk0 : 0 ≤ kw) (hh0 : 0 ≤ hh) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hQ : Q ≤ N*q) (hK : KW ≤ N*kw) (hA : A ≤ N*a)
    (hM : N*min g (c+v/N) ≤ M) (hv : v ≤ N*y) (hU : N*U ≤ u)
    (h1 : h ≤ N*hh) (h2 : N*hh ≤ h+1024) (hx : x = a+hh*y-hh*min g (c+y))
    (ok : half Q KW A M u v h = true) :
    0 ≤ x ∧ (max 0 (U-(q*hh+kw*x)))^2 ≤ 4*(q*hh)*(kw*x) := by
  have hN := N_pos
  unfold half at ok
  rw [both_ok] at ok
  obtain ⟨o1,o2⟩ := ok
  have o1 := Nat.le_of_ble_eq_true o1
  have o2 := Nat.le_of_ble_eq_true o2
  set H := Nat.add 2 (sh (Nat.mul (Nat.add h 1024) M)) with hH
  set A' := Nat.add A (sh (Nat.mul h v)) with hA'
  set V := sh (Nat.mul Q h) with hV
  set C := sh (Nat.mul KW (Nat.sub A' H)) with hC
  have e1 : (A':ℝ) ≤ N*(a+hh*(v/N)) := by
    have := sh_le (Nat.mul h v)
    have e : ((Nat.mul h v : ℕ):ℝ) = h*v := Nat.cast_mul h v
    have e' : (A':ℝ) = A + (sh (Nat.mul h v) : ℕ) := by rw [hA']; exact Nat.cast_add _ _
    rw [e] at this
    have i : (h:ℝ)*v/N ≤ hh*v := by
      rw [div_le_iff₀ hN]; nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) v)]
    have j : N*(a+hh*(v/N)) = N*a+hh*v := by field_simp
    rw [e',j]; linarith
  have e2 : N*(hh*min g (c+v/N)) ≤ H := by
    have := lt_sh (Nat.mul (Nat.add h 1024) M)
    have e : ((Nat.mul (Nat.add h 1024) M : ℕ):ℝ) = (h+1024)*M := by
      rw [show Nat.mul (Nat.add h 1024) M = (h+1024)*M from rfl]; push_cast; ring
    have e' : (H:ℝ) = 2 + (sh (Nat.mul (Nat.add h 1024) M) : ℕ) := by
      rw [hH,show ∀ z, Nat.add 2 z = 2+z from fun _ => rfl]; push_cast; ring
    rw [e, div_lt_iff₀ hN] at this
    have h0 : 0 ≤ min g (c+v/N) := le_min hg (by positivity)
    have i := mul_le_mul h2 hM (mul_nonneg hN.le h0) (by positivity)
    rw [e']
    refine le_of_mul_le_mul_left (a := N) ?_ hN
    nlinarith
  have hy : (v:ℝ)/N ≤ y := by rw [div_le_iff₀ hN]; linarith
  have mono : (v:ℝ)/N - min g (c+v/N) ≤ y - min g (c+y) := by
    rcases min_cases g (c+v/N) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
    · have := min_le_left g (c+y); linarith
    · have := min_le_right g (c+y); linarith
  have e3 : (A':ℝ) - H ≤ N*x := by
    rw [hx]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mono hh0) hN.le
    linarith
  have o1' : (H:ℝ) ≤ A' := by exact_mod_cast o1
  have hx0 : 0 ≤ x := by
    have : 0 ≤ N*x := by linarith
    exact nonneg_of_mul_nonneg_right this hN
  refine ⟨hx0,?_⟩
  have e4 : (V:ℝ) ≤ N*(q*hh) := prod_le hq0 hQ h1
  have e5 : (C:ℝ) ≤ N*(kw*x) := by
    refine prod_le hk0 hK ?_
    rw [show Nat.sub A' H = A'-H from rfl, Nat.cast_sub o1]; exact e3
  set D := Nat.sub u (Nat.add V C) with hD
  have e6 : N*U - N*(q*hh+kw*x) ≤ D := by
    have : (u:ℝ) ≤ D + (V+C) := by
      have : u ≤ D+(V+C) := by rw [hD]; exact Nat.sub_le_iff_le_add.mp le_rfl
      exact_mod_cast this
    linarith
  have e7 : N*max 0 (U-(q*hh+kw*x)) ≤ D := by
    rw [mul_max_of_nonneg _ _ hN.le]
    exact max_le (by simp) (by linarith)
  have o2' : (D:ℝ)*D ≤ 4*(V*C) := by exact_mod_cast o2
  have hm0 : 0 ≤ N*max 0 (U-(q*hh+kw*x)) := mul_nonneg hN.le (le_max_left _ _)
  have i1 := mul_le_mul e7 e7 hm0 (Nat.cast_nonneg _)
  have i2 := mul_le_mul e4 e5 (Nat.cast_nonneg _) (by positivity)
  refine le_of_mul_le_mul_left (a := N^2) ?_ (by positivity)
  nlinarith
end

section
variable {m : ℕ} {l r f K d : ℝ}

/-- Data attached to a tree: the fractions are exact, the constants rounded. -/
structure POK (m : ℕ) (l r f K d : ℝ) (P : Par) : Prop where
  hm : P.m = m
  ld : 0 < P.ld
  rd : 0 < P.rd
  fd : 0 < P.fd
  ln : 0 < P.ln
  rn : 0 < P.rn
  hl : l = P.ln/P.ld
  hr : r = P.rn/P.rd
  hf : f = P.fn/P.fd
  hK : P.K ≤ N*K
  c1 : P.c1 ≤ N*(1+2*d+f)
  c2 : N*(1-2*d+f) ≤ P.c2

lemma sec_low {n : ℕ} {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : sec n (1-z) = (1-(1-z)^n)/z := by
  have := sec_mul (sub_nonneg.mpr hz1) n
  rw [eq_div_iff hz.ne']; linarith
lemma sec_high {n : ℕ} {z : ℝ} (hz : 0 < z) : sec n (1+z) = ((1+z)^n-1)/z := by
  have := sec_mul (show 0 ≤ 1+z by positivity) n
  rw [eq_div_iff hz.ne']; linarith

lemma both_bounds {a b : ℕ} {x : ℝ} (hb : 0 < b) (h : (a:ℝ)/b = x) :
    ((Nat.div (up a) b : ℕ):ℝ) ≤ N*x ∧ N*x ≤ ((Nat.div (up a) b : ℕ):ℝ)+1 := by
  subst h; exact ⟨dn_le a b,(lt_dn a hb).le⟩

lemma sdat_ok {P : Par} (hP : POK m l r f K d P) {i M : ℕ} (hi : 0 < i) (hM : i ≤ M) :
    SOK m l r f (i/M) (sdat P i M) := by
  obtain ⟨rfl,hld,hrd,hfd,hln,hrn,rfl,rfl,rfl,_,_,_⟩ := hP
  rcases P with ⟨m,ln,ld,rn,rd,fn,fd,K',c1,c2⟩
  dsimp only at *
  have hM0 : 0 < M := hi.trans_le hM
  have ri : (0:ℝ) < i := by exact_mod_cast hi
  have rM : (0:ℝ) < M := by exact_mod_cast hM0
  have rld : (0:ℝ) < ld := by exact_mod_cast hld
  have rrd : (0:ℝ) < rd := by exact_mod_cast hrd
  have rfd : (0:ℝ) < fd := by exact_mod_cast hfd
  have rrn : (0:ℝ) < rn := by exact_mod_cast hrn
  have hz : (0:ℝ) < i/M := by positivity
  have hz1 : (i:ℝ)/M ≤ 1 := (div_le_one rM).mpr (by exact_mod_cast hM)
  have A := both_bounds (a := M*(M^m-(M-i)^m)) (b := i*M^m) (x := sec m (1-(i:ℝ)/M)) (by positivity) (by
    rw [sec_low hz hz1]
    have e : (1:ℝ)-i/M = (M-i)/M := by field_simp
    have h' : (M-i)^m ≤ M^m := Nat.pow_le_pow_left (Nat.sub_le _ _) m
    rw [e,div_pow]; push_cast [Nat.cast_sub h',Nat.cast_sub hM]
    field_simp)
  have G := both_bounds (a := rn*i*(rd*M)^m) (b := (rn*i+rd*M)^(m+1)-(rd*M)^(m+1))
      (x := (sec (m+1) (1+(rn:ℝ)/rd*(i/M)))⁻¹)
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by nlinarith [Nat.mul_pos hrn hi]) (by omega))) (by
    have hw : (0:ℝ) < rn/rd*(i/M) := by positivity
    rw [sec_high hw]
    have h' : (rd*M)^(m+1) ≤ (rn*i+rd*M)^(m+1) := Nat.pow_le_pow_left (by omega) _
    have e : (1:ℝ)+rn/rd*(i/M) = (rn*i+rd*M)/(rd*M) := by field_simp; ring
    rw [e,div_pow]; push_cast [Nat.cast_sub h']
    have hh : ((rd:ℝ)*M)^(m+1) < (rn*i+rd*M)^(m+1) :=
      pow_lt_pow_left₀ (by nlinarith [mul_pos rrn ri]) (by positivity) (by omega)
    have h1 : ((rn:ℝ)*i+rd*M)^(m+1)-(rd*M)^(m+1) ≠ 0 := (sub_pos.mpr hh).ne'
    have h2 : ((rn:ℝ)*i+rd*M)^(m+1)/(rd*M)^(m+1)-1 = ((rn*i+rd*M)^(m+1)-(rd*M)^(m+1))/(rd*M)^(m+1) := by
      field_simp
    rw [h2,inv_div,div_div_eq_mul_div,pow_succ ((rd:ℝ)*M) m]
    field_simp)
  exact {
    x := dn_le i M
    y := (dn_le (ln*i) (ld*M)).trans (le_of_eq (by push_cast; field_simp))
    a := A.1
    a' := A.2
    g := G.1
    g' := G.2
    q := (dn_le M (M-i)).trans (le_of_eq (by
      rw [Nat.cast_sub hM]
      have : (1:ℝ)-i/M = (M-i)/M := by field_simp
      rw [this,inv_div]))
    e := (dn_le (fn*M) (fd*i)).trans (le_of_eq (by push_cast; field_simp)) }
end

section
variable {m : ℕ} {l r f K d : ℝ}

/-- The geometric sum at an upper cut, over a common denominator. -/
lemma tail_low {z D : ℕ} (hz : 0 < z) (hD : 0 < D) (h : z ≤ D) :
    sec (m+1) (1-(z:ℝ)/D) = ((D*(D^(m+1)-(D-z)^(m+1)) : ℕ):ℝ)/((z*D^(m+1) : ℕ):ℝ) := by
  have rz : (0:ℝ) < z := by exact_mod_cast hz
  have rD : (0:ℝ) < D := by exact_mod_cast hD
  have hpow : (D-z)^(m+1) ≤ D^(m+1) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  rw [sec_low (by positivity) ((div_le_one rD).mpr (by exact_mod_cast h))]
  have e : (1:ℝ)-z/D = (D-z)/D := by field_simp
  rw [e,div_pow,Nat.cast_mul,Nat.cast_sub hpow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h]
  generalize ((D:ℝ)-z)^(m+1) = X
  have hDp : (0:ℝ) < (D:ℝ)^(m+1) := by positivity
  generalize (D:ℝ)^(m+1) = Y at *
  field_simp
lemma tail_full {z D : ℕ} (h : D ≤ z) : D^(m+1)-(D-z)^(m+1) = D^(m+1) := by
  rw [Nat.sub_eq_zero_of_le h]; simp

lemma th {p q : ℕ} (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) :
    ((p*q^(m-1) : ℕ):ℝ)/(((p+q)^m-q^m : ℕ):ℝ) = (sec m (1+(p:ℝ)/q))⁻¹ := by
  have rp : (0:ℝ) < p := by exact_mod_cast hp
  have rq : (0:ℝ) < q := by exact_mod_cast hq
  rw [sec_high (by positivity)]
  have h' : q^m ≤ (p+q)^m := Nat.pow_le_pow_left (by omega) _
  have e : (1:ℝ)+p/q = (p+q)/q := by field_simp; ring
  have hh : (q:ℝ)^m < (p+q)^m := pow_lt_pow_left₀ (by linarith) rq.le (by omega)
  have h3 : (q:ℝ)^m = q^(m-1)*q := by rw [← pow_succ]; congr 1; omega
  rw [e,div_pow,Nat.cast_mul,Nat.cast_sub h',Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_add]
  generalize ((p:ℝ)+q)^m = X at *
  have hY : (0:ℝ) < (q:ℝ)^(m-1) := by positivity
  rw [h3] at hh ⊢
  generalize (q:ℝ)^(m-1) = Y at *
  have h1 : X-Y*q ≠ 0 := (sub_pos.mpr hh).ne'
  have h2 : X/(Y*q)-1 = (X-Y*q)/(Y*q) := by field_simp
  rw [h2]; field_simp

def tcore (m rn rd fn fd j n p q z d : ℕ) : TV :=
    TV.mk (Nat.div (up (p*q^(m-1))) ((p+q)^m-q^m))
      (Nat.div (up (d*(d^(m+1)-(d-z)^(m+1)))) (z*d^(m+1)))
      (Nat.div (up (rd*(d^(m+1)-(d-z)^(m+1)))) (rn*d^(m+1)))
      (Nat.succ (Nat.div (up q) (p+q)))
      (Nat.div (up (fn*q)) (fd*p))
      (Nat.succ (Nat.div (up (n-j)) n))

lemma tdat_eq (m ln ld rn rd fn fd K' c1 c2 j n : ℕ) :
    tdat ⟨m,ln,ld,rn,rd,fn,fd,K',c1,c2⟩ j n =
      tcore m rn rd fn fd j n (j*ld) (n*ln) (mn (j*ld*rn) (n*ln*rd)) (n*ln*rd) := rfl

lemma tcore_ok {rn rd fn fd j n p q z D : ℕ} {t : ℝ} (hm : 0 < m) (hn0 : 0 < n) (hn : j ≤ n)
    (hrn : 0 < rn) (hrd : 0 < rd) (hp : 0 < p) (hq : 0 < q)
    (hz : 0 < z) (hD : 0 < D) (ht : t = p/q) (hr : r = rn/rd) (hf : f = fn/fd)
    (hzD : z ≤ D) (hrt : min (r*t) 1 = z/D) (hlt : l*t = j/n) :
    TOK m l r f t (tcore m rn rd fn fd j n p q z D) := by
  have rp : (0:ℝ) < p := by exact_mod_cast hp
  have rq : (0:ℝ) < q := by exact_mod_cast hq
  have rrn : (0:ℝ) < rn := by exact_mod_cast hrn
  have rrd : (0:ℝ) < rd := by exact_mod_cast hrd
  have rz : (0:ℝ) < z := by exact_mod_cast hz
  have rD : (0:ℝ) < D := by exact_mod_cast hD
  have r0 : (0:ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := by rw [hr]; positivity
  have H := both_bounds (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (show q < p+q by omega) hm.ne'))
    (th hm hp hq)
  have hY : (0:ℝ) < (D:ℝ)^(m+1) := by positivity
  have hs : sec (m+1) (1-r*t) = ((D*(D^(m+1)-(D-z)^(m+1)) : ℕ):ℝ)/((z*D^(m+1) : ℕ):ℝ) := by
    rw [← tail_low hz hD hzD]
    rcases le_total (r*t) 1 with h|h
    · rw [min_eq_left h] at hrt; rw [hrt]
    · rw [min_eq_right h] at hrt
      rw [← hrt,sec_zero (Nat.succ_pos m) (by linarith),sec_zero (Nat.succ_pos m) (by simp)]
  unfold tcore
  constructor
  · rw [ht]; exact H.1
  · rw [ht]; exact H.2
  · rw [hs]; exact dn_le _ _
  · intro _
    rw [hs]
    exact (lt_dn _ (Nat.mul_pos hz (Nat.pow_pos hD))).le
  · refine (dn_le _ _).trans (mul_le_mul_of_nonneg_left ?_ N_pos.le)
    rcases le_total (r*t) 1 with h|h
    · have h1 : t ≤ 1/r := by rwa [le_div_iff₀ hr0,mul_comm]
      rw [min_eq_left h] at hrt
      have h2 : t = z/D/r := by rw [← hrt]; field_simp
      rw [min_eq_left h1,hrt,tail_low hz hD hzD,h2,hr]
      simp only [Nat.cast_mul,Nat.cast_pow]
      generalize ((D^(m+1)-(D-z)^(m+1) : ℕ):ℝ) = X
      generalize (D:ℝ)^(m+1) = Y at *
      apply le_of_eq; field_simp
    · have h1 : 1/r ≤ t := by rwa [div_le_iff₀ hr0,mul_comm]
      rw [min_eq_right h] at hrt
      have h2 : D ≤ z := by exact_mod_cast (one_le_div rD).mp hrt.le
      rw [min_eq_right h1,mul_one_div_cancel hr0.ne',sec_zero (Nat.succ_pos m) (by simp),tail_full h2,hr]
      simp only [Nat.cast_mul,Nat.cast_pow]
      generalize (D:ℝ)^(m+1) = Y at *
      apply le_of_eq; field_simp
  · have := (lt_dn q (show 0 < p+q by omega)).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (Nat.cast_succ _).symm))
    rw [ht,Nat.cast_add]; field_simp; ring
  · refine (dn_le _ _).trans (le_of_eq ?_)
    rw [ht,hf,Nat.cast_mul,Nat.cast_mul]; field_simp
  · have := (lt_dn (n-j) hn0).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (Nat.cast_succ _).symm))
    rw [hlt,Nat.cast_sub hn]; field_simp

lemma tdat_ok {P : Par} (hP : POK m l r f K d P) (hm : 0 < m) {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    TOK m l r f (j/n/l) (tdat P j n) := by
  obtain ⟨h0,hld,hrd,hfd,hln,hrn,h1,h2,h3,_,_,_⟩ := hP
  rcases P with ⟨m',ln,ld,rn,rd,fn,fd,K',c1,c2⟩
  dsimp only at *
  subst h0
  rw [tdat_eq]
  have hn0 : 0 < n := hj.trans_le hn
  have rj : (0:ℝ) < j := by exact_mod_cast hj
  have r0 : (0:ℝ) < n := by exact_mod_cast hn0
  have rld : (0:ℝ) < ld := by exact_mod_cast hld
  have rln : (0:ℝ) < ln := by exact_mod_cast hln
  have rrd : (0:ℝ) < rd := by exact_mod_cast hrd
  have hl0 : 0 < l := by rw [h1]; positivity
  have a1 := Nat.mul_pos (Nat.mul_pos hj hld) hrn
  have a2 := Nat.mul_pos (Nat.mul_pos hn0 hln) hrd
  refine tcore_ok hm hn0 hn hrn hrd (Nat.mul_pos hj hld) (Nat.mul_pos hn0 hln)
    ?_ a2 ?_ h2 h3 ?_ ?_ ?_
  · rw [mn_eq]; exact lt_min a1 a2
  · rw [h1,Nat.cast_mul,Nat.cast_mul]; field_simp
  · rw [mn_eq]; exact min_le_right _ _
  · have a3 : (0:ℝ) < ((n*ln*rd : ℕ):ℝ) := by exact_mod_cast a2
    rw [mn_eq,Nat.cast_min,← min_div_div_right a3.le,div_self a3.ne']
    congr 1
    rw [h1,h2]; simp only [Nat.cast_mul]; field_simp
  · field_simp
end

section leaves
variable {m : ℕ} {l r f K d : ℝ}

/-- What a passing leaf gives, for one value of the ratio. -/
def Good (B : Box) (m : ℕ) (l r f K d h : ℝ) : Prop :=
  let q := rel (m+1) r B.sr B.tr + l*B.sl
  let w := B.sl + min B.tl (1/r)*rel (m+1) r B.sl (min B.tl (1/r))
  let x := max ((1-B.sl)⁻¹+f/B.sr) (1+2*d+f) + h*(f/B.tr)
    - h*min (1+B.tl)⁻¹ (1-2*d+f+f/B.tr)
  0 ≤ x ∧ (max 0 (max 0 (1-l*B.tl)-(q*h+K*w*x)))^2 ≤ 4*(q*h)*(K*w*x)

lemma ratio_bounds {s t : ℝ} {S : SV} {T : TV} (hm : 0 < m) (hm' : m ≤ 1000) (hs : 0 ≤ s)
    (hS : SOK m l r f s S) (hT : TOK m l r f t T) :
    ((sh (Nat.mul S.a T.h) : ℕ):ℝ) ≤ N*rel m 1 t s ∧
      N*rel m 1 t s ≤ ((sh (Nat.mul S.a T.h) : ℕ):ℝ)+1024 := by
  have h1 := sec_pos hm (1-s)
  have h2 := one_le_sec hm (1+t)
  have h3 : sec m (1-s) ≤ m := sec_le (by linarith)
  have h4 : (m:ℝ) ≤ 1000 := by exact_mod_cast hm'
  have e : rel m 1 t s = sec m (1-s)*(sec m (1+t))⁻¹ := by simp [rel,div_eq_mul_inv]
  rw [e]
  exact ⟨prod_le h1.le hS.a hT.h, le_prod (by positivity) (by linarith)
    (inv_le_one_of_one_le₀ h2) hS.a hT.h hS.a' hT.h'⟩

theorem leaf_ok {K' c1 c2 : ℕ} {B : Box} {s1 s2 : SV} {t1 t2 : TV}
    (hm : 0 < m) (hm' : m ≤ 1000) (hl : 0 < l) (hr : 0 < r) (hK : 0 ≤ K) (hd : d^2 ≤ f)
    (h1 : 0 ≤ B.sl) (h2 : 0 ≤ B.sr) (h3 : 0 ≤ B.tl)
    (hS1 : SOK m l r f B.sl s1) (hS2 : SOK m l r f B.sr s2)
    (hT1 : TOK m l r f B.tl t1) (hT2 : TOK m l r f B.tr t2)
    (hK' : K' ≤ N*K) (hc1 : c1 ≤ N*(1+2*d+f)) (hc2 : N*(1-2*d+f) ≤ c2)
    (ok : leaf K' c1 c2 s1 s2 t1 t2 = true) :
    Good B m l r f K d (rel m 1 B.tr B.sr) ∧ Good B m l r f K d (rel m 1 B.tl B.sl) := by
  have hN := N_pos
  have hf := (sq_nonneg d).trans hd
  have hc : 0 ≤ 1-2*d+f := by nlinarith [sq_nonneg (d-1)]
  have R1 := ratio_bounds hm hm' h2 hS2 hT2
  have R2 := ratio_bounds hm hm' h1 hS1 hT1
  have n1 : 0 ≤ rel m 1 B.tr B.sr := div_nonneg (sec_pos hm _).le (sec_pos hm _).le
  have n2 : 0 ≤ rel m 1 B.tl B.sl := div_nonneg (sec_pos hm _).le (sec_pos hm _).le
  have hb : 0 ≤ min B.tl (1/r) := le_min h3 (by positivity)
  have p1 := prod_le (sec_pos (Nat.succ_pos m) (1-r*B.tr)).le hT2.b hS2.g
  have p2 := prod_le (mul_nonneg hb (sec_pos (Nat.succ_pos m) _).le) hT1.w hS1.g
  have j0 : 0 ≤ rel (m+1) r B.sr B.tr := div_nonneg (sec_pos (Nat.succ_pos m) _).le (sec_pos (Nat.succ_pos m) _).le
  have w0 : 0 ≤ rel (m+1) r B.sl (min B.tl (1/r)) := div_nonneg (sec_pos (Nat.succ_pos m) _).le (sec_pos (Nat.succ_pos m) _).le
  have hQ : ((Nat.add s1.y (sh (Nat.mul t2.b s2.g)) : ℕ):ℝ) ≤ N*(rel (m+1) r B.sr B.tr + l*B.sl) := by
    have := hS1.y
    rw [show Nat.add s1.y (sh (Nat.mul t2.b s2.g)) = s1.y + sh (Nat.mul t2.b s2.g) from rfl, Nat.cast_add]
    rw [rel,div_eq_mul_inv]; linarith
  have hW : ((Nat.add s1.x (sh (Nat.mul t1.w s1.g)) : ℕ):ℝ) ≤
      N*(B.sl + min B.tl (1/r)*rel (m+1) r B.sl (min B.tl (1/r))) := by
    have := hS1.x
    rw [show Nat.add s1.x (sh (Nat.mul t1.w s1.g)) = s1.x + sh (Nat.mul t1.w s1.g) from rfl, Nat.cast_add]
    have e : min B.tl (1/r)*rel (m+1) r B.sl (min B.tl (1/r)) = min B.tl (1/r)*sec (m+1)
        (1-r*min B.tl (1/r))*(sec (m+1) (1+r*B.sl))⁻¹ := by rw [rel]; ring
    rw [e]; linarith
  have hKW := prod_le hK hK' hW
  have hA : ((mx (Nat.add s1.q s2.e) c1 : ℕ):ℝ) ≤ N*max ((1-B.sl)⁻¹+f/B.sr) (1+2*d+f) := by
    rw [mx_eq,Nat.cast_max,mul_max_of_nonneg _ _ hN.le]
    refine max_le_max ?_ hc1
    rw [show Nat.add s1.q s2.e = s1.q+s2.e from rfl,Nat.cast_add,mul_add]
    exact add_le_add hS1.q hS2.e
  have hM : N*min (1+B.tl)⁻¹ (1-2*d+f+t2.v/N) ≤ (mn t1.c (Nat.add c2 t2.v) : ℕ) := by
    rw [mn_eq,Nat.cast_min,mul_min_of_nonneg _ _ hN.le]
    refine min_le_min hT1.c ?_
    rw [show Nat.add c2 t2.v = c2+t2.v from rfl,Nat.cast_add,mul_add]
    have : N*(t2.v/N) = t2.v := by field_simp
    linarith
  have hU : N*max 0 (1-l*B.tl) ≤ t1.u := by
    rw [mul_max_of_nonneg _ _ hN.le]
    exact max_le (by simp) hT1.u
  have hq0 : 0 ≤ rel (m+1) r B.sr B.tr + l*B.sl := by positivity
  have hk0 : 0 ≤ K*(B.sl + min B.tl (1/r)*rel (m+1) r B.sl (min B.tl (1/r))) := by positivity
  rcases s1 with ⟨x1,y1,a1,g1,q1,e1⟩
  rcases s2 with ⟨x2,y2,a2,g2,q2,e2⟩
  rcases t1 with ⟨i1,b1,w1,c,v1,u⟩
  rcases t2 with ⟨i2,b2,w2,c',v,u'⟩
  have ok' : both _ _ = true := ok
  rw [both_ok] at ok'
  exact ⟨half_ok hq0 hk0 n1 (by positivity) hc hQ hKW hA hM hT2.v hU R1.1 R1.2 rfl ok'.1,
    half_ok hq0 hk0 n2 (by positivity) hc hQ hKW hA hM hT2.v hU R2.1 R2.2 rfl ok'.2⟩
end leaves

lemma square_iff (u v c : Fr) : Fr.square u v c = true ↔
    (max 0 (u.val-(v.val+c.val)))^2 ≤ 4*v.val*c.val := by
  simp only [Fr.square,vle,vpow,vsub,vadd,vmul,vnat,Nat.cast_ofNat]

theorem shifted_of {B : Bounds} {m : ℕ} {l r f K h d : Fr} (h1 : B.sl.val ≤ 1)
    (g : Good B.box m l.val r.val f.val K.val d.val h.val) :
    B.shifted m l r f K h d = true := by
  have shift : ∀ a b h u v f : ℝ, a+h*(v+2*u)-h*min (b+2*u) (1+f+v) = a+h*v-h*min b (1-2*u+f+v) := by
    intro a b h u v f
    have : min (b+2*u) (1+f+v) = min b (1-2*u+f+v)+2*u := by
      rw [← min_add_add_right]; congr 1; ring
    rw [this]; ring
  obtain ⟨g1,g2⟩ := g
  simp only [Bounds.box] at g1 g2
  simp only [Bounds.shifted,Bool.and_eq_true,square_iff,vle,vsub,vmul,vnat,Nat.cast_one,
    Nat.cast_ofNat,vhi,vlo,vinv,vadd,vdiv,vratio]
  rw [max_eq_right (sub_nonneg.mpr h1)]
  rw [← shift] at g1 g2
  rw [max_eq_right g1]
  refine ⟨⟨h1,sub_nonneg.mp g1⟩,?_⟩
  simpa only [one_div] using g2

theorem test_of {B : Bounds} {m : ℕ} {l r f K h d : Fr} (h1 : B.sl.val ≤ 1)
    (hf : f.val = 0) (hd : d.val = 0)
    (g : Good B.box m l.val r.val f.val K.val d.val h.val) : B.test m l r K h = true := by
  obtain ⟨g1,g2⟩ := g
  simp only [Bounds.box,hf,hd,zero_div,mul_zero,add_zero,sub_zero] at g1 g2
  simp only [Bounds.test,Bool.and_eq_true,square_iff,vle,vsub,vmul,vnat,Nat.cast_one,
    vhi,vlo,vinv,vadd,vratio]
  rw [max_eq_right (sub_nonneg.mpr h1),max_eq_right g1]
  refine ⟨⟨h1,sub_nonneg.mp g1⟩,?_⟩
  simpa only [one_div] using g2

/-- The integers describe the box. -/
structure Box4 (l : ℝ) (B : Bounds) (i M j n : ℕ) : Prop where
  sl : B.sl.val = i/M
  sr : B.sr.val = (i+1:ℕ)/M
  tl : B.tl.val = j/n/l
  tr : B.tr.val = (j+1:ℕ)/n/l

set_option maxHeartbeats 800000 in
theorem cornerAt_of {U W E : ℕ} (hU' : (U:ℝ) = N) (hW' : (W:ℝ) = N^2) (hE : (E:ℝ) = 1024) {P : Par} {B : Bounds} {m : ℕ} {l r f K : Fr} {d : ℝ} {s : SV} {t : TV} {i M j n : ℕ}
    (hP : POK m l.val r.val f.val K.val d P) (hm : 0 < m) (hm' : m ≤ 999) (hn : 0 < n)
    (hB : Box4 l.val B i M j n)
    (hs : SOK m l.val r.val f.val B.sr.val s) (ht : TOK m l.val r.val f.val B.tr.val t)
    (ok : cornerAt U W E P s t (j+1) n = true) : B.corner m r f K = true := by
  have hN := N_pos
  obtain ⟨hPm,hld,hrd,hfd,hln,hrn,hl,hr,hf,hK,_,_⟩ := hP
  rcases P with ⟨m',ln,ld,rn,rd,fn,fd,K',c1,c2⟩
  rcases s with ⟨x1,y1,a,g,q1,e1⟩
  rcases t with ⟨h,b,w1,c,v1,u⟩
  dsimp only at *
  unfold cornerAt at ok
  dsimp only at ok
  rw [both_ok] at ok
  obtain ⟨k2,k3⟩ := ok
  have k2 := Nat.le_of_ble_eq_true k2
  have k3 := Nat.le_of_ble_eq_true k3
  obtain ⟨bb,hbb⟩ : ∃ bb : ℕ, bb = Bool.rec U b
    (Nat.ble (Nat.mul (Nat.mul (j+1) ld) rn) (Nat.mul (Nat.mul n ln) rd)) := ⟨_,rfl⟩
  rw [← hbb] at k2 k3
  set J := sh (Nat.mul bb g) with hJ
  set H := sh (Nat.mul a h) with hH
  have rld : (0:ℝ) < ld := by exact_mod_cast hld
  have rln : (0:ℝ) < ln := by exact_mod_cast hln
  have rrd : (0:ℝ) < rd := by exact_mod_cast hrd
  have rfd : (0:ℝ) < fd := by exact_mod_cast hfd
  have r0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : r.val*B.tr.val = (((j+1:ℕ):ℝ)*ld*rn)/(n*ln*rd) := by rw [hB.tr,hl,hr]; field_simp
  have p0 : (0:ℝ) < n*ln*rd := by positivity
  have hb : (bb:ℝ) ≤ N*sec (m+1) (1-r.val*B.tr.val) ∧ N*sec (m+1) (1-r.val*B.tr.val) ≤ bb+1 := by
    cases k : Nat.ble (Nat.mul (Nat.mul (j+1) ld) rn) (Nat.mul (Nat.mul n ln) rd) with
    | true =>
      rw [k] at hbb
      have hbb : bb = b := hbb
      have k : (((j+1:ℕ):ℝ)*ld*rn) ≤ n*ln*rd := by exact_mod_cast Nat.le_of_ble_eq_true k
      rw [hbb]
      exact ⟨ht.b,ht.b' (by rw [e]; exact (div_le_one p0).mpr k)⟩
    | false =>
      rw [k] at hbb
      have hbb : bb = U := hbb
      have k : ¬ (j+1)*ld*rn ≤ n*ln*rd := by
        intro h
        have h' : Nat.ble (Nat.mul (Nat.mul (j+1) ld) rn) (Nat.mul (Nat.mul n ln) rd) = true :=
          Nat.ble_eq_true_of_le h
        rw [k] at h'
        exact Bool.false_ne_true h'
      have k : (n:ℝ)*ln*rd ≤ ((j+1:ℕ):ℝ)*ld*rn := by exact_mod_cast (not_le.mp k).le
      rw [hbb,hU',sec_zero (Nat.succ_pos m) (sub_nonpos.mpr (by rw [e]; exact (one_le_div p0).mpr k)),mul_one]
      exact ⟨le_rfl,by linarith⟩
  have sr0 := B.sr.nn
  have tr0 := B.tr.nn
  have hr0 := r.nn
  have m1 : (m:ℝ) ≤ 999 := by exact_mod_cast hm'
  have R := ratio_bounds hm (hm'.trans (by decide)) sr0 hs ht
  have a1 := sec_pos (Nat.succ_pos m) (1-r.val*B.tr.val)
  have a2 := one_le_sec (Nat.succ_pos m) (1+r.val*B.sr.val)
  have a3 : sec (m+1) (1-r.val*B.tr.val) ≤ (m+1:ℕ) := sec_le (by linarith [mul_nonneg hr0 tr0])
  have eJ : rel (m+1) r.val B.sr.val B.tr.val =
    sec (m+1) (1-r.val*B.tr.val)*(sec (m+1) (1+r.val*B.sr.val))⁻¹ := by rw [rel,div_eq_mul_inv]
  have J1 : (J:ℝ) ≤ N*rel (m+1) r.val B.sr.val B.tr.val := by
    rw [eJ]; exact prod_le a1.le hb.1 hs.g
  have J2 : N*rel (m+1) r.val B.sr.val B.tr.val ≤ J+1024 := by
    rw [eJ]
    exact le_prod (by positivity) (a3.trans (by push_cast; linarith))
      (inv_le_one_of_one_le₀ a2) hb.1 hs.g hb.2 hs.g'
  have j0 : 0 ≤ rel (m+1) r.val B.sr.val B.tr.val := by rw [eJ]; positivity
  have h0 : 0 ≤ rel m 1 B.tr.val B.sr.val := div_nonneg (sec_pos hm _).le (sec_pos hm _).le
  obtain ⟨H1,H2⟩ := R
  change (H:ℝ) ≤ _ at H1
  change _ ≤ (H:ℝ)+1024 at H2
  generalize hjj : rel (m+1) r.val B.sr.val B.tr.val = jj at *
  generalize hhh : rel m 1 B.tr.val B.sr.val = hh at *
  have hv1 : jj*hh ≤ 1 := by
    have k : ((J:ℝ)+1024)*(H+1024) ≤ N^2 := by
      have : ((J+E)*(H+E) : ℕ) ≤ W := k2
      have := (Nat.cast_le (α := ℝ)).mpr this
      rw [← hW',← hE]; push_cast at this; exact this
    have := mul_le_mul J2 H2 (by positivity) (by positivity)
    refine le_of_mul_le_mul_left (a := N^2) ?_ (by positivity)
    nlinarith
  have hV : ((sh (Nat.mul J H) : ℕ):ℝ) ≤ N*(jj*hh) := prod_le j0 J1 H1
  have hC : ((Nat.div (Nat.mul K' fn) fd : ℕ):ℝ) ≤ N*(K.val*f.val) := by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    rw [show Nat.mul K' fn = K'*fn from rfl,Nat.cast_mul,hf,← mul_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)) rfd.le
  set V := sh (Nat.mul J H) with hVd
  set C := Nat.div (Nat.mul K' fn) fd with hCd
  set D := Nat.sub U (Nat.add V C) with hD
  have kf0 := mul_nonneg K.nn f.nn
  have e6 : N*1 - N*(jj*hh+K.val*f.val) ≤ D := by
    have k : (U:ℝ) ≤ D + (V+C) := by
      have : U ≤ D+(V+C) := by rw [hD]; exact Nat.sub_le_iff_le_add.mp le_rfl
      exact_mod_cast this
    rw [hU'] at k; linarith
  have e7 : N*max 0 (1-(jj*hh+K.val*f.val)) ≤ D := by
    rw [mul_max_of_nonneg _ _ hN.le]
    exact max_le (by simp) (by linarith)
  have o2' : (D:ℝ)*D ≤ 4*(V*C) := by exact_mod_cast k3
  have hm0 : 0 ≤ N*max 0 (1-(jj*hh+K.val*f.val)) := mul_nonneg hN.le (le_max_left _ _)
  have i1 := mul_le_mul e7 e7 hm0 (Nat.cast_nonneg _)
  have i2 := mul_le_mul hV hC (Nat.cast_nonneg _) (by positivity)
  have i3 : (max 0 (1-(jj*hh+K.val*f.val)))^2 ≤ 4*(jj*hh)*(K.val*f.val) := by
    refine le_of_mul_le_mul_left (a := N^2) ?_ (by positivity)
    nlinarith
  simp only [Bounds.corner,Bool.and_eq_true,square_iff,vle,vmul,vnat,Nat.cast_one,vratio]
  rw [hjj,hhh]
  exact ⟨hv1,i3⟩

theorem corner_of {P : Par} {B : Bounds} {m : ℕ} {l r f K : Fr} {d : ℝ} {s : SV} {t : TV} {i M j n : ℕ}
    (hP : POK m l.val r.val f.val K.val d P) (hm : 0 < m) (hm' : m ≤ 999) (hn : 0 < n)
    (hB : Box4 l.val B i M j n)
    (hs : SOK m l.val r.val f.val B.sr.val s) (ht : TOK m l.val r.val f.val B.tr.val t)
    (ok : corner P s t (i+1) M (j+1) n = true) : B.corner m r f K = true :=
  cornerAt_of (by rw [up_eq,Nat.cast_one,mul_one])
    (by rw [show Nat.shiftLeft 1 96 = 1*2^96 from Nat.shiftLeft_eq 1 96,Nat.cast_mul,Nat.cast_pow,
          Nat.cast_one,Nat.cast_ofNat,one_mul,N]; norm_num)
    (by norm_num) hP hm hm' hn hB hs ht ok


section
theorem origin_of {P : Par} {B : Bounds} {m : ℕ} {l r f K δ : Fr} {d : ℝ} {s : SV} {t : TV} {i M j n : ℕ}
    (hP : POK m l.val r.val f.val K.val d P) (hM : 0 < M) (hn : 0 < n)
    (hB : Box4 l.val B i M j n)
    (ok : origin P δ.num δ.den s t (i+1) M (j+1) n = true) :
    (B.sr.le δ && B.tr.le δ) = true := by
  obtain ⟨_,hld,_,_,hln,_,hl,_,_,_,_,_⟩ := hP
  rcases P with ⟨m',ln,ld,rn,rd,fn,fd,K',c1,c2⟩
  dsimp only at *
  have ok' : both _ _ = true := ok
  rw [both_ok] at ok'
  have k1 := Nat.le_of_ble_eq_true ok'.1
  have k2 := Nat.le_of_ble_eq_true ok'.2
  have rld : (0:ℝ) < ld := by exact_mod_cast hld
  have rln : (0:ℝ) < ln := by exact_mod_cast hln
  have r0 : (0:ℝ) < n := by exact_mod_cast hn
  have rM : (0:ℝ) < M := by exact_mod_cast hM
  have rd := δ.den_pos
  have k1' : ((i+1:ℕ):ℝ)*δ.den ≤ δ.num*M := by exact_mod_cast k1
  have k2' : ((j+1:ℕ):ℝ)*ld*δ.den ≤ δ.num*(n*ln) := by exact_mod_cast k2
  rw [Bool.and_eq_true,vle,vle,hB.sr,hB.tr,hl]
  have e : ((j+1:ℕ):ℝ)/n/(ln/ld) = ((j+1:ℕ):ℝ)*ld/(n*ln) := by field_simp
  rw [e]
  unfold Fr.val
  exact ⟨(div_le_div_iff₀ rM rd).mpr k1',(div_le_div_iff₀ (by positivity) rd).mpr k2'⟩

structure Inv (m : ℕ) (l r f : ℝ) (s1 s2 : SV) (t1 t2 : TV) (i M j n : ℕ) : Prop where
  hM : i+1 ≤ M
  hn : j+1 ≤ n
  s1 : SOK m l r f ((i:ℕ)/(M:ℕ)) s1
  s2 : SOK m l r f ((i+1:ℕ)/(M:ℕ)) s2
  t1 : TOK m l r f ((j:ℕ)/(n:ℕ)/l) t1
  t2 : TOK m l r f ((j+1:ℕ)/(n:ℕ)/l) t2

lemma twice (a b : ℕ) : ((2*a : ℕ):ℝ)/((2*b : ℕ):ℝ) = a/b := by
  push_cast; exact mul_div_mul_left _ _ two_ne_zero

lemma run_succ (P : Par) (K c1 c2 : ℕ) (base : SV → TV → ℕ → ℕ → ℕ → ℕ → Bool) (k code : ℕ)
    (s1 s2 : SV) (t1 t2 : TV) (i M j n : ℕ) :
    run P K c1 c2 base (Nat.succ k) code s1 s2 t1 t2 i M j n =
    (Nat.rec (Bool.rec 0 (Nat.succ (Nat.shiftRight code 2)) (leaf K c1 c2 s1 s2 t1 t2))
      (fun o _ => Nat.rec (Bool.rec 0 (Nat.succ (Nat.shiftRight code 2)) (base s2 t2 (Nat.succ i) M (Nat.succ j) n))
        (fun o _ => Nat.rec
          (Nat.rec 0 (fun a _ => run P K c1 c2 base k a (sdat P (Nat.succ (Nat.mul 2 i)) (Nat.mul 2 M)) s2 t1 t2 (Nat.succ (Nat.mul 2 i)) (Nat.mul 2 M) j n)
            (run P K c1 c2 base k (Nat.shiftRight code 2) s1 (sdat P (Nat.succ (Nat.mul 2 i)) (Nat.mul 2 M)) t1 t2 (Nat.mul 2 i) (Nat.mul 2 M) j n))
          (fun _ _ => Nat.rec 0 (fun a _ => run P K c1 c2 base k a s1 s2 (tdat P (Nat.succ (Nat.mul 2 j)) (Nat.mul 2 n)) t2 i M (Nat.succ (Nat.mul 2 j)) (Nat.mul 2 n))
            (run P K c1 c2 base k (Nat.shiftRight code 2) s1 s2 t1 (tdat P (Nat.succ (Nat.mul 2 j)) (Nat.mul 2 n)) i M (Nat.mul 2 j) (Nat.mul 2 n))) o) o)
      (Nat.land code 3) : ℕ) := rfl

theorem run_ok {P : Par} {m : ℕ} {l r f : Fr} {K d : ℝ} {K' c1 c2 : ℕ}
    {base : SV → TV → ℕ → ℕ → ℕ → ℕ → Bool} {chk : Bounds → Tree → Bool}
    (hP : POK m l.val r.val f.val K d P) (hm : 0 < m)
    (hs : ∀ B x p q, chk B (.s x p q) = (chk {B with sr := x} p && chk {B with sl := x} q))
    (ht : ∀ B x p q, chk B (.t x p q) = (chk {B with tr := x} p && chk {B with tl := x} q))
    (hleaf : ∀ B s1 s2 t1 t2 i M j n, Inv m l.val r.val f.val s1 s2 t1 t2 i M j n →
      Box4 l.val B i M j n → leaf K' c1 c2 s1 s2 t1 t2 = true → chk B .leaf = true)
    (hbase : ∀ B s1 s2 t1 t2 i M j n, Inv m l.val r.val f.val s1 s2 t1 t2 i M j n →
      Box4 l.val B i M j n → base s2 t2 (i+1) M (j+1) n = true → chk B .base = true)
    (k : ℕ) : ∀ (code : ℕ) (s1 s2 : SV) (t1 t2 : TV) (i M j n res : ℕ) (B : Bounds),
      Inv m l.val r.val f.val s1 s2 t1 t2 i M j n → Box4 l.val B i M j n →
      run P K' c1 c2 base k code s1 s2 t1 t2 i M j n = res+1 →
      chk B (decode l k code i M j n).1 = true ∧ (decode l k code i M j n).2 = res := by
  induction k with
  | zero => intro code s1 s2 t1 t2 i M j n res B _ _ h; exact absurd h (by simp [run])
  | succ k ih =>
    intro code s1 s2 t1 t2 i M j n res B hI hB h
    have hM0 : 0 < M := by have := hI.hM; omega
    have hn0 : 0 < n := by have := hI.hn; omega
    have e1 : Nat.land code 3 = code % 4 := Nat.and_two_pow_sub_one_eq_mod code 2
    have e2 : Nat.shiftRight code 2 = code/4 := Nat.shiftRight_eq_div_pow code 2
    rw [show k+1 = Nat.succ k from rfl,run_succ,show Nat.succ (Nat.mul 2 i) = 2*i+1 from rfl,
      show Nat.mul 2 i = 2*i from rfl,show Nat.mul 2 M = 2*M from rfl,
      show Nat.succ (Nat.mul 2 j) = 2*j+1 from rfl,
      show Nat.mul 2 j = 2*j from rfl,show Nat.mul 2 n = 2*n from rfl] at h
    rw [e1,e2] at h
    rw [Fr.decode]
    dsimp only
    generalize code/4 = rest at *
    generalize code%4 = o at *
    rcases o with _|_|_|o
    ·
      rw [ite_eq_left rfl]
      cases hl : leaf K' c1 c2 s1 s2 t1 t2 with
      | false => rw [hl] at h; exact absurd h (Nat.succ_ne_zero _).symm
      | true =>
        rw [hl] at h
        exact ⟨hleaf B s1 s2 t1 t2 i M j n hI hB hl,Nat.succ.inj h⟩
    ·
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      cases hl : base s2 t2 (i+1) M (j+1) n with
      | false => dsimp only [Nat.succ_eq_add_one] at h; rw [hl] at h; exact absurd h (Nat.succ_ne_zero _).symm
      | true =>
        dsimp only [Nat.succ_eq_add_one] at h
        rw [hl] at h
        exact ⟨hbase B s1 s2 t1 t2 i M j n hI hB hl,Nat.succ.inj h⟩
    ·
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      dsimp only at h
      have hc := sdat_ok hP (i := 2*i+1) (M := 2*M) (by omega) (by have := hI.hM; omega)
      have hx : (Fr.frac (2*i+1) (2*M)).val = ((2*i+1 : ℕ):ℝ)/((2*M : ℕ):ℝ) := by
        rw [Fr.frac,vdiv,vnat,vnat]
      cases ha : run P K' c1 c2 base k rest s1 (sdat P (2*i+1) (2*M)) t1 t2 (2*i) (2*M) j n with
      | zero => rw [ha] at h; exact absurd h (Nat.succ_ne_zero _).symm
      | succ a =>
        rw [ha] at h
        have IL := ih rest _ _ _ _ _ _ _ _ a {B with sr := Fr.frac (2*i+1) (2*M)}
          ⟨by have := hI.hM; omega,hI.hn,by rw [twice]; exact hI.s1,hc,hI.t1,hI.t2⟩
          ⟨by rw [twice]; exact hB.sl,hx,hB.tl,hB.tr⟩ ha
        have he : (2*i+1+1 : ℕ) = 2*(i+1) := by ring
        have IR := ih a _ _ _ _ _ _ _ _ res {B with sl := Fr.frac (2*i+1) (2*M)}
          ⟨by have := hI.hM; omega,hI.hn,hc,by rw [he,twice]; exact hI.s2,hI.t1,hI.t2⟩
          ⟨hx,by rw [he,twice]; exact hB.sr,hB.tl,hB.tr⟩ h
        rw [IL.2]
        refine ⟨?_,IR.2⟩
        rw [hs,IL.1,IR.1]; rfl
    ·
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      dsimp only at h
      have hc := tdat_ok hP hm (j := 2*j+1) (n := 2*n) (by omega) (by have := hI.hn; omega)
      have hx : ((Fr.frac (2*j+1) (2*n)).div l).val = ((2*j+1 : ℕ):ℝ)/((2*n : ℕ):ℝ)/l.val := by
        rw [vdiv,Fr.frac,vdiv,vnat,vnat]
      cases ha : run P K' c1 c2 base k rest s1 s2 t1 (tdat P (2*j+1) (2*n)) i M (2*j) (2*n) with
      | zero => rw [ha] at h; exact absurd h (Nat.succ_ne_zero _).symm
      | succ a =>
        rw [ha] at h
        have IL := ih rest _ _ _ _ _ _ _ _ a {B with tr := (Fr.frac (2*j+1) (2*n)).div l}
          ⟨hI.hM,by have := hI.hn; omega,hI.s1,hI.s2,by rw [twice]; exact hI.t1,hc⟩
          ⟨hB.sl,hB.sr,by rw [twice]; exact hB.tl,hx⟩ ha
        have he : (2*j+1+1 : ℕ) = 2*(j+1) := by ring
        have IR := ih a _ _ _ _ _ _ _ _ res {B with tl := (Fr.frac (2*j+1) (2*n)).div l}
          ⟨hI.hM,by have := hI.hn; omega,hI.s1,hI.s2,hc,by rw [he,twice]; exact hI.t2⟩
          ⟨hB.sl,hB.sr,hx,by rw [he,twice]; exact hB.tr⟩ h
        rw [IL.2]
        refine ⟨?_,IR.2⟩
        rw [ht,IL.1,IR.1]; rfl

lemma par_ok (m : ℕ) (l r f K d : Fr) (hl : 0 < l.num) (hr : 0 < r.num) (hd : d.val^2 ≤ f.val) :
    POK m l.val r.val f.val K.val d.val (par m l r f K d) := by
  have hf0 := f.den_pos
  have hd0 := d.den_pos
  have hN := N_pos
  have hb : 0 < f.den*d.den := Nat.mul_pos f.pos d.pos
  refine ⟨rfl,l.pos,r.pos,f.pos,hl,hr,rfl,rfl,rfl,dn_le _ _,?_,?_⟩
  · refine (dn_le (f.den*d.den+f.num*d.den+2*(d.num*f.den)) (f.den*d.den)).trans (le_of_eq ?_)
    unfold Fr.val; push_cast; field_simp; ring
  · refine le_trans ?_ (((lt_dn (f.den*d.den+f.num*d.den-2*(d.num*f.den)) hb).le).trans
      (le_of_eq (Nat.cast_succ _).symm))
    apply mul_le_mul_of_nonneg_left _ hN.le
    have h1 : 0 ≤ 1-2*d.val+f.val := by nlinarith [sq_nonneg (d.val-1)]
    have h2 : 2*(d.num*f.den) ≤ f.den*d.den+f.num*d.den := by
      have : (2*((d.num:ℝ)*f.den)) ≤ f.den*d.den+f.num*d.den := by
        have e : 1-2*d.val+f.val = ((f.den:ℝ)*d.den+f.num*d.den-2*(d.num*f.den))/(f.den*d.den) := by
          unfold Fr.val; field_simp; ring
        rw [e] at h1
        have := nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h1) (inv_pos.mpr (by positivity : (0:ℝ) < f.den*d.den))
        linarith
      exact_mod_cast this
    rw [Nat.cast_sub h2]
    unfold Fr.val; push_cast; apply le_of_eq; field_simp; ring

lemma start_inv {m : ℕ} {l r f K d : ℝ} {P : Par} (hP : POK m l r f K d P) (hm : 0 < m) (hr : 0 < r) :
    Inv m l r f (SV.mk 0 0 (up P.m) (Nat.div (up 1) (Nat.succ P.m)) (up 1) 0) (sdat P 1 1)
      (TV.mk (Nat.div (up 1) P.m) (up (Nat.succ P.m)) 0 (up 1) 0 (up 1)) (tdat P 1 1) 0 1 0 1 := by
  have hN := N_pos
  have rm : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨le_rfl,le_rfl,?_,sdat_ok hP (by decide) (by decide),?_,tdat_ok hP hm (by decide) (by decide)⟩
  · rw [hP.hm]
    have h := both_bounds (a := 1) (Nat.succ_pos m) rfl
    have e : ((1:ℕ):ℝ)/(m.succ : ℕ) = ((m+1 : ℕ):ℝ)⁻¹ := by rw [Nat.cast_one,one_div]
    rw [e] at h
    constructor <;> simp only [Nat.cast_zero,zero_div,mul_zero,sub_zero,add_zero,sec_one,up_eq,Nat.cast_one,
      inv_one,mul_one,div_zero,le_refl]
    · linarith
    · exact h.1
    · exact h.2
  · rw [hP.hm]
    have h := both_bounds (a := 1) hm rfl
    have e : ((1:ℕ):ℝ)/(m : ℕ) = (m:ℝ)⁻¹ := by rw [Nat.cast_one,one_div]
    rw [e] at h
    have hr' : min (0:ℝ) (1/r) = 0 := min_eq_left (by positivity)
    constructor <;> simp only [Nat.cast_zero,zero_div,mul_zero,zero_mul,hr',sub_zero,add_zero,sec_one,up_eq,Nat.cast_one,
      inv_one,mul_one,div_zero,le_refl]
    · exact h.1
    · exact h.2
    · intro _; exact (lt_add_one _).le

theorem tree_ok {m : ℕ} {l r : Fr} {p : PriceTree} (hm : 0 < m) (hm' : m ≤ 999)
    (hl : 0 < l.num) (hr : 0 < r.num) (ok : tree m l r p = true) : p.check m l r = true := by
  have rl : 0 < l.val := div_pos (by exact_mod_cast hl) l.den_pos
  have rr : 0 < r.val := div_pos (by exact_mod_cast hr) r.den_pos
  have v1 : (nat 1).val = 1 := by simp
  have rootBox : Box4 l.val (root l) 0 1 0 1 := by
    constructor <;> simp [root,one_div]
  unfold tree at ok
  dsimp only at ok
  unfold PriceTree.check
  dsimp only
  cases hz : p.slack.le (nat 0) with
  | false =>
    rw [hz] at ok
    have ok' : both _ _ = true := ok
    rw [both_ok] at ok'
    obtain ⟨o1,o2⟩ := ok'
    have hd : p.d.val^2 ≤ p.slack.val := by simpa using o1
    have hP := par_ok m l r p.slack p.ceiling p.d hl hr hd
    rw [ite_eq_right (by decide),Bool.and_eq_true]
    refine ⟨o1,?_⟩
    obtain ⟨res,hres⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true o2)
    rw [Nat.add_comm] at hres
    refine (run_ok (chk := fun B T => T.positive m l r p.slack p.ceiling p.d B) hP hm
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_ 64 _ _ _ _ _ _ _ _ _ res (root l)
      (start_inv hP hm rr) rootBox hres).1
    · intro B s1 s2 t1 t2 i M j n hI hB ok
      have g := leaf_ok (B := B.box) hm (hm'.trans (by decide)) rl rr p.ceiling.nn hd B.sl.nn B.sr.nn B.tl.nn
        (by simp only [Bounds.box]; rw [hB.sl]; exact hI.s1) (by simp only [Bounds.box]; rw [hB.sr]; exact hI.s2)
        (by simp only [Bounds.box]; rw [hB.tl]; exact hI.t1) (by simp only [Bounds.box]; rw [hB.tr]; exact hI.t2)
        hP.hK hP.c1 hP.c2 ok
      have h1 : B.sl.val ≤ 1 := by
        rw [hB.sl]; exact div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_succ_le hI.hM)) (Nat.cast_nonneg _)
      change (B.shifted m l r p.slack p.ceiling (Fr.ratio m (nat 1) B.tr B.sr) p.d &&
        B.shifted m l r p.slack p.ceiling (Fr.ratio m (nat 1) B.tl B.sl) p.d) = true
      rw [Bool.and_eq_true]
      exact ⟨shifted_of h1 (by rw [vratio,v1]; exact g.1),
        shifted_of h1 (by rw [vratio,v1]; exact g.2)⟩
    · intro B s1 s2 t1 t2 i M j n hI hB ok
      exact corner_of hP hm hm' (Nat.lt_of_lt_of_le (Nat.succ_pos _) hI.hn) hB
        (by rw [hB.sr]; exact hI.s2) (by rw [hB.tr]; exact hI.t2) ok
  | true =>
    rw [hz] at ok
    have ok' : both _ _ = true := ok
    rw [both_ok] at ok'
    obtain ⟨o1,o2⟩ := ok'
    rw [ite_eq_left rfl,Bool.and_eq_true]
    refine ⟨o1,?_⟩
    have hf : p.slack.val = 0 := le_antisymm (by simpa using hz) p.slack.nn
    have h0 : (nat 0).val = 0 := by simp
    have hd : (nat 0).val^2 ≤ p.slack.val := by rw [h0,hf]; norm_num
    have hP := par_ok m l r p.slack p.ceiling (nat 0) hl hr hd
    obtain ⟨res,hres⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true o2)
    rw [Nat.add_comm] at hres
    refine (run_ok (chk := fun B T => T.check m l r p.ceiling p.d B) hP hm
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_ 64 _ _ _ _ _ _ _ _ _ res (root l)
      (start_inv hP hm rr) rootBox hres).1
    · intro B s1 s2 t1 t2 i M j n hI hB ok
      have g := leaf_ok (B := B.box) hm (hm'.trans (by decide)) rl rr p.ceiling.nn hd B.sl.nn B.sr.nn B.tl.nn
        (by simp only [Bounds.box]; rw [hB.sl]; exact hI.s1) (by simp only [Bounds.box]; rw [hB.sr]; exact hI.s2)
        (by simp only [Bounds.box]; rw [hB.tl]; exact hI.t1) (by simp only [Bounds.box]; rw [hB.tr]; exact hI.t2)
        hP.hK hP.c1 hP.c2 ok
      have h1 : B.sl.val ≤ 1 := by
        rw [hB.sl]; exact div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_succ_le hI.hM)) (Nat.cast_nonneg _)
      change (B.test m l r p.ceiling (Fr.ratio m (nat 1) B.tr B.sr) &&
        B.test m l r p.ceiling (Fr.ratio m (nat 1) B.tl B.sl)) = true
      rw [Bool.and_eq_true]
      exact ⟨test_of h1 hf h0 (by rw [vratio,v1]; exact g.1),
        test_of h1 hf h0 (by rw [vratio,v1]; exact g.2)⟩
    · intro B s1 s2 t1 t2 i M j n hI hB ok
      exact origin_of hP (Nat.lt_of_lt_of_le (Nat.succ_pos _) hI.hM) (Nat.lt_of_lt_of_le (Nat.succ_pos _) hI.hn) hB ok

/-- Passing fixed-point runs prove the original exact check. The two trees are
separate arguments so that adjacent strips can share one. -/
theorem strip_ok {b : PriceStrip} {m : ℕ} (e : ends b m = true)
    (h5 : tree m b.lower b.upper b.first = true) (h6 : tree m b.lower b.upper b.last = true) :
    b.check m = true := by
  unfold ends at e
  simp only [both_ok] at e
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := e
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have pos (x : Fr) (h : 1 ≤ x.num) : (!x.le (nat 0)) = true := by
    have hx : ¬ x.le (nat 0) = true := by
      rw [vle,vnat,Nat.cast_zero,not_le]
      exact div_pos (by exact_mod_cast h) x.den_pos
    rw [Bool.eq_false_iff.mpr hx]; rfl
  unfold PriceStrip.check
  rw [pos _ h3,pos _ h4,tree_ok h1 h2 h3 h4 h5,tree_ok h1 h2 h3 h4 h6]
  rfl
end

end
end TwoColours.Reduced.Fast
