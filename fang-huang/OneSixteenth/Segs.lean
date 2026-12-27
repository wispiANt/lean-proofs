module
public import OneSixteenth.Rows

@[expose] public section


/-! From finitely many checked cells to a bound for products of cosines over all vectors. -/
namespace FangHuang
open Finset Real

/-- Repeated rounded squaring at scale `10^12`. -/
def sqN : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => fN (x*x/1000000000000+1) fun y => sqN n y

/-- Upper bound for `10^9 exp (-t/10^9)`. -/
def expU (t : ℕ) : ℕ :=
  fN (t*1000/256) fun s => fN (1000000000000 - s + s*s/2000000000000 + 1) fun x => sqN 8 x / 1000 + 1

theorem nat_div_lt_real (a b : ℕ) (c : ℝ) (hc : 0 < c) (hb : (b:ℝ) = c) : (a:ℝ) / c ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have b0 : 0 < b := by rw [← Nat.cast_pos (α := ℝ), hb]; exact hc
  have := Nat.lt_div_mul_add (a := a) b0
  rw [div_le_iff₀ hc, ← hb]
  exact_mod_cast (by nlinarith : a ≤ (a/b+1)*b)

theorem sqN_spec : ∀ (n X : ℕ) (x : ℝ), 0 ≤ x → x ≤ (X:ℝ)/10^12 → x^(2^n) ≤ (sqN n X : ℝ)/10^12 := by
  intro n
  induction n with
  | zero => intro X x _ h; simpa [sqN] using h
  | succ n ih =>
    intro X x h0 h
    rw [sqN, fN_eq, pow_succ, mul_comm, pow_mul]
    apply ih _ _ (by positivity)
    have a := nat_div_lt_real (X*X) 1000000000000 (10^12) (by norm_num) (by norm_num)
    calc x^2 ≤ ((X:ℝ)/10^12)^2 := by gcongr
      _ = (((X*X:ℕ):ℝ)/10^12)/10^12 := by push_cast; ring
      _ ≤ _ := by push_cast at a ⊢; gcongr

theorem exp_neg_quad {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y^2/2 := by
  have h := quadratic_le_exp_of_nonneg hy
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith [sq_nonneg (y-1)])]
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (y-1)])]
  nlinarith [pow_nonneg hy 4]

theorem expU_spec (t : ℕ) : exp (-((t:ℝ)/10^9)) ≤ (expU t : ℝ)/10^9 := by
  unfold expU
  simp only [fN_eq]
  set s := t*1000/256 with hs
  set X := 1000000000000 - s + s*s/2000000000000 + 1 with hX
  have a : (s:ℝ) ≤ t*1000/256 := by
    have := nat_div_real (t*1000) 256 256 (by norm_num) (by norm_num)
    rw [hs]; push_cast at this ⊢; exact this
  have b : exp (-((s:ℝ)/10^12)) ≤ (X:ℝ)/10^12 := by
    refine (exp_neg_quad (by positivity)).trans ?_
    have c := nat_div_lt_real (s*s) 2000000000000 (2*10^12) (by norm_num) (by norm_num)
    have d : (1000000000000:ℝ) - s ≤ ((1000000000000 - s : ℕ):ℝ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast (le_tsub_add : (1000000000000:ℕ) ≤ 1000000000000 - s + s)
    rw [le_div_iff₀ (by norm_num), hX]
    push_cast at c ⊢
    have : (1 - (s:ℝ)/10^12 + ((s:ℝ)/10^12)^2/2)*10^12 = 1000000000000 - s + (s:ℝ)*s/(2*10^12) := by ring
    rw [this]; linarith
  have e := sqN_spec 8 X _ (exp_pos _).le b
  rw [← exp_nat_mul] at e
  have f := nat_div_lt_real (sqN 8 X) 1000 1000 (by norm_num) (by norm_num)
  calc exp (-((t:ℝ)/10^9)) ≤ exp (((2^8:ℕ):ℝ) * -((s:ℝ)/10^12)) := by
        apply exp_le_exp.mpr; push_cast; linarith
    _ ≤ _ := e
    _ = (sqN 8 X:ℝ)/1000/10^9 := by ring
    _ ≤ _ := by push_cast; gcongr

/-- Six numbers, one for each frequency. -/
abbrev Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def six (v : Six) : ℕ → ℕ
  | 1 => v.1 | 2 => v.2.1 | 3 => v.2.2.1 | 4 => v.2.2.2.1 | 5 => v.2.2.2.2.1 | _ => v.2.2.2.2.2

/-- Exponent available from the large coordinates. -/
def bigE (q u0 u1 : ℕ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (α, β) :: l => max (q*α + (if 0 ≤ β then β*(40000-(u1:ℤ)) else β*(40000-(u0:ℤ)))/10000) (bigE q u0 u1 l)

theorem bigE_nonneg (q u0 u1 : ℕ) (l : List (ℤ × ℤ)) : 0 ≤ bigE q u0 u1 l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih.trans (le_max_right _ _)

theorem bigE_spec {ι : Type*} (B : Finset ι) (b : ι → ℝ) (k q u0 u1 : ℕ) (V : ℝ) (hq : B.card = q)
    (hV : ∑ i ∈ B, b i ^ 2 = V) (h0 : 4 - (u1:ℝ)/10000 ≤ V) (h1 : V ≤ 4 - (u0:ℝ)/10000)
    (hb : ∀ i ∈ B, 1/2 ≤ b i ∧ b i ≤ 1548/1536) (l : List (ℤ × ℤ))
    (hl : ∀ d ∈ l, Line k 768 1548 d.1 d.2) :
    ∏ i ∈ B, |cos (k * π * b i / 3)| ≤ exp (-((bigE q u0 u1 l : ℝ)/10^9)) := by
  induction l with
  | nil =>
    simp only [bigE, Int.cast_zero, zero_div, neg_zero, exp_zero]
    exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => abs_cos_le_one _)
  | cons d l ih =>
    have ih := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
    obtain ⟨α, β⟩ := d
    rw [bigE]
    rcases max_choice (q*α + (if 0 ≤ β then β*(40000-(u1:ℤ)) else β*(40000-(u0:ℤ)))/10000) (bigE q u0 u1 l) with e | e <;> rw [e]
    · have h := hl (α, β) List.mem_cons_self
      calc ∏ i ∈ B, |cos (k * π * b i / 3)| ≤ ∏ i ∈ B, exp (-((α + β * (b i)^2)/10^9)) :=
            prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => h (b i) (by have := (hb i hi).1; norm_num; linarith) (by exact_mod_cast (hb i hi).2)
        _ = exp (-((q*α + β*V)/10^9)) := by
            rw [← exp_sum]; congr 1
            rw [sum_neg_distrib, ← sum_div, sum_add_distrib, sum_const, hq, nsmul_eq_mul, ← mul_sum, hV]
        _ ≤ _ := by
            apply exp_le_exp.mpr; apply neg_le_neg; gcongr
            push_cast
            gcongr
            have gen : ∀ Q : ℤ, ((Q/10000 : ℤ):ℝ) ≤ (Q:ℝ)/10000 := fun Q => by
              rw [le_div_iff₀ (by norm_num)]
              exact_mod_cast Int.ediv_mul_le Q (by norm_num)
            refine (gen _).trans ?_
            split_ifs with hβ
            · have : (0:ℝ) ≤ β := by exact_mod_cast hβ
              have := mul_le_mul_of_nonneg_left h0 this
              push_cast; linarith
            · have : (β:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hβ).le
              have := mul_le_mul_of_nonpos_left h1 this
              push_cast; linarith
    · exact ih

/-- A group of small coordinates with its six slopes. -/
abbrev GroupD := ℕ × ℕ × Six

/-- Weight of a coefficient, zero when the sign of the product is unfavourable to it. -/
def wgt (c : ℤ) (known : Bool) (pos : Bool) : ℕ :=
  if known && (if pos then decide (c < 0) else decide (0 < c)) then 0 else c.natAbs

theorem wgt_spec (c : ℤ) (known pos : Bool) (p A : ℝ) (hp : |p| ≤ A)
    (h : known = true → if pos then 0 ≤ p else p ≤ 0) : (c:ℝ) * p ≤ (wgt c known pos : ℝ) * A := by
  have gen : (c:ℝ) * p ≤ (c.natAbs:ℝ) * A := by
    have : ((c.natAbs:ℕ):ℝ) = |(c:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]
    calc (c:ℝ)*p ≤ |(c:ℝ)*p| := le_abs_self _
      _ = |(c:ℝ)| * |p| := abs_mul _ _
      _ ≤ _ := by gcongr
  unfold wgt
  cases known
  · simpa using gen
  · have h := h rfl
    cases pos
    · simp only [Bool.true_and, Bool.false_eq_true, if_false, decide_eq_true_eq] at h ⊢
      split_ifs with hc
      · have : (0:ℝ) < c := by exact_mod_cast hc
        push_cast; nlinarith
      · exact gen
    · simp only [Bool.true_and, if_true, decide_eq_true_eq] at h ⊢
      split_ifs with hc
      · have : (c:ℝ) < 0 := by exact_mod_cast hc
        push_cast; nlinarith
      · exact gen

/-- The six weights. `ev` is the parity of the number of large coordinates, `mid` tells whether some
coordinate lies in `(3/8, 1/2]`, and `sg` is the sign of the product that is still free. -/
def wgts (r : RowD) (ev mid sg : Bool) : Six :=
  (wgt r.2.1 false true, wgt r.2.2.1 (!mid) sg, wgt r.2.2.2.1 true ev,
    wgt r.2.2.2.2.1 true (if mid then sg else ev), wgt r.2.2.2.2.2.1 false true, wgt r.2.2.2.2.2.2 false true)

def grpOK (mid : Bool) (u0 u1 : ℕ) (T : ℕ) (e w : Six) (g : GroupD) : Bool :=
  (!mid && decide (576 < g.2.1)) || decide (u1 * 2359296 < g.1*g.1*10000) ||
    decide (w.1 * expU (e.1 + u0*g.2.2.1/10000) + w.2.1 * expU (e.2.1 + u0*g.2.2.2.1/10000)
      + w.2.2.1 * expU (e.2.2.1 + u0*g.2.2.2.2.1/10000) + w.2.2.2.1 * expU (e.2.2.2.1 + u0*g.2.2.2.2.2.1/10000)
      + w.2.2.2.2.1 * expU (e.2.2.2.2.1 + u0*g.2.2.2.2.2.2.1/10000)
      + w.2.2.2.2.2 * expU (e.2.2.2.2.2 + u0*g.2.2.2.2.2.2.2/10000) ≤ T)

/-- Abstract statement of a group check. -/
def GrpBound (mid : Bool) (u : ℝ) (T : ℝ) (E w : ℕ → ℝ) (g : GroupD) : Prop :=
  (mid = false → g.2.1 ≤ 576) → ((g.1:ℝ)/1536)^2 ≤ u →
    ∑ k ∈ Icc 1 6, w k * exp (-((E k + u * six g.2.2 k)/10^9)) ≤ T

theorem sum_six (f : ℕ → ℝ) : ∑ k ∈ Icc 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [sum_Icc_succ_top]

theorem grpOK_spec (mid : Bool) (u0 u1 T : ℕ) (e w : Six) (g : GroupD) (h : grpOK mid u0 u1 T e w g = true)
    (u : ℝ) (hu0 : (u0:ℝ)/10000 ≤ u) (hu1 : u ≤ (u1:ℝ)/10000) :
    GrpBound mid u ((T:ℝ)/10^9) (fun k => six e k) (fun k => six w k) g := by
  intro hm hg
  simp only [grpOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with (⟨h1, h2⟩ | h) | h
  · have := hm h1; omega
  · exfalso
    have h' : (u1:ℝ) * 2359296 < g.1*g.1*10000 := by exact_mod_cast h
    have : ((g.1:ℝ)/1536)^2 ≤ (u1:ℝ)/10000 := hg.trans hu1
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)] at this
    nlinarith
  · have t (e l : ℕ) : exp (-(((e:ℝ) + u * l)/10^9)) ≤ (expU (e + u0*l/10000) : ℝ)/10^9 := by
      refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (expU_spec _)
      gcongr
      push_cast
      gcongr
      have := nat_div_real (u0*l) 10000 10000 (by norm_num) (by norm_num)
      refine this.trans ?_
      push_cast
      calc (u0:ℝ)*l/10000 = (u0:ℝ)/10000*l := by ring
        _ ≤ u*l := by gcongr
    have h' : ((w.1 * expU (e.1 + u0*g.2.2.1/10000) + w.2.1 * expU (e.2.1 + u0*g.2.2.2.1/10000)
      + w.2.2.1 * expU (e.2.2.1 + u0*g.2.2.2.2.1/10000) + w.2.2.2.1 * expU (e.2.2.2.1 + u0*g.2.2.2.2.2.1/10000)
      + w.2.2.2.2.1 * expU (e.2.2.2.2.1 + u0*g.2.2.2.2.2.2.1/10000)
      + w.2.2.2.2.2 * expU (e.2.2.2.2.2 + u0*g.2.2.2.2.2.2.2/10000) : ℕ):ℝ) ≤ T := by exact_mod_cast h
    rw [sum_six]
    simp only [six]
    have m (w e l : ℕ) := mul_le_mul_of_nonneg_left (t e l) (Nat.cast_nonneg (α := ℝ) w)
    have m1 := m w.1 e.1 g.2.2.1
    have m2 := m w.2.1 e.2.1 g.2.2.2.1
    have m3 := m w.2.2.1 e.2.2.1 g.2.2.2.2.1
    have m4 := m w.2.2.2.1 e.2.2.2.1 g.2.2.2.2.2.1
    have m5 := m w.2.2.2.2.1 e.2.2.2.2.1 g.2.2.2.2.2.2.1
    have m6 := m w.2.2.2.2.2 e.2.2.2.2.2 g.2.2.2.2.2.2.2
    push_cast at h'
    rw [le_div_iff₀ (by norm_num)]
    linarith

/-- Convexity of the exponential: it is enough to test all the mass in one group. -/
theorem jensen_groups {ι : Type*} (R : Finset ι) (b : ι → ℝ) (u T : ℝ) (E w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (mid : Bool) (gs : List GroupD) (hu : ∑ i ∈ R, b i ^ 2 = u)
    (hgs : ∀ g ∈ gs, GrpBound mid u T E w g)
    (g : ι → GroupD) (hg : ∀ i ∈ R, g i ∈ gs) (hg0 : ∀ i ∈ R, ((g i).1:ℝ)/1536 ≤ b i)
    (hgm : mid = false → ∀ i ∈ R, (g i).2.1 ≤ 576)
    (g0 : GroupD) (h0 : g0 ∈ gs) (h00 : g0.1 = 0) (h01 : g0.2.1 ≤ 576) :
    ∑ k ∈ Icc 1 6, w k * (exp (-(E k/10^9)) * ∏ i ∈ R, exp (-((six (g i).2.2 k * b i ^ 2)/10^9))) ≤ T := by
  have usum (i : ι) (hi : i ∈ R) : b i ^ 2 ≤ u := by
    rw [← hu]; exact single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) hi
  rcases (show 0 ≤ u by rw [← hu]; positivity).eq_or_lt with h | h
  · have z (i : ι) (hi : i ∈ R) : b i ^ 2 = 0 := le_antisymm ((usum i hi).trans h.ge) (sq_nonneg _)
    have := hgs g0 h0 (fun _ => h01) (by rw [h00, ← h]; simp)
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun k _ => ?_
    rw [prod_congr rfl fun i hi => by rw [z i hi, mul_zero, zero_div, neg_zero, exp_zero], prod_const_one, mul_one, ← h,
      zero_mul, add_zero]
  · have J (k : ℕ) : ∏ i ∈ R, exp (-((six (g i).2.2 k * b i ^ 2)/10^9)) ≤
        ∑ i ∈ R, b i ^ 2 / u * exp (-((u * six (g i).2.2 k)/10^9)) := by
      rw [← exp_sum]
      have := convexOn_exp.map_sum_le (t := R) (w := fun i => b i ^ 2 / u) (p := fun i => -((u * six (g i).2.2 k)/10^9))
        (fun i _ => by positivity) (by rw [← sum_div, hu, div_self h.ne']) (fun i _ => Set.mem_univ _)
      simp only [smul_eq_mul] at this
      refine le_trans (le_of_eq ?_) this
      congr 1
      refine sum_congr rfl fun i _ => ?_
      field_simp
    calc _ ≤ ∑ k ∈ Icc 1 6, w k * (exp (-(E k/10^9)) * ∑ i ∈ R, b i ^ 2 / u * exp (-((u * six (g i).2.2 k)/10^9))) := by
          refine sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (J k) (exp_pos _).le) (hw k)
      _ = ∑ i ∈ R, b i ^ 2 / u * ∑ k ∈ Icc 1 6, w k * exp (-((E k + u * six (g i).2.2 k)/10^9)) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
          rw [add_div, neg_add, exp_add]; ring
      _ ≤ ∑ i ∈ R, b i ^ 2 / u * T := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine hgs _ (hg i hi) (fun hm => hgm hm i hi) ?_
          exact (pow_le_pow_left₀ (by positivity) (hg0 i hi) 2).trans (usum i hi)
      _ = T := by rw [← sum_mul, ← sum_div, hu, div_self h.ne', one_mul]

theorem prod_sign {ι : Type*} [DecidableEq ι] (s B : Finset ι) (hB : B ⊆ s) (f : ι → ℝ) (h1 : ∀ i ∈ B, f i ≤ 0)
    (h2 : ∀ i ∈ s \ B, 0 ≤ f i) : if B.card % 2 = 0 then 0 ≤ ∏ i ∈ s, f i else ∏ i ∈ s, f i ≤ 0 := by
  rw [← prod_sdiff hB]
  have a : 0 ≤ ∏ i ∈ s \ B, f i := prod_nonneg h2
  have b : 0 ≤ ∏ i ∈ B, -f i := prod_nonneg fun i hi => by linarith [h1 i hi]
  rw [prod_neg] at b
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul] at b
    exact mul_nonneg a b
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow] at b
    exact mul_nonpos_of_nonneg_of_nonpos a (by linarith)

end FangHuang
