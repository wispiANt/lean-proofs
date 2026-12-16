module

public import OrdinaryDiversity.Coverage

@[expose] public section

namespace FranklWang.Barrier

/-- Enclosure of a real number in raw ticks, for fixed noise coordinates X,Y. -/
def Rep (a : A) (X Y t : ℝ) :=
  |t - (a.c + a.x*X + a.y*Y)| ≤ (a.err : ℝ)

variable {a b : A} {X Y t u : ℝ}

private theorem abs_int (x : Int) : ((x.natAbs : Int) : ℝ) = |(x : ℝ)| := by
  rw [Int.natCast_natAbs,Int.cast_abs]

private theorem unit_mul {u : ℝ} (hu : |u| ≤ 1) (v : ℝ) : |v*u| ≤ |v| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hu

theorem Rep.radius (h : Rep a X Y t) (hx : |X| ≤ 1) (hy : |Y| ≤ 1) :
    |t - (a.c : ℝ)| ≤ (rad a : ℝ) := by
  unfold rad
  rw [Int.cast_add,Int.cast_add,abs_int,abs_int]
  unfold Rep at h
  apply abs_le.mpr
  have h₁ := abs_le.mp (unit_mul hx a.x)
  have h₂ := abs_le.mp (unit_mul hy a.y)
  have h₃ := abs_le.mp h
  constructor <;> linarith

theorem Rep.bounds (h : Rep a X Y t) (hx : |X| ≤ 1) (hy : |Y| ≤ 1) :
    (lo a : ℝ) ≤ t ∧ t ≤ (hi a : ℝ) := by
  unfold lo hi
  rw [Int.cast_sub,Int.cast_add]
  have := abs_le.mp (h.radius hx hy)
  constructor <;> linarith

theorem Rep.positive (h : Rep a X Y t) (hx : |X| ≤ 1) (hy : |Y| ≤ 1)
    (hp : pos a = true) : 0 < t := by
  have g : 0 < lo a := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
  exact lt_of_lt_of_le (by exact_mod_cast g) (h.bounds hx hy).1

theorem Rep.add (h : Rep a X Y t) (g : Rep b X Y u) : Rep (a+b) X Y (t+u) := by
  change |t+u-(((a.c+b.c : Int) : ℝ)+((a.x+b.x : Int) : ℝ)*X+((a.y+b.y : Int) : ℝ)*Y)| ≤
    ((a.err+b.err : Int) : ℝ)
  push_cast
  unfold Rep at h g
  rw [abs_le] at h g ⊢
  constructor <;> linarith

theorem Rep.neg (h : Rep a X Y t) : Rep (-a) X Y (-t) := by
  change |-t-(((-a.c : Int) : ℝ)+((-a.x : Int) : ℝ)*X+((-a.y : Int) : ℝ)*Y)| ≤ a.err
  push_cast
  unfold Rep at h
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem Rep.scaleBy (h : Rep a X Y t) (i : Int) : Rep (scale i a) X Y (i*t) := by
  unfold Rep scale
  dsimp
  simp only [Int.cast_mul,abs_int]
  convert mul_le_mul_of_nonneg_left h (abs_nonneg (i : ℝ)) using 1
  rw [← abs_mul]
  congr 1
  ring

private theorem rounding {d : Int} (hd : 0 < d) (i : Int) :
    0 ≤ (i : ℝ) - ((i/d : Int) : ℝ)*d ∧ (i : ℝ) - ((i/d : Int) : ℝ)*d ≤ d := by
  have h : ((i/d : Int) : ℝ)*d ≤ i := by exact_mod_cast Int.ediv_mul_le i hd.ne'
  have g : (i : ℝ) < (((i/d : Int) : ℝ)+1)*d := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self i hd
  constructor <;> linarith

private theorem rounded {d c x y E : Int} {ok : Bool} (hd : 0 < d)
    (hx : |X| ≤ 1) (hy : |Y| ≤ 1)
    (h : |(d : ℝ)*t - (c + x*X + y*Y)| ≤ (E : ℝ)) :
    Rep ⟨c/d,x/d,y/d,E/d+4,ok⟩ X Y t := by
  have aux (i : Int) (z : ℝ) (hz : |z| ≤ 1) :
      |((i : ℝ) - ((i/d : Int) : ℝ)*d)*z| ≤ (d : ℝ) := by
    apply (unit_mul hz _).trans
    rw [abs_of_nonneg (rounding hd i).1]
    exact (rounding hd i).2
  unfold Rep
  dsimp
  rw [Int.cast_add,Int.cast_ofNat]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ hd'
  conv_lhs => lhs; rw [← abs_of_pos hd'] -- pull the positive denominator inside
  rw [← abs_mul,abs_le]
  have ax := abs_le.mp (aux x X hx)
  have ay := abs_le.mp (aux y Y hy)
  have ac := rounding hd c
  have ae := (rounding hd E).2
  have ah := abs_le.mp h
  constructor <;> linarith

theorem Rep.product (h : Rep a X Y t) (g : Rep b X Y u) (hx : |X| ≤ 1) (hy : |Y| ≤ 1) :
    Rep (a*b) X Y (t*u/S) := by
  have hS : 0 < S := by decide
  have hp : (0 : ℝ) < S := by exact_mod_cast hS
  apply rounded hS hx hy
  rw [mul_div_cancel₀ _ hp.ne']
  simp only [Int.cast_add,Int.cast_mul,abs_int]
  have h₁ := mul_le_mul_of_nonneg_left h (abs_nonneg (b.c : ℝ))
  have h₂ := mul_le_mul_of_nonneg_left g (abs_nonneg (a.c : ℝ))
  have h₃ := mul_le_mul (h.radius hx hy) (g.radius hx hy) (abs_nonneg _)
    ((abs_nonneg _).trans (h.radius hx hy))
  rw [← abs_mul,abs_le] at h₁ h₂ h₃
  rw [abs_le]
  constructor <;> linarith

theorem Rep.byNat {i : Int} (h : Rep a X Y t) (hi : 0 < i)
    (hx : |X| ≤ 1) (hy : |Y| ≤ 1) : Rep (divN a i) X Y (t/i) := by
  apply rounded hi hx hy
  have g : (0 : ℝ) < i := by exact_mod_cast hi
  rw [mul_div_cancel₀ _ g.ne']
  exact h

private theorem slope_error {d : Int} (hd : 0 < d) (i : Int) {z : ℝ} (hz : |z| ≤ 1) :
    |((i : ℝ) - ((i/d : Int) : ℝ)*d)*z| ≤ (d : ℝ) := by
  apply (unit_mul hz _).trans
  rw [abs_of_nonneg (rounding hd i).1]
  exact (rounding hd i).2

private theorem adjust {d i j E D : Int} {ok : Bool} {w : Int} (hd : 0 < d)
    (hD : 0 < D) (hx : |X| ≤ 1) (hy : |Y| ≤ 1)
    (h : |(d : ℝ)*(t-w) - (i*X+j*Y)| * D ≤ (E : ℝ) + d*D) :
    Rep ⟨w,i/d,j/d,E/(d*D)+4,ok⟩ X Y t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have ax := mul_le_mul_of_nonneg_right (slope_error hd i hx) hD'.le
  have ay := mul_le_mul_of_nonneg_right (slope_error hd j hy) hD'.le
  rw [← abs_of_pos hD',← abs_mul,abs_le,abs_of_pos hD'] at ax ay h
  have ae := (rounding (mul_pos hd hD) E).2
  rw [Int.cast_mul] at ae
  unfold Rep
  dsimp
  rw [Int.cast_add,Int.cast_ofNat]
  apply le_of_mul_le_mul_left _ (mul_pos hd' hD')
  conv_lhs => lhs; rw [← abs_of_pos (mul_pos hd' hD')]
  rw [← abs_mul,abs_le]
  constructor <;> linarith

theorem Rep.reciprocal (h : Rep a X Y t) (hx : |X| ≤ 1) (hy : |Y| ≤ 1)
    (hl : 0 < lo a) : Rep (inv a) X Y ((S : ℝ)^2/t) := by
  have lp : (0 : ℝ) < lo a := by exact_mod_cast hl
  have lt := (h.bounds hx hy).1
  have ht := lp.trans_le lt
  have hr := h.radius hx hy
  have hr' := (abs_nonneg _).trans hr
  have cp : (0 : ℝ) < a.c := by
    unfold lo at lp
    rw [Int.cast_sub] at lp
    linarith
  have cp' : 0 < a.c := by exact_mod_cast cp
  apply adjust (mul_pos cp' cp') hl hx hy
  simp only [Int.cast_mul,Int.cast_add,Int.cast_neg]
  have hc := rounding cp' (S*S)
  rw [Int.cast_mul] at hc
  have cr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2 cp.le) lp.le
  have cl := mul_nonneg (mul_nonneg hc.1 cp.le) lp.le
  have er := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (sq_nonneg (S : ℝ))) lp.le
  have f : (t-(a.c : ℝ))^2 ≤ (rad a : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have fh : (t-(a.c : ℝ))^2 * lo a / t ≤ (rad a : ℝ)^2 := by
    rw [div_le_iff₀ ht]
    exact mul_le_mul f lt lp.le (sq_nonneg _)
  have fh' := mul_le_mul_of_nonneg_left fh (sq_nonneg (S : ℝ))
  have fl : 0 ≤ (S : ℝ)^2*((t-a.c)^2 * lo a / t) := by positivity
  have ident : (a.c : ℝ)*a.c*((S : ℝ)^2/t)*lo a =
      (S : ℝ)^2*((t-a.c)^2 * lo a / t) + (S : ℝ)^2*(2*a.c-t)*lo a := by
    field_simp
    ring
  rw [← abs_of_nonneg (sq_nonneg (S : ℝ)),← abs_mul,← abs_of_pos lp,← abs_mul,
    abs_le,abs_of_pos lp,abs_of_nonneg (sq_nonneg (S : ℝ))] at er
  conv_lhs => rhs; rw [← abs_of_pos lp]
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [cl,cr,er,fl,fh',ident]

private theorem S_pos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by decide)

private theorem bracket_real {x : Int} {v : Nat} (h : bracket x v = true) :
    (v : ℝ)^2 ≤ (x : ℝ)*S ∧ (x : ℝ)*S < ((v : ℝ)+1)^2 := by
  simp only [bracket,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn := mul_nonneg h.1.1 (show 0 ≤ S by decide)
  have u : (v : Int)*v ≤ x*S := by
    rw [← Int.toNat_of_nonneg hn]
    exact_mod_cast h.1.2
  have w : x*S < ((v : Int)+1)*(v+1) := by
    rw [← Int.toNat_of_nonneg hn]
    exact_mod_cast h.2
  rw [pow_two,pow_two]
  exact ⟨by exact_mod_cast u, by exact_mod_cast w⟩

/-- The exact root is any nonnegative solution to u² = S*t. The implementation
only proposes a Newton iterate. Its success flag certifies all three brackets. -/
theorem Rep.squareRoot (h : Rep a X Y t) (hx : |X| ≤ 1) (hy : |Y| ≤ 1)
    (ok : (root a).ok = true) (hu : 0 ≤ u) (he : u^2 = t*S) :
    Rep (root a) X Y u := by
  simp only [root,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,_⟩,hv⟩,hc⟩,hl⟩,hh⟩ := ok
  let v : Int := rt a.c
  let k := max ((rt (hi a) : Int)+1-v) (v-rt (lo a))
  have hk : |u-(v : ℝ)| ≤ (k : ℝ) := by
    have gl := (bracket_real hl).1.trans
      (mul_le_mul_of_nonneg_right (h.bounds hx hy).1 S_pos.le)
    have gh := (mul_le_mul_of_nonneg_right (h.bounds hx hy).2 S_pos.le).trans_lt
      (bracket_real hh).2
    have x : (rt (lo a) : ℝ) ≤ u := by nlinarith
    have y : u ≤ (rt (hi a) : ℝ)+1 := by nlinarith [Nat.cast_nonneg (α := ℝ) (rt (hi a))]
    have g : (v : ℝ) - rt (lo a) ≤ k := by exact_mod_cast (le_max_right _ _ :
      v-(rt (lo a) : Int) ≤ k)
    have j : (rt (hi a) : ℝ)+1-v ≤ k := by exact_mod_cast (le_max_left _ _ :
      (rt (hi a) : Int)+1-v ≤ k)
    rw [abs_le]
    constructor <;> linarith
  have sqe : (u-(v : ℝ))^2 ≤ (k : ℝ)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  have center : (v : ℝ)^2 ≤ (a.c : ℝ)*S := by simpa [v] using (bracket_real hc).1
  have err := mul_le_mul_of_nonneg_left h S_pos.le
  rw [← abs_of_pos S_pos,← abs_mul,abs_le,abs_of_pos S_pos] at err
  have hd : 0 < 2*v := by exact mul_pos (by decide) hv
  let E := a.c*S-v*v+a.err*S+k*k
  have g : |(((2*v : Int) : ℝ)*(u-v)) -
      (((S*a.x : Int) : ℝ)*X+((S*a.y : Int) : ℝ)*Y)| ≤ (E : ℝ) := by
    unfold E
    rw [abs_le]
    push_cast
    constructor <;> linarith only [err,center,sqe,sq_nonneg (u-(v : ℝ)),he]
  have hd' : (0 : ℝ) < ((2*v : Int) : ℝ) := by exact_mod_cast hd
  have ax := slope_error hd (S*a.x) hx
  have ay := slope_error hd (S*a.y) hy
  have ae := (rounding hd E).2
  rw [abs_le] at ax ay g
  change |u - ((v : ℝ) + ((S*a.x/(2*v) : Int) : ℝ)*X +
    ((S*a.y/(2*v) : Int) : ℝ)*Y)| ≤ ((E/(2*v)+3 : Int) : ℝ)
  rw [Int.cast_add,Int.cast_ofNat]
  apply le_of_mul_le_mul_left _ hd'
  conv_lhs => lhs; rw [← abs_of_pos hd']
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [ax,ay,ae,g]

theorem Rep.clipped (h : Rep a X Y t) (hx : |X| ≤ 1) (hy : |Y| ≤ 1) :
    Rep (clip a) X Y (max 0 t) := by
  obtain ⟨l,r⟩ := h.bounds hx hy
  unfold clip
  split
  · next g =>
      have : t ≤ 0 := r.trans (by exact_mod_cast g)
      simp [Rep,max_eq_left this]
  split
  · next g =>
      have : 0 ≤ t := le_trans (by exact_mod_cast g) l
      rwa [max_eq_right this]
  next _ _ =>
    have w : (0 : ℝ) ≤ hi a := by exact_mod_cast (show 0 ≤ hi a by omega)
    have e : ((hi a/2 : Int) : ℝ) ≤ (((hi a+1)/2 : Int) : ℝ) := by
      exact_mod_cast (show hi a/2 ≤ (hi a+1)/2 by omega)
    have g : (hi a : ℝ) ≤ ((hi a/2 : Int) : ℝ) + (((hi a+1)/2 : Int) : ℝ) := by
      exact_mod_cast (show hi a ≤ hi a/2 + (hi a+1)/2 by omega)
    simp only [Rep,Int.cast_zero,zero_mul,add_zero,abs_le]
    constructor <;> linarith [max_le w r,le_max_left (0 : ℝ) t]

end FranklWang.Barrier
