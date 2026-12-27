module

public import CrossBiased.Hazard

@[expose] public section
open Finset Real
namespace CrossBiased
noncomputable section
def c₀ := √(2/π)
theorem cpos : 0 < c₀ := by unfold c₀; positivity
theorem csq : c₀^2 = 2/π := Real.sq_sqrt (by positivity)
variable {L i : ℕ} {K x : ℝ}

theorem fair_reflect (hi : i ≤ L) : bin L (1/2) (L-i) = bin L (1/2) i := by
  rw [fair_bin _ _ (by omega),fair_bin _ _ hi,Nat.choose_symm hi]

theorem tail_reflect (hi : i ≤ L+1) :
    tail L (1/2) i + tail L (1/2) (L+1-i) = 1 := by
  unfold tail
  conv_lhs => rhs; rw [←sum_range_reflect]
  rw [←sum_add_distrib]
  trans ((1:ℝ)/2+(1-1/2))^L
  · rw [add_pow]
    apply sum_congr rfl
    intro j hj
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [Nat.add_sub_cancel, fair_reflect h]
    by_cases e : i ≤ j
    · rw [if_pos e,if_neg (by omega),add_zero]
      unfold bin atom
      ring
    rw [if_neg e,if_pos (by omega),zero_add]
    unfold bin atom
    ring
  norm_num

theorem center_close (L : ℕ) :
    √(L:ℝ)*bin L (1/2) (L/2) ≤ c₀ ∧
    (L:ℝ)*(c₀-√(L:ℝ)*bin L (1/2) (L/2)) ≤ 2*c₀ := by
  obtain ⟨u,v⟩ := central_envelope L
  rw [←csq] at u v
  let z := √(L:ℝ)*bin L (1/2) (L/2)
  have e : z^2 = (L:ℝ)*bin L (1/2) (L/2)^2 := by
    unfold z; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have a : 0 ≤ z := mul_nonneg (sqrt_nonneg _) (fair_nonneg ..)
  have b : z ≤ c₀ := by nlinarith [cpos]
  refine ⟨b,?_⟩
  change (L:ℝ)*(c₀-z) ≤ _
  apply le_of_mul_le_mul_right _ cpos
  have d : (L:ℝ)*(c₀^2-z^2) ≤ 2*z^2 := by
    rw [e]; linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) L)]
  linarith only [d,pow_le_pow_left₀ a b 2,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (mul_nonneg a (sub_nonneg.mpr b))]

theorem fair_close (hi : i ≤ L) (hd : |2*(i:ℝ)-L| ≤ K) :
    (L:ℝ)*|√(L:ℝ)*bin L (1/2) i-c₀| ≤ (2+K^2)*c₀ := by
  have h : (L:ℝ)*(bin L (1/2) (L/2)-bin L (1/2) i) ≤ K^2*bin L (1/2) (L/2) := by
    have e := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at e
    apply le_trans _ (mul_le_mul_of_nonneg_right e (fair_nonneg ..))
    by_cases le : L/2 ≤ i
    · exact fair_drop le hi
    have f := fair_drop (show L/2 ≤ L-i by omega) (by omega)
    rw [fair_reflect hi,Nat.cast_sub hi] at f
    linarith only [f]
  obtain ⟨a,b⟩ := center_close L
  rw [abs_of_nonpos (sub_nonpos.mpr
    ((mul_le_mul_of_nonneg_left (fair_central_max hi) (sqrt_nonneg _)).trans a))]
  linarith only [b,mul_le_mul_of_nonneg_left h (sqrt_nonneg (L:ℝ)),
    mul_le_mul_of_nonneg_left a (sq_nonneg K)]

theorem fair_tail_close (hi : i ≤ L) (hp : 1 ≤ i)
    (hd : |2*(i:ℝ)-L-1| ≤ K) :
    (L:ℝ)*|√(L:ℝ)*(tail L (1/2) i-1/2)+(2*(i:ℝ)-L-1)*c₀/2| ≤
      K*(2+(K+1)^2)*c₀ := by
  have hk := (abs_nonneg _).trans hd
  let F (j : ℕ) := √(L:ℝ)*(tail L (1/2) j-1/2)+(2*(j:ℝ)-L-1)*c₀/2
  have h (a b : ℕ) (ha : a ≤ b) (hb : b ≤ L) (hl : -K ≤ 2*(a:ℝ)-L-1)
      (hu : 2*(b:ℝ)-L-1 ≤ K) :
      (L:ℝ)*|F a-F b| ≤ ((b:ℝ)-a)*(2+(K+1)^2)*c₀ := by
    induction b,ha using Nat.le_induction with
    | base => simp
    | succ b le ih =>
      push_cast at hu ⊢
      have he : (a:ℝ) ≤ b := by exact_mod_cast le
      have d : F b-F (b+1) = √(L:ℝ)*bin L (1/2) b-c₀ := by
        unfold F
        rw [split_tail (show b ≤ L by omega)]
        push_cast; ring
      have e := fair_close (show b ≤ L by omega)
        (show |2*(b:ℝ)-L| ≤ K+1 by rw [abs_le]; constructor <;> linarith)
      have u := mul_le_mul_of_nonneg_left (abs_sub_le (F a) (F b) (F (b+1)))
        (Nat.cast_nonneg (α := ℝ) L)
      rw [d] at u
      linarith only [ih (by omega) (by linarith),e,u]
  let j := L+1-i
  have hj : (j:ℝ) = L+1-(i:ℝ) := by unfold j; rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hf : F j = -F i := by
    unfold F
    rw [hj]
    have a : tail L (1/2) j = 1-tail L (1/2) i := by
      unfold j; linarith only [tail_reflect (show i ≤ L+1 by omega)]
    rw [a]; ring
  change (L:ℝ)*|F i| ≤ _
  rw [abs_le] at hd
  have w : 0 ≤ (2+(K+1)^2)*c₀ := by have := cpos; positivity
  rcases le_total i j with e|e
  · have u := h i j e (by unfold j; omega) hd.1 (by linarith)
    rw [hf,sub_neg_eq_add,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
    linarith only [u,mul_le_mul_of_nonneg_right (show (j:ℝ)-i ≤ 2*K by linarith) w]
  have u := h j i e hi (by linarith) hd.2
  rw [abs_sub_comm,hf,sub_neg_eq_add,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
  linarith only [u,mul_le_mul_of_nonneg_right (show (i:ℝ)-j ≤ 2*K by linarith) w]

theorem low_factor (lo : 2*i ≤ L) (x : ℝ) :
    bin L x i = bin L (1/2) i * (1-(1-2*x)^2)^i * (2*(1-x))^(L-2*i) := by
  have h : i ≤ L := by omega
  have e := tilted_factor (show L ≤ 2*(L-i) by omega) (by omega) (1-x)
  rw [fair_reflect h,show 2*(L-i)-L = L-2*i by omega,Nat.sub_sub_self h,
    show (1-2*(1-x))^2 = (1-2*x)^2 by ring] at e
  rw [←e,bin,bin,Nat.choose_symm h,atom,atom,Nat.sub_sub_self h,sub_sub_cancel,mul_comm (x^i)]

theorem tilt_abs (hi : i ≤ L) (hd : |2*(i:ℝ)-L| ≤ K) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hu : L*(1-2*x) ≤ K) (hL : 2*K^2 ≤ L) :
    (L:ℝ)*|bin L x i - bin L (1/2) i| ≤ 2*K^2*bin L (1/2) i := by
  have hn := fair_nonneg L i
  have u : 0 ≤ 1-2*x := by linarith
  have v : 0 ≤ (L:ℝ)*(1-2*x) := by positivity
  have w := pow_le_pow_left₀ v hu 2
  have z := v.trans hu
  rw [abs_le] at hd
  by_cases h : L ≤ 2*i
  · have d := tilted_drop h hi hx hx'
    rw [abs_sub_comm,abs_of_nonneg d.1]
    have a := mul_le_mul hd.2 hu v z
    linarith only [mul_le_mul_of_nonneg_left d.2 (Nat.cast_nonneg (α := ℝ) L),
      mul_le_mul_of_nonneg_right a hn,mul_le_mul_of_nonneg_right w hn]
  have le : 2*i ≤ L := by omega
  let A := (1-(1-2*x)^2)^i
  let B := (2*(1-x))^(L-2*i)
  let D := (2*x)^(L-2*i)
  have ha : 0 ≤ 1-(1-2*x)^2 := by nlinarith
  have a : 0 ≤ A := pow_nonneg ha _
  have a' : A ≤ 1 := pow_le_one₀ ha (by nlinarith)
  have b : 1 ≤ B := one_le_pow₀ (by linarith)
  have d : 0 ≤ D := by unfold D; positivity
  have e : B*D ≤ 1 := by
    unfold B D; rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have g : (L:ℝ)*(1-A) ≤ K^2 := by
    have f := one_add_mul_le_pow (show -2 ≤ -((1-2*x)^2) by linarith) i
    rw [←sub_eq_add_neg] at f
    unfold A
    have l : (i:ℝ) ≤ L := by exact_mod_cast hi
    linarith only [w,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) L),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sub_nonneg.mpr l)) (sq_nonneg (1-2*x))]
  have f := one_add_mul_le_pow (show -2 ≤ -(1-2*x) by linarith) (L-2*i)
  rw [show 1 + -(1-2*x) = 2*x by ring,Nat.cast_sub le] at f
  push_cast at f
  have fd : (L:ℝ)*(1-D) ≤ K^2 := by
    unfold D
    linarith only [mul_le_mul (show (L:ℝ)-2*i ≤ K by linarith) hu v z,
      mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) L)]
  have bd : (L:ℝ)*(B-1) ≤ 2*K^2 := by
    have bp : 0 ≤ B-1 := by linarith
    linarith only [mul_le_mul_of_nonneg_right fd bp,fd,mul_le_mul_of_nonneg_right hL bp,
      mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) L)]
  rw [low_factor le x,mul_assoc,show ∀ r s : ℝ, r*s-r = r*(s-1) from fun r s => by ring,
    abs_mul,abs_of_nonneg hn,mul_left_comm,mul_comm _ (bin L (1/2) i)]
  apply mul_le_mul_of_nonneg_left _ hn
  change (L:ℝ)*|A*B-1| ≤ _
  rw [←abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),←abs_mul,abs_le]
  constructor
  · linarith only [g,sq_nonneg K,mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (mul_nonneg a (sub_nonneg.mpr b))]
  · linarith only [bd,mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (mul_nonneg (sub_nonneg.mpr a') (show 0 ≤ B by linarith))]

theorem atom_close (hi : i ≤ L) (hd : |2*(i:ℝ)-L| ≤ K) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hu : L*(1-2*x) ≤ K) (hL : 2*K^2 ≤ L) :
    (L:ℝ)*|√(L:ℝ)*bin L x i-c₀| ≤ (2+3*K^2)*c₀ := by
  have a := mul_le_mul_of_nonneg_left (tilt_abs hi hd hx hx' hu hL) (sqrt_nonneg (L:ℝ))
  have b := (mul_le_mul_of_nonneg_left (fair_central_max hi) (sqrt_nonneg _)).trans
    (center_close L).1
  have d := abs_sub_le (√(L:ℝ)*bin L x i) (√(L:ℝ)*bin L (1/2) i) c₀
  rw [←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at d
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) L),
    a,mul_le_mul_of_nonneg_left b (sq_nonneg K),fair_close hi hd]

theorem slope_close (hi : i ≤ L) (hd : |2*(i:ℝ)-L| ≤ K) (hx : 1/4 ≤ x) (hx' : x ≤ 1/2)
    (hu : L*(1-2*x) ≤ K) (hL : 2*K^2 ≤ L) :
    |√(L:ℝ)*(i*bin L x i/x)-L*c₀| ≤ (4*(2+3*K^2)+6*K)*c₀ := by
  have h := atom_close hi hd (by linarith) hx' hu hL
  have he : |(i:ℝ)-L*x| ≤ 3*K/2 := by
    rw [abs_le] at hd ⊢
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (show 0 ≤ 1-2*x by linarith)]
  have e := abs_add_le ((i:ℝ)*(√(L:ℝ)*bin L x i-c₀)) (((i:ℝ)-L*x)*c₀)
  rw [abs_mul (i:ℝ),abs_mul _ c₀,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),abs_of_pos cpos,
    show (i:ℝ)*(√(L:ℝ)*bin L x i-c₀)+((i:ℝ)-L*x)*c₀ =
      (√(L:ℝ)*(i*bin L x i/x)-L*c₀)*x by have : 0 < x := (by linarith); field_simp; ring,
    abs_mul,abs_of_pos (by linarith : 0 < x)] at e
  have a : (i:ℝ) ≤ L := by exact_mod_cast hi
  linarith only [e,mul_le_mul_of_nonneg_right he cpos.le,
    (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans h,
    mul_le_mul_of_nonneg_left hx (abs_nonneg (√(L:ℝ)*(i*bin L x i/x)-L*c₀))]

def err (K : ℝ) := ((K+1)*(2+(K+1+1)^2) + K*(4*(2+3*K^2)+6*K))*c₀

theorem expansion (hi : i ≤ L) (hp : 1 ≤ i) (hd : |2*(i:ℝ)-L| ≤ K)
    (hx : 1/4 ≤ x) (hx' : x < 1/2) (hu : L*(1-2*x) ≤ K) (hL : 2*K^2 ≤ L) :
    (L:ℝ)*|√(L:ℝ)*(tail L x i-1/2)+((2*(i:ℝ)-L-1)/2+L*(1/2-x))*c₀| ≤ err K := by
  obtain ⟨u,⟨a,b⟩,e⟩ := tail_slope hi (by linarith : 0 < x) (by norm_num) hx'
  have d := slope_close hi hd (hx.trans a.le) b.le (by
    linarith only [hu,mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg (α := ℝ) L)]) hL
  have f := fair_tail_close hi hp (show |2*(i:ℝ)-L-1| ≤ K+1 by
    rw [abs_le] at hd ⊢; constructor <;> linarith)
  have g := mul_le_mul (show (L:ℝ)*(1/2-x) ≤ K by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sub_nonneg.mpr hx'.le)])
    d (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [show tail L x i = tail L (1/2) i - (1/2-x)*(i*bin L u i/u) by linarith only [e],
    show ∀ A B : ℝ, √(L:ℝ)*(A-(1/2-x)*B-1/2)+((2*(i:ℝ)-L-1)/2+L*(1/2-x))*c₀ =
      (√(L:ℝ)*(A-1/2)+(2*(i:ℝ)-L-1)*c₀/2) - (1/2-x)*(√(L:ℝ)*B-L*c₀)
      from fun A B => by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _))
  rw [abs_mul,abs_of_pos (sub_pos.mpr hx')]
  unfold err
  linarith only [f,g]
end
end CrossBiased
