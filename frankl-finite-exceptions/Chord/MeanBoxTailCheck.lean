module

public import Chord.MeanBoxTail

@[expose] public section

/-! The integer form of the tail test, once for each test and band, and the
statement for every a > 0. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- Real description of a test, independent of any box. `f` is δ or 1-δ. -/
structure Param (T : Test) (μ f M V h : ℝ) : Prop where
  slope : 1048576*f = T.fp-T.fn
  target : (T.tp : ℝ)+T.k₁*μ-T.tn ≤ (if T.lo then -1 else 1)*(1048576*M)
  level : (T.v₀ : ℝ)-T.v₁*μ ≤ 1048576*V
  cap : 1048576*(1048576*(h*V)) ≤ (T.n₀+T.n₁*μ)*(1048576-(T.n₀+T.n₁*μ))
  low : 1048576*μ ≤ T.n₀+T.n₁*μ
  step₀ : 0 ≤ h
  step : 1048576*h ≤ T.hm

/-- c with hV ≤ cθ -/
def capRate (pos : Bool) (m₀ m₁ : ℕ) (T : Test) : ℕ :=
  if pos then T.n₀+(T.n₁*m₁+16383)/16384 else
    if m₀ = 0 then T.n₁ else (T.n₀+(T.n₁*m₀+16383)/16384)*(1048576-(T.n₀+T.n₁*m₀/16384))/(64*m₀)+1

/-- The band conditions of a test. -/
def bandOK (m₀ m₁ : ℕ) (T : Test) : Bool :=
  Nat.ble (T.v₁*m₁/16384+2) T.v₀ && Nat.ble (T.n₀+(T.n₁*m₁+16383)/16384) 524288 &&
    (Nat.ble 1 m₀ || Nat.ble T.n₀ 0)

/-- `r₀` bounds r from below, `q` bounds e^{-u} from above and `rh` bounds r on the positive side. -/
def tailOK (pos : Bool) (m₀ m₁ r₀ q rh : ℕ) (T : Test) : Bool :=
  let c := capRate pos m₀ m₁ T
  let D := if 1048576 ≤ c then c else c+(q*(1048576-c)/1048576+1)
  let V := T.v₀-(T.v₁*m₁/16384+1)
  let K := V*1048575/D+T.fp-T.fn
  let A := T.A₀+16*T.A₁
  let bv := T.b*1048576/V+1
  let P := A*K+(if T.lo then T.fp else T.fn)*524288
  let N := (T.A₀/16+1+2*T.A₁)*1048576+(if T.lo then T.fn else T.fp+1)*1048576+
    (if T.lo = pos then (T.b*1048576/(16*D)+1)*1048576+(bv*(T.fp+1)/16+1) else bv*T.fn/16+1)
  let P₀ := (T.tp+T.k₁*m₀/16384)*1048576
  let N₀ := (A+T.tn)*1048576+(if T.lo = pos then 0 else bv*32768)
  Nat.ble (1048576*1048576) (K*r₀) && Nat.ble (N*r₀+N₀*1048576) (P*r₀+P₀*1048576) &&
    (Nat.ble N P || (pos && Nat.ble (N*rh+N₀*1048576) (P*rh+P₀*1048576))) &&
    (T.lo != pos || Nat.ble (T.b*1048576) (16*(A*V)))

theorem good_of_param {T : Test} {top bot : ℕ} {μ f M V h : ℝ} (P : Param T μ f M V h)
    (hB : bandOK bot top T = true) : Good T top μ f M V h := by
  intro m₀ m₁ h₀ h₁ ht
  simp only [bandOK,Bool.and_eq_true] at hB
  have b₁ := Nat.le_of_ble_eq_true hB.1.1
  have b₂ := Nat.le_of_ble_eq_true hB.1.2
  have hv : T.v₁*m₁/16384 ≤ T.v₁*top/16384 := Nat.div_le_div_right (Nat.mul_le_mul_left _ ht)
  have hn : T.n₀+(T.n₁*m₁+16383)/16384 ≤ T.n₀+(T.n₁*top+16383)/16384 :=
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)) _
  have hy₁ : T.n₀+(T.n₁*m₁+16383)/16384 ≤ 524288 := hn.trans b₂
  have hy : (T.n₀ : ℝ)+T.n₁*μ ≤ ((T.n₀+(T.n₁*m₁+16383)/16384 : ℕ) : ℝ) := by
    have h₂ : T.n₁*m₁ ≤ 16384*((T.n₁*m₁+16383)/16384) := by omega
    have h₃ : (T.n₁ : ℝ)*m₁ ≤ 16384*((T.n₁*m₁+16383)/16384 : ℕ) := by exact_mod_cast h₂
    have h₄ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) T.n₁)
    rw [Nat.cast_add]; linarith
  refine ⟨P.slope,?_,?_,by omega,hy₁.trans (by norm_num),?_,P.step₀,P.step⟩
  · have := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) T.k₁); linarith [P.target]
  · have := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) T.v₁); linarith [P.level]
  · refine P.cap.trans ?_
    have h₂ : ((T.n₀+(T.n₁*m₁+16383)/16384 : ℕ) : ℝ) ≤ 524288 := by exact_mod_cast hy₁
    nlinarith

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num

theorem capRate_sound {pos : Bool} {m₀ m₁ : ℕ} {T : Test} {μ f M V h : ℝ} (P : Param T μ f M V h)
    (hB : bandOK m₀ m₁ T = true) (h₀ : (m₀ : ℝ)/16384 ≤ μ) (h₁ : μ ≤ (m₁ : ℝ)/16384) (hμ : 0 < μ) :
    h*V ≤ (capRate pos m₀ m₁ T : ℝ)/1048576*tilt pos μ := by
  simp only [bandOK,Bool.and_eq_true] at hB
  have b₂ := Nat.le_of_ble_eq_true hB.1.2
  have hup {m : ℕ} : (T.n₁ : ℝ)*(m/16384) ≤ ((T.n₁*m+16383)/16384 : ℕ) := by
    have h₂ : T.n₁*m ≤ 16384*((T.n₁*m+16383)/16384) := by omega
    have h₃ : (T.n₁ : ℝ)*m ≤ 16384*((T.n₁*m+16383)/16384 : ℕ) := by exact_mod_cast h₂
    linarith
  have hy : (T.n₀ : ℝ)+T.n₁*μ ≤ ((T.n₀+(T.n₁*m₁+16383)/16384 : ℕ) : ℝ) := by
    have h₄ := mul_le_mul_of_nonneg_left h₁ (c T.n₁)
    rw [Nat.cast_add]; linarith [hup (m := m₁)]
  have hy₂ : (T.n₀ : ℝ)+T.n₁*μ ≤ 524288 := hy.trans (by exact_mod_cast b₂)
  have hy₀ : (0 : ℝ) ≤ T.n₀+T.n₁*μ := by have := c T.n₀; have := mul_nonneg (c T.n₁) hμ.le; linarith
  suffices hs : ((T.n₀ : ℝ)+T.n₁*μ)*(1048576-(T.n₀+T.n₁*μ)) ≤ 1048576*((capRate pos m₀ m₁ T : ℝ)*tilt pos μ) by
    have := P.cap
    rw [div_mul_eq_mul_div,le_div_iff₀ hH]; linarith
  cases pos
  · simp only [capRate,tilt,Bool.false_eq_true,ite_false]
    split_ifs with hm
    · have hn : T.n₀ = 0 := by
        rcases Bool.or_eq_true _ _ |>.mp hB.2 with h | h
        · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
        · exact Nat.le_zero.mp (Nat.le_of_ble_eq_true h)
      rw [hn] at hy₀ ⊢; push_cast at hy₀ ⊢; nlinarith
    · have hm₀ : 0 < m₀ := Nat.pos_of_ne_zero hm
      have hmr : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
      set yc := T.n₀+(T.n₁*m₀+16383)/16384 with hyc
      set yf := T.n₀+T.n₁*m₀/16384 with hyf
      have e₁ : (T.n₀ : ℝ)+T.n₁*(m₀/16384) ≤ yc := by rw [hyc,Nat.cast_add]; linarith [hup (m := m₀)]
      have e₂ : (yf : ℝ) ≤ T.n₀+T.n₁*(m₀/16384) := by
        have := fl (T.n₁*m₀) 16384; rw [hyf]; push_cast at this ⊢; linarith
      have e₃ : (T.n₀ : ℝ)+T.n₁*(m₀/16384) ≤ T.n₀+T.n₁*μ := by linarith [mul_le_mul_of_nonneg_left h₀ (c T.n₁)]
      have hyfN : yf ≤ 1048576 := by
        have : (yf : ℝ) ≤ 1048576 := by linarith
        exact_mod_cast this
      have e₄ := cl (yc*(1048576-yf)) (d := 64*m₀) (by omega)
      rw [Nat.cast_mul,Nat.cast_sub hyfN,div_le_iff₀ (by positivity)] at e₄
      have e₅ : (T.n₀+T.n₁*μ)*(m₀/16384 : ℝ) ≤ (T.n₀+T.n₁*(m₀/16384))*μ := by
        nlinarith [mul_le_mul_of_nonneg_left h₀ (c T.n₀)]
      have e₆ : (T.n₀+T.n₁*μ)*(m₀/16384 : ℝ)*(1048576-(T.n₀+T.n₁*μ)) ≤ (yc*μ)*(1048576-yf) :=
        mul_le_mul (e₅.trans (mul_le_mul_of_nonneg_right e₁ hμ.le)) (by linarith) (by linarith) (mul_nonneg (c yc) hμ.le)
      have e₇ := mul_le_mul_of_nonneg_right e₄ hμ.le
      change _ ≤ 1048576*(((Nat.succ (yc*(1048576-yf)/(64*m₀)) : ℕ) : ℝ)*μ)
      have hmm : (0 : ℝ) < m₀/16384 := by positivity
      refine le_of_mul_le_mul_right ?_ hmm
      push_cast at e₇ ⊢; linarith
  · simp only [capRate,tilt,ite_true]
    have h₂ : 1048576-((T.n₀ : ℝ)+T.n₁*μ) ≤ 1048576*(1-μ) := by linarith [P.low]
    have := mul_le_mul hy h₂ (by linarith) (c _)
    linarith

/-- The two coefficients of the affine bound against their integers. -/
theorem tail_numbers {lo same : Prop} [Decidable lo] [Decidable same] {fp fn A₀ A₁ b D Vn K K₁ tp tn t₀ : ℕ} {sM : ℝ}
    (hD : 0 < D) (hV : 0 < Vn) (hK₁ : K = K₁+fp-fn) (hK : fn ≤ K₁+fp) (hM : (tp+t₀ : ℕ)-(tn : ℝ) ≤ -(1048576*sM)) :
    (((A₀+16*A₁)*K+(if lo then fp else fn)*524288 : ℕ) : ℝ)-
        (((A₀/16+1+2*A₁)*1048576+(if lo then fn else fp+1)*1048576+
          (if same then (b*1048576/(16*D)+1)*1048576+((b*1048576/Vn+1)*(fp+1)/16+1) else (b*1048576/Vn+1)*fn/16+1) : ℕ) : ℝ) ≤
      1048576*1048576*(((A₀ : ℝ)/1048576+16*(A₁/1048576))*((K₁ : ℝ)/1048576+(fp/1048576-fn/1048576))+
        (if lo then (fp : ℝ)/1048576/2-fn/1048576 else (fn : ℝ)/1048576/2-fp/1048576-1/1048576)-(A₀ : ℝ)/1048576/16-2*(A₁/1048576)-
        (if same then (b : ℝ)/1048576/(16*(D/1048576))+(b : ℝ)/1048576/(Vn/1048576)*(fp/1048576+1/1048576)/16
          else (b : ℝ)/1048576/(Vn/1048576)*(fn/1048576)/16)) ∧
    (((tp+t₀)*1048576 : ℕ) : ℝ)-(((A₀+16*A₁+tn)*1048576+(if same then 0 else (b*1048576/Vn+1)*32768) : ℕ) : ℝ) ≤
      1048576*1048576*(-((A₀ : ℝ)/1048576+16*(A₁/1048576))-sM-(if same then 0 else (b : ℝ)/1048576/(Vn/1048576)/32)) := by
  have hVr : (0 : ℝ) < Vn := by exact_mod_cast hV
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have b₁ : (b : ℝ)/1048576/(Vn/1048576) ≤ (b*1048576/Vn+1 : ℕ)/1048576 :=
    part_bV (V := (Vn : ℝ)/1048576) hV (by linarith)
  have b₂ := cl (b*1048576) (d := 16*D) (by omega)
  have b₃ := cl ((b*1048576/Vn+1)*(fp+1)) (d := 16) (by norm_num)
  have b₄ := cl ((b*1048576/Vn+1)*fn) (d := 16) (by norm_num)
  have b₅ := cl A₀ (d := 16) (by norm_num)
  have hKr : (K : ℝ) = K₁+fp-fn := by rw [hK₁,Nat.cast_sub hK,Nat.cast_add]
  generalize hB : b*1048576/Vn+1 = B at *
  have e : (b : ℝ)/1048576/(16*(D/1048576)) = b*1048576/(16*D)/1048576 := by field_simp
  have c₁ := mul_le_mul_of_nonneg_right b₁ (add_nonneg (c fp) zero_le_one)
  have c₂ := mul_le_mul_of_nonneg_right b₁ (c fn)
  rw [e]
  push_cast at b₂ b₃ b₄ b₅ hM
  constructor
  · by_cases h₁ : lo <;> by_cases h₂ : same <;> simp only [h₁,h₂,ite_true,ite_false] <;> push_cast <;>
      rw [hKr] <;> linarith
  · by_cases h₂ : same <;> simp only [h₂,ite_true,ite_false] <;> push_cast <;> linarith

/-- An affine function which is nonnegative at the ends of its range. -/
theorem affine_check {P N P₀ N₀ r₀ rh : ℕ} {x y r : ℝ} {pos : Bool} (hx : (P : ℝ)-N ≤ 1048576*1048576*x)
    (hy : (P₀ : ℝ)-N₀ ≤ 1048576*1048576*y) (hr₀ : (r₀ : ℝ) ≤ 1048576*r) (hrh : pos = true → 1048576*r ≤ rh)
    (h₁ : Nat.ble (N*r₀+N₀*1048576) (P*r₀+P₀*1048576) = true)
    (h₂ : (Nat.ble N P || (pos && Nat.ble (N*rh+N₀*1048576) (P*rh+P₀*1048576))) = true) : 0 ≤ x*r+y := by
  have k₁ : (N : ℝ)*r₀+N₀*1048576 ≤ P*r₀+P₀*1048576 := by exact_mod_cast Nat.le_of_ble_eq_true h₁
  have hr : 0 ≤ 1048576*r := (c r₀).trans hr₀
  have hxr := mul_le_mul_of_nonneg_right hx hr
  suffices h : 0 ≤ ((P : ℝ)-N)*(1048576*r)+(P₀-N₀)*1048576 by linarith
  rcases le_total (N : ℝ) P with h | h
  · have := mul_le_mul_of_nonneg_left hr₀ (sub_nonneg.mpr h); linarith
  · rcases Bool.or_eq_true _ _ |>.mp h₂ with h' | h'
    · have h₃ : (N : ℝ) ≤ P := by exact_mod_cast Nat.le_of_ble_eq_true h'
      have h₄ : (P : ℝ)-N = 0 := by linarith
      rw [h₄]; have : (N : ℝ) = P := by linarith
      rw [this] at k₁; linarith
    · obtain ⟨hp,h₃⟩ := (Bool.and_eq_true _ _).mp h'
      have k₂ : (N : ℝ)*rh+N₀*1048576 ≤ P*rh+P₀*1048576 := by exact_mod_cast Nat.le_of_ble_eq_true h₃
      have := mul_le_mul_of_nonneg_left (hrh hp) (sub_nonneg.mpr h); linarith

private theorem regroup {A κ σ x y z r sM c : ℝ} (h : 0 ≤ (A*κ+σ-x-y-z)*r+(-A-sM-c)) :
    0 ≤ (A*κ+σ-x-y-z)*r-A-sM-c := by linarith

theorem tail_sound {pos : Bool} {m₀ m₁ r₀ q rh : ℕ} {T : Test} {a μ f M V h : ℝ} (P : Param T μ f M V h)
    (hB : bandOK m₀ m₁ T = true) (h₀ : (m₀ : ℝ)/16384 ≤ μ) (h₁ : μ ≤ (m₁ : ℝ)/16384) (hμ : 0 < μ) (hμ₁ : μ < 1)
    (ha : 16 ≤ a) (hr₀ : (r₀ : ℝ) ≤ 1048576*(a*N₀ a (tilt pos μ*a)))
    (hq : 1048576*Real.exp (-(tilt pos μ*a)) ≤ q) (hrh : pos = true → 1048576*(a*ratio a (tilt pos μ*a)) ≤ rh)
    (hT : tailOK pos m₀ m₁ r₀ q rh T = true) : 0 ≤ value T pos a μ f M V h := by
  have hc := capRate_sound (pos := pos) P hB h₀ h₁ hμ
  have ha₀ : 0 < a := by linarith
  set θ := tilt pos μ with hθ
  have hθ₀ : 0 < θ := by rw [hθ]; cases pos <;> simp [tilt] <;> linarith
  have hu : 0 ≤ θ*a := (mul_pos hθ₀ ha₀).le
  have hYp := Y_pos ha₀
  have hE := exp_neg_large ha
  have hY : 1048575/1048576 ≤ Y a := by unfold Y; linarith
  have hY₁ : Y a ≤ 1 := by unfold Y; linarith [Real.exp_pos (-a)]
  set r := a*ratio a (θ*a) with hr
  set p := a*N₀ a (θ*a) with hp
  have hrp : p = r*Y a := by rw [hr,hp,ratio]; field_simp
  have hr0 : 0 < r := mul_pos ha₀ (ratio_pos ha₀ _)
  have hp0 : 0 < p := by rw [hrp]; exact mul_pos hr0 hYp
  have hpr : p ≤ r := by rw [hrp]; exact mul_le_of_le_one_right hr0.le hY₁
  have hpr' : r*(1048575/1048576) ≤ p := by rw [hrp]; exact mul_le_mul_of_nonneg_left hY hr0.le
  have hk : excess a (θ*a) ≤ r/1048576 := by
    have e : excess a (θ*a)*Y a = r*Real.exp (-a) := by rw [excess,damp,hr]; field_simp
    have h₂ := excess_nonneg ha₀ (θ*a)
    have h₃ : excess a (θ*a)*(1/2) ≤ r*(1/2097152) := by
      have h₄ := mul_le_mul_of_nonneg_left (show 1/2 ≤ Y a by linarith) h₂
      have h₅ := mul_le_mul_of_nonneg_left hE hr0.le
      linarith
    linarith
  -- the band conditions
  have hB' := hB
  simp only [bandOK,Bool.and_eq_true] at hB'
  have hv := Nat.le_of_ble_eq_true hB'.1.1
  have hV := part_V (V := V) (v₀ := T.v₀) (v₁ := T.v₁) (m₁ := m₁)
    (by have := mul_le_mul_of_nonneg_left h₁ (c T.v₁); linarith [P.level]) (by omega)
  have hVn₀ : 0 < T.v₀-(T.v₁*m₁/16384+1) := by omega
  -- the denominator
  set C := capRate pos m₀ m₁ T with hC
  simp only [tailOK,← hC] at hT
  set D := if 1048576 ≤ C then C else C+(q*(1048576-C)/1048576+1) with hD
  have hθp : θ*p ≤ 1-Real.exp (-(θ*a)) := by
    have := tilt_p_le (a := a) hu; rw [hp]; linarith
  have hqe := Real.exp_pos (-(θ*a))
  have hq₁ : Real.exp (-(θ*a)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hden : Real.exp (-(θ*a))+h*V*p ≤ (D : ℝ)/1048576 := by
    have h₂ : h*V*p ≤ C/1048576*(1-Real.exp (-(θ*a))) := by
      have h₃ := mul_le_mul_of_nonneg_right hc hp0.le
      have h₄ := mul_le_mul_of_nonneg_left hθp (div_nonneg (c C) hH.le)
      linarith
    rw [hD]
    split_ifs with hC₁
    · have h₃ : (1 : ℝ) ≤ C/1048576 := by rw [le_div_iff₀ hH]; norm_num; exact_mod_cast hC₁
      nlinarith
    · have hC₂ : C ≤ 1048576 := by omega
      have h₃ := cl (q*(1048576-C)) (d := 1048576) (by norm_num)
      rw [Nat.cast_mul,Nat.cast_sub hC₂] at h₃
      have h₄ : (C : ℝ) ≤ 1048576 := by exact_mod_cast hC₂
      have h₅ := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h₄)
      rw [le_div_iff₀ hH]; push_cast at h₃ ⊢
      rw [div_le_iff₀ hH] at h₃; linarith
  have hDr : (0 : ℝ) < D := by
    have : 0 < (D : ℝ)/1048576 := lt_of_lt_of_le (by have := mul_nonneg (mul_nonneg P.step₀ (le_trans (by positivity) (by linarith : (0 : ℝ) ≤ V))) hp0.le; linarith) hden
    linarith [(div_pos_iff_of_pos_right hH).mp this]
  have hDn : 0 < D := by exact_mod_cast hDr
  clear_value D
  have hVr : (0 : ℝ) < (T.v₀-(T.v₁*m₁/16384+1) : ℕ) := by exact_mod_cast hVn₀
  change ((T.v₀-(T.v₁*m₁/16384+1) : ℕ) : ℝ) ≤ _ at hV
  set Vn := T.v₀-(T.v₁*m₁/16384+1)
  have hV₀ : 0 < V := by linarith
  set K₁ := Vn*1048575/D with hK₁
  simp only [Bool.and_eq_true] at hT
  obtain ⟨⟨⟨t₁,t₂⟩,t₃⟩,t₄⟩ := hT
  have t₁' := Nat.le_of_ble_eq_true t₁
  have hK : T.fn ≤ K₁+T.fp := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega : K₁+T.fp ≤ T.fn),Nat.zero_mul] at t₁'; norm_num at t₁'
  set K := K₁+T.fp-T.fn with hKd
  have hKr : (K : ℝ) = K₁+T.fp-T.fn := by rw [hKd,Nat.cast_sub hK,Nat.cast_add]
  have hM : ((T.tp+T.k₁*m₀/16384 : ℕ) : ℝ)-(T.tn : ℝ) ≤ -(1048576*((if T.lo = true then 1 else -1)*M)) := by
    have h₂ := fl (T.k₁*m₀) 16384
    have h₃ := mul_le_mul_of_nonneg_left h₀ (c T.k₁)
    have h₄ := P.target
    push_cast at h₂ ⊢
    split_ifs at h₄ ⊢ <;> linarith
  obtain ⟨n₁,n₂⟩ := tail_numbers (lo := T.lo = true) (same := T.lo = pos) (A₀ := T.A₀) (A₁ := T.A₁) (b := T.b) hDn hVn₀ hKd hK hM
  have hfin := affine_check n₁ n₂ (r := r) (hr₀.trans (mul_le_mul_of_nonneg_left hpr hH.le)) hrh t₂ t₃
  -- the weight
  set g := grow a (θ*a) with hg
  have hgp : g = p*Real.exp (θ*a) := by rw [hg,grow,hp]; ring
  have hg₀ : 0 < g := by rw [hgp]; exact mul_pos hp0 (Real.exp_pos _)
  have hsat : p/((D : ℝ)/1048576) ≤ g/(1+h*V*g) := by
    have hx := mul_nonneg P.step₀ hV₀.le
    have e : Real.exp (θ*a)*Real.exp (-(θ*a)) = 1 := by rw [← Real.exp_add]; simp
    rw [div_le_div_iff₀ (div_pos hDr hH) (by have := mul_nonneg hx hg₀.le; linarith)]
    have := mul_le_mul_of_nonneg_left hden hg₀.le
    refine le_trans (le_of_eq ?_) this
    rw [hgp]; linear_combination (-p)*e
  set X := p/((D : ℝ)/1048576) with hX
  have hX₀ : 0 ≤ X := (div_pos hp0 (div_pos hDr hH)).le
  have hX₁ := hX₀.trans hsat
  unfold value; dsimp only
  rw [Z_eq T.lo pos ha₀ hV₀]
  have e₀ : ratio a (θ*a) = r/a := by rw [hr]; field_simp
  rw [← hr,e₀]
  refine tail_real T.lo pos (fp := (T.fp : ℝ)/1048576) (fn := (T.fn : ℝ)/1048576) (V₀ := (Vn : ℝ)/1048576)
    (D := (D : ℝ)/1048576) (X := X) (κ₀ := (K₁ : ℝ)/1048576) (r₀ := (r₀ : ℝ)/1048576) ha hr0.le (by linarith [P.slope])
    (div_nonneg (c _) hH.le) (div_nonneg (c _) hH.le) (excess_nonneg ha₀ _) hk (half_le_moment ha₀ hu)
    (moment_le_one ha₀ _) (div_nonneg (c _) hH.le) (div_nonneg (c _) hH.le) (div_nonneg (c _) hH.le)
    (div_pos hVr hH) (by linarith) (div_pos hDr hH) hX₀ (div_le_div_of_nonneg_right hpr (div_pos hDr hH).le)
    ?_ ?_ ?_ ?_ (by rw [div_le_iff₀ hH]; linarith) ?_ ?_ ?_
  · have h₂ := fl (Vn*1048575) D
    rw [← hK₁,Nat.cast_mul,le_div_iff₀ hDr] at h₂
    have h₃ : X*D = p*1048576 := by rw [hX]; field_simp
    have h₄ := mul_le_mul_of_nonneg_left hpr' hVr.le
    have h₅ := mul_le_mul_of_nonneg_right h₂ hr0.le
    refine le_of_mul_le_mul_right ?_ hDr
    push_cast at h₅
    have h₆ : (Vn : ℝ)/1048576*X*D = Vn*p := by rw [mul_assoc,h₃]; ring
    rw [h₆]; linarith
  · have h₂ := mul_le_mul_of_nonneg_left hsat hV₀.le
    have h₃ := mul_nonneg P.step₀ (mul_nonneg hV₀.le hX₁)
    linarith
  · intro _ hb
    have h₂ : (T.b : ℝ)/1048576/a ≤ ((T.A₀ : ℝ)/1048576+T.A₁/1048576*a)*V := by
      have h₃ : (T.b : ℝ)/1048576/a ≤ (T.b : ℝ)/1048576/16 := div_le_div_of_nonneg_left (div_nonneg (c _) hH.le) (by norm_num) ha
      have h₄ : (T.A₀ : ℝ)/1048576+16*(T.A₁/1048576) ≤ (T.A₀ : ℝ)/1048576+T.A₁/1048576*a := by
        have := mul_le_mul_of_nonneg_left ha (div_nonneg (c T.A₁) hH.le); linarith
      have h₅ := mul_le_mul h₄ (show (Vn : ℝ)/1048576 ≤ V by linarith) (div_pos hVr hH).le
        (le_trans (by have := c T.A₀; have := c T.A₁; positivity) h₄)
      linarith
    have e₁ : ((T.A₀ : ℝ)/1048576+T.A₁/1048576*a-(T.b : ℝ)/1048576/a/V)*((1+h)*(V*(g/(1+h*V*g)))) =
        (((T.A₀ : ℝ)/1048576+T.A₁/1048576*a)*V-(T.b : ℝ)/1048576/a)*(g/(1+h*V*g))*(1+h) := by
      field_simp
    rw [e₁]
    have h₃ := mul_le_mul_of_nonneg_left hsat (sub_nonneg.mpr h₂)
    have h₄ := mul_nonneg P.step₀ (mul_nonneg (sub_nonneg.mpr h₂) hX₁)
    linarith
  · intro hs
    have h₂ : (Nat.ble (T.b*1048576) (16*((T.A₀+16*T.A₁)*Vn))) = true := by
      rcases Bool.or_eq_true _ _ |>.mp t₄ with h | h
      · exact absurd hs (bne_iff_ne.mp h)
      · exact h
    have h₃ : (T.b : ℝ)*1048576 ≤ 16*((T.A₀+16*T.A₁)*Vn) := by exact_mod_cast Nat.le_of_ble_eq_true h₂
    rw [show 16*(((T.A₀ : ℝ)/1048576+16*(T.A₁/1048576))*((Vn : ℝ)/1048576)) =
      16*((T.A₀+16*T.A₁)*Vn)/1048576/1048576 by ring]
    rw [div_le_div_iff_of_pos_right hH,le_div_iff₀ hH]; exact h₃
  · rw [show (K₁ : ℝ)/1048576+f = K/1048576 by rw [hKr]; linarith [P.slope]]; exact div_nonneg (c _) hH.le
  · rw [show (K₁ : ℝ)/1048576+f = K/1048576 by rw [hKr]; linarith [P.slope]]
    have h₂ : (1048576*1048576 : ℝ) ≤ K*r₀ := by exact_mod_cast t₁'
    rw [div_mul_div_comm,le_div_iff₀ (by norm_num)]; linarith
  · have e₁ : f = (T.fp : ℝ)/1048576-T.fn/1048576 := by linarith [P.slope]
    rw [e₁]
    exact regroup hfin

end Chord.AnalyticKernel.MeanBox
