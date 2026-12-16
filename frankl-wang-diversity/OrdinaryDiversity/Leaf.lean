module

public import Mathlib.Analysis.Real.Sqrt
public import OrdinaryDiversity.ShadowStep
public import OrdinaryDiversity.Intervals
public import OrdinaryDiversity.OnePoint
public import OrdinaryDiversity.Coverage

@[expose] public section

namespace FranklWang.Replay
theorem unit_pos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by decide)
noncomputable def normTick (i : ℕ) : ℝ := i / (S : ℝ)
def Encl (a : Box) (x : ℝ) := Holds a (x*S)

namespace Encl
variable {a b : Box} {x y : ℝ}

theorem ofDot (i : ℕ) : Encl (dot i) (normTick i) := by
  unfold Encl normTick
  rw [div_mul_cancel₀ _ unit_pos.ne']
  exact dot_holds _

theorem ofFrac (i j : ℕ) : Encl (frac i j) ((i : ℝ)/j) := by
  unfold Encl
  rw [div_mul_eq_mul_div]
  exact frac_holds i j

theorem ofScale (i : ℕ) : Encl (dot (i*S)) i := by
  unfold Encl
  rw [← Nat.cast_mul]
  exact dot_holds _

theorem one_eq : Encl one 1 := by
  unfold Encl
  rw [one_mul]
  exact dot_holds _

theorem two_eq : Encl two 2 := by exact_mod_cast ofScale 2

theorem lower (h : Encl a x) (g : a.ok = true) : normTick a.l ≤ x :=
  (div_le_iff₀ unit_pos).mpr (h g).1

theorem upper (h : Encl a x) (g : a.ok = true) : x ≤ normTick a.h :=
  (le_div_iff₀ unit_pos).mpr (h g).2

theorem strict (h : Encl a x) (g : Encl b y) (e : lt a b = true) : x < y :=
  lt_of_mul_lt_mul_right (Holds.strict h g e) unit_pos.le

theorem add (h : Encl a x) (g : Encl b y) : Encl (a+b) (x+y) := by
  unfold Encl
  rw [add_mul]
  exact Holds.add h g

theorem sub (h : Encl a x) (g : Encl b y) : Encl (a-b) (x-y) := by
  unfold Encl
  rw [sub_mul]
  exact Holds.sub h g

theorem mul (h : Encl a x) (g : Encl b y) : Encl (a*b) (x*y) := by
  unfold Encl
  convert Holds.product h g using 1
  have := unit_pos
  field_simp

theorem div (h : Encl a x) (g : Encl b y) : Encl (a/b) (x/y) := by
  unfold Encl
  convert Holds.quotient h g using 1
  rw [mul_div_mul_right _ _ unit_pos.ne',div_mul_eq_mul_div]

theorem square (h : Encl a x) : Encl (sq a) (x^2) := by rw [pow_two]; exact h.mul h

theorem root_lo (h : Encl a x) (ha : a.ok = true) (hr : (root a.l).ok = true) :
    normTick (root a.l).l ^ 2 ≤ x := by
  unfold normTick
  rw [div_pow,div_le_iff₀ (pow_pos unit_pos 2),pow_two (S : ℝ),← mul_assoc]
  exact (root_bounds a.l hr).1.trans (mul_le_mul_of_nonneg_right (h ha).1 unit_pos.le)
end Encl

theorem normTick_nonneg (n : ℕ) : 0 ≤ normTick n := div_nonneg (by positivity) unit_pos.le

theorem normTick_sub {n k : ℕ} (h : k ≤ n) : normTick (n-k) = normTick n - normTick k := by
  unfold normTick
  rw [Nat.cast_sub h,sub_div]

theorem normTick_mono {n k : ℕ} (h : k ≤ n) : normTick k ≤ normTick n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos.le

theorem rounded_psi (v h : ℕ) :
    Encl (dot (v/h*S)*sq (dot h)+sq (dot (v%h))) (psi (v/h) (normTick v) (normTick h)) := by
  have e : normTick (v%h) = normTick v - ((v/h : ℕ) : ℝ)*normTick h := by
    have g : (h : ℝ)*(↑(v/h : ℕ)) + ↑(v%h) = v := by exact_mod_cast Nat.div_add_mod v h
    unfold normTick
    rw [← mul_div_assoc,← sub_div]
    congr 1
    linarith
  unfold psi
  rw [← e]
  exact ((Encl.ofScale _).mul (Encl.ofDot _).square).add (Encl.ofDot _).square

theorem tick_pos {k : ℕ} (h : S/16 ≤ k) : 0 < normTick k := by
  have h₁ : 0 < S / 16 := by decide
  exact div_pos (Nat.cast_pos.mpr (h₁.trans_le h)) unit_pos

private theorem test_cap {base sigma wanted volume height : Box} {b s w v z r : ℝ}
    {l : ℕ} (hb : Encl base b) (hs : Encl sigma s) (hw : Encl wanted w)
    (hv : Encl volume v) (hz : Encl height z)
    (hr : normTick l ≤ r) (hs' : 0 ≤ s) (hv' : 0 ≤ v) (hz' : 0 ≤ z)
    (vok : volume.ok = true)
    (h : let rho := dot l
         let mass := dot volume.h/rho
         let linear := two*volume*height/(one+rho)
         (lt (base+sigma*linear) wanted ||
         (S/16 ≤ l && mass.ok && height.ok && 0 < height.h &&
           lt (base+sigma*(dot (mass.h/height.h*S)*sq (dot height.h)+sq (dot (mass.h%height.h)))) wanted))
         = true) :
    ∃ (c Z : ℝ) (j : ℕ), v/r ≤ c ∧ z ≤ Z ∧
      b+s*min (2*v*z/(1+r)) (psi j c Z) < w := by
  have hl := normTick_nonneg l
  dsimp only at h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · refine ⟨v/r,z,0,le_rfl,le_rfl,?_⟩
    have g := (hb.add (hs.mul (((Encl.two_eq.mul hv).mul hz).div
      (Encl.one_eq.add (Encl.ofDot l))))).strict hw h
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (div_le_div₀ (by positivity) le_rfl (by positivity)
      (add_le_add le_rfl hr))) hs')) g
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl',hm⟩,hh⟩,_⟩,hc⟩ := h
    let mass := dot volume.h/dot l
    have cm := ((Encl.ofDot volume.h).div (Encl.ofDot l)).upper hm
    refine ⟨normTick mass.h,normTick height.h,mass.h/height.h,
      (div_le_div₀ (normTick_nonneg volume.h) (hv.upper vok) (tick_pos hl') hr).trans cm,
      hz.upper hh,?_⟩
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (min_le_right _ _) hs')) ((hb.add (hs.mul (rounded_psi _ _))).strict hw hc)

open ShadowStep

structure Numeric (m t : ℕ) (p u M σ e₁ e₂ ik : ℝ) : Prop where
  inv : Encl (frac m t) (1/p)
  step : Encl (frac (t+1) m) u
  swap : Encl (frac (m*(t+1)) t) (m*u/p)
  sig : Encl (frac (f3 (m-1)) (m*m*m)) σ
  w : Encl (frac (t*t-1) t) M
  first : Encl (frac (f2 (m-t-1)) (t*t)) e₁
  second : Encl (frac ((t-1)*(3*m-t-4)) (t*(m-t))) e₂
  factor : Encl (frac ((m-2)*(m-3)*(m-t-1)) (m*m*t*(t-1))) ik

def Slope (p u M σ x B V r : ℝ) := B < 2*x ∧ 2*σ*V/p*(1/r+u) ≤ M*(2*x/B-1)

variable {m t a b i j : ℕ} {p u M σ e₁ e₂ ik H : ℝ} {cap : Box} {point : Bool}

private theorem twice_ratio (i b : ℕ) :
    Encl (frac (2*i) b) (2*normTick i/normTick b) := by
  convert Encl.ofFrac (2*i) b using 1
  unfold normTick
  rw [← mul_div_assoc, div_div_div_cancel_right₀ unit_pos.ne']
  push_cast
  rfl

private theorem slope_check {v mW s I U : Box} {V r : ℝ} {k : ℕ}
    (hv : Encl v V) (hm : Encl mW M) (hs : Encl s σ) (hp : Encl I (1/p))
    (hu : Encl U u) (hs' : 0 < σ) (hp' : 0 < p) (hv' : 0 ≤ V)
    (hr : normTick k ≤ r) (hl : S/16 ≤ k) (hg : b < 2*i)
    (h : lt (two*s*v*I*(one/dot k+U)) (mW*(frac (2*i) b-one)) = true) :
    Slope p u M σ (normTick i) (normTick b) V r := by
  refine ⟨?_,?_⟩
  · unfold normTick
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by exact_mod_cast hg) unit_pos
  have he := ((((Encl.two_eq.mul hs).mul hv).mul hp).mul
    ((Encl.one_eq.div (Encl.ofDot k)).add hu)).strict
    (hm.mul ((twice_ratio i b).sub Encl.one_eq)) h
  rw [← mul_div_assoc,mul_one] at he
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (one_div_le_one_div_of_le (tick_pos hl) hr) le_rfl) (by positivity)) he.le

set_option maxHeartbeats 1200000 in
theorem leaf_sound (q : Params m p u M σ e₁ e₂ ik) (vals : Numeric m t p u M σ e₁ e₂ ik)
    (g : Encl cap H) (hg : 0 ≤ H) (hia : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b)
    (h : leaf m t a b cap point i j = true) :
    let x := normTick i
    let y := normTick j
    let B := normTick b
    let G := H+(x-normTick a)/p
    ∃ r : ℝ, 0 < r ∧ r^2 = 1-ik/(1-u*(B-x)/B)^2 ∧
      ik < (1-u*(B-x)/B)^2 ∧
      (point = true → Slope p u M σ x B (mass m p u x y B) r) ∧
      ¬ Test m p u M σ e₁ e₂ x y B G r := by
  let x := normTick i
  let y := normTick j
  let B := normTick b
  let G := H+(x-normTick a)/p
  let V := mass m p u x y B
  let Z := G+(y-x)/p+V/m
  have ex := Encl.ofDot i
  have ey := Encl.ofDot j
  have eB := Encl.ofDot b
  have eL : Encl (dot (b-i)) (B-x) := by
    rw [show B-x = normTick (b-i) from (normTick_sub (hij.trans hjb)).symm]
    exact Encl.ofDot _
  have esq := (Encl.one_eq.sub ((eL.mul vals.step).div eB)).square
  rw [mul_comm (B-x)] at esq
  have erad := Encl.one_eq.sub (vals.factor.div esq)
  have eV := ((eL.mul vals.swap).mul ey).div (ey.add (eL.mul (Encl.one_eq.sub vals.step)))
  have evEq : (B-x)*(↑m*u/p)*normTick j/(normTick j+(B-x)*(1-u)) = V := by
    unfold V mass y
    ring
  rw [evEq] at eV
  have eZ := (g.add (vals.inv.mul (Encl.ofDot (j-a)))).add (eV.div (Encl.ofScale m))
  have ezEq : H+1/p*normTick (j-a)+V/m = Z := by
    rw [normTick_sub (hia.trans hij)]
    unfold Z G y
    ring
  rw [ezEq] at eZ
  have ew := (ex.mul ((ex.mul vals.first).add ((Encl.one_eq.sub ex).mul vals.second))).add
    (vals.sig.mul (eV.square.div (Encl.ofScale m)))
  have ewEq : normTick i * (normTick i * e₁ + (1-normTick i)*e₂) + σ*(V^2/m) =
      energy e₁ e₂ x + σ*V^2/m := by unfold energy x; ring
  rw [ewEq] at ew
  have eb := (vals.w.mul (ey.mul eL)).div (ey.add eL)
  rw [show M*(normTick j*(B-x)) = M*(B-x)*normTick j by ring] at eb
  unfold leaf at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hik,hok⟩,hroot⟩,hslope⟩,hcap⟩ := h
  have hik' := vals.factor.strict esq hik
  have hpos : 0 < 1-ik/(1-u*(B-x)/B)^2 :=
    sub_pos.mpr ((div_lt_one (q.hik.trans hik')).mpr hik')
  let r := Real.sqrt (1-ik/(1-u*(B-x)/B)^2)
  have he : r^2 = 1-ik/(1-u*(B-x)/B)^2 := Real.sq_sqrt hpos.le
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hl := erad.root_lo hok hroot
  rw [← he] at hl
  have hle := le_of_sq_le_sq hl hr.le
  have hp := q.hp
  have hm := q.hm
  have hu := q.hu
  have h1 := sub_nonneg.mpr q.hu'.le
  have h2 : 0 ≤ B-x := sub_nonneg.mpr (normTick_mono (hij.trans hjb))
  have hy : 0 ≤ y := normTick_nonneg j
  have hv : 0 ≤ V := by unfold V mass; positivity
  have hz : 0 ≤ Z := by
    have h3 : 0 ≤ y-x := sub_nonneg.mpr (normTick_mono hij)
    have h4 : 0 ≤ x-normTick a := sub_nonneg.mpr (normTick_mono hia)
    unfold Z G
    positivity
  refine ⟨r,hr,he,hik',?_,?_⟩
  · intro pt
    rw [pt] at hslope
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hslope
    exact slope_check eV vals.w vals.sig vals.inv vals.step q.hσ q.hp hv hle
      hslope.1.1 hslope.1.2 hslope.2
  · intro test
    have vOK : ((dot (b-i)*frac (m*(t+1)) t*dot j)/
        (dot j+dot (b-i)*(one-frac (t+1) m))).ok = true := by
      have get {A W : Box} (h : lt A W = true) : W.ok = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
      have hw := (Bool.or_eq_true_iff.mp hcap).elim get (fun h => get (Bool.and_eq_true_iff.mp h).2)
      exact (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).2).2).1).1)).1
    obtain ⟨c,z,k,hc,hz',g⟩ := test_cap eb vals.sig ew eV eZ hle q.hσ.le hv hz vOK hcap
    exact g.not_ge (test k c z hc hz')

noncomputable section
def prob (m t : ℕ) := (t : ℝ)/m
def nextProb (m t : ℕ) := ((t : ℝ)+1)/m
def weight (t : ℕ) := ((t : ℝ)^2-1)/t
def sigma (m : ℕ) := ((m : ℝ)-1)*(m-2)*(m-3)/(m:ℝ)^3
def energy₁ (m t : ℕ) := ((m : ℝ)-t-1)*(m-t-2)/(t:ℝ)^2
def energy₂ (m t : ℕ) := ((t : ℝ)-1)*(3*m-t-4)/(t*((m : ℝ)-t))
def inverseK (m t : ℕ) := ((m : ℝ)-2)*(m-3)*(m-t-1)/((m : ℝ)^2*t*(t-1))

theorem slice_params (ht : 4 ≤ t) (hm : 2*t ≤ m) :
    Params m (prob m t) (nextProb m t) (weight t) (sigma m) (energy₁ m t)
      (energy₂ m t) (inverseK m t) := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hm' : 2*(t : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hq : 0 < (t : ℝ) := by linarith
  have h1 : 0 < (m : ℝ)-1 := by linarith
  have h2 : 0 < (m : ℝ)-2 := by linarith
  have h3 : 0 < (m : ℝ)-3 := by linarith
  have h4 : 0 < (t : ℝ)-1 := by linarith
  have h5 : 0 < (m : ℝ)-t-1 := by linarith
  have h6 : 0 < (m : ℝ)-t-2 := by linarith
  have h7 : 0 < (m : ℝ)-t := by linarith
  have h8 : 0 < 3*(m : ℝ)-t-4 := by linarith
  have h9 : 0 < (t : ℝ)^2-1 := by nlinarith
  unfold prob nextProb weight sigma energy₁ energy₂ inverseK
  constructor
  · exact hp
  · positivity
  · positivity
  · rw [div_lt_one hp]; linarith
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · rw [show 1-((t:ℝ)+1)/m = ((m:ℝ)-t-1)/m by field_simp; ring,
        show (t:ℝ)^2-1 = ((t:ℝ)-1)*(t+1) by ring]
    field_simp

theorem slice_numeric (ht : 4 ≤ t) (hm : 2*t ≤ m) :
    Numeric m t (prob m t) (nextProb m t) (weight t) (sigma m) (energy₁ m t)
      (energy₂ m t) (inverseK m t) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have tt : 1 ≤ t*t := Nat.mul_pos (by omega) (by omega)
  unfold prob nextProb weight sigma energy₁ energy₂ inverseK
  constructor
  · convert Encl.ofFrac m t using 1
    field_simp
  · convert Encl.ofFrac (t+1) m using 1
    push_cast
    rfl
  · convert Encl.ofFrac (m*(t+1)) t using 1
    push_cast
    field_simp
  · convert Encl.ofFrac (f3 (m-1)) (m*m*m) using 1
    unfold f3 f2
    push_cast [Nat.cast_sub (by omega : 1 ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_sub (by omega : 2 ≤ m-1)]
    ring
  · convert Encl.ofFrac (t*t-1) t using 1
    push_cast [Nat.cast_sub tt]
    ring
  · convert Encl.ofFrac (f2 (m-t-1)) (t*t) using 1
    unfold f2
    push_cast [Nat.cast_sub (by omega : 1 ≤ m-t-1),Nat.cast_sub (by omega : 1 ≤ m-t),
      Nat.cast_sub (by omega : t ≤ m)]
    ring
  · convert Encl.ofFrac ((t-1)*(3*m-t-4)) (t*(m-t)) using 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : t ≤ m),
      Nat.cast_sub (by omega : 4 ≤ 3*m-t), Nat.cast_sub (by omega : t ≤ 3*m)]
    rfl
  · convert Encl.ofFrac ((m-2)*(m-3)*(m-t-1)) (m*m*t*(t-1)) using 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_sub (by omega : t ≤ m),
      Nat.cast_sub (by omega : 1 ≤ m-t),Nat.cast_sub (by omega : 2 ≤ m),
      Nat.cast_sub (by omega : 3 ≤ m)]
    ring
end
end FranklWang.Replay
