module

public import OrdinaryDiversity.Affine
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace FranklWang.Barrier
noncomputable section

structure Noise where
  X : ℝ
  Y : ℝ
  hx : |X| ≤ 1
  hy : |Y| ≤ 1

def Sat (w : Noise) (a : A) (x : ℝ) := a.ok = true → Rep a w.X w.Y (S*x)
variable {w : Noise} {a b : A} {x y : ℝ}

private theorem sp : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by decide)

theorem Sat.pos' (h : Sat w a x) (g : pos a = true) : 0 < x := by
  have := (h (Bool.and_eq_true_iff.mp g).1).positive w.hx w.hy g
  exact pos_of_mul_pos_right this sp.le

theorem Sat.add (h : Sat w a x) (g : Sat w b y) : Sat w (a+b) (x+y) := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ok)
  rw [mul_add]
  exact (h u).add (g v)

theorem Sat.sub (h : Sat w a x) (g : Sat w b y) : Sat w (a-b) (x-y) := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ok)
  rw [mul_sub,sub_eq_add_neg]
  exact (h u).add (g v).neg

theorem Sat.gt (h : Sat w a x) (g : Sat w b y) (hp : pos (a-b) = true) : y < x :=
  sub_pos.mp ((h.sub g).pos' hp)

theorem Sat.mul (h : Sat w a x) (g : Sat w b y) : Sat w (a*b) (x*y) := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ok)
  have hs := sp
  rw [show (S : ℝ)*(x*y) = S*x*(S*y)/S by field_simp]
  exact (h u).product (g v) w.hx w.hy

theorem Sat.invert (h : Sat w a x) : Sat w (inv a) x⁻¹ := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (a.ok && 0 < lo a) = true from ok)
  have hs := sp
  rw [show (S : ℝ)*x⁻¹ = (S : ℝ)^2/(S*x) by
    rw [div_eq_mul_inv,mul_inv_rev]; field_simp]
  exact (h u).reciprocal w.hx w.hy (of_decide_eq_true v)

theorem Sat.div (h : Sat w a x) (g : Sat w b y) : Sat w (a/b) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.invert

theorem Sat.sqrt (h : Sat w a x) : Sat w (root a) (Real.sqrt x) := by
  intro ok
  have hp : pos a = true := by
    simp only [root,Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ok.1.1.1.1
  have g := h.pos' hp
  apply (h (Bool.and_eq_true_iff.mp hp).1).squareRoot w.hx w.hy ok
  · exact mul_nonneg sp.le (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt g.le]
  ring

theorem Sat.clip' (h : Sat w a x) : Sat w (clip a) (max 0 x) := by
  intro ok
  have u : a.ok = true := by unfold clip at ok; split_ifs at ok <;> exact ok
  rw [mul_max_of_nonneg _ _ sp.le,mul_zero]
  exact (h u).clipped w.hx w.hy

theorem Sat.sqr (h : Sat w a x) : Sat w (sq a) (x^2) := by
  rw [pow_two]; exact h.mul h

theorem Sat.scale' (h : Sat w a x) (i : Int) : Sat w (scale i a) (i*x) := by
  intro ok
  rw [mul_left_comm]
  exact (h ok).scaleBy i

theorem Sat.divide (h : Sat w a x) (i : Int) : Sat w (divN a i) (x/i) := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (a.ok && 0 < i) = true from ok)
  rw [← mul_div_assoc]
  exact (h u).byNat (of_decide_eq_true v) w.hx w.hy

theorem satq (w : Noise) (i : Int) : Sat w (q i) i := by
  intro _
  simp [q,Rep,mul_comm]

theorem satraw (w : Noise) (i : Int) : Sat w (raw i) (i/S) := by
  intro _
  rw [mul_div_cancel₀ _ sp.ne']
  simp [raw,Rep]

theorem liftBox {f : A → A → Bool} {t : Tree} {r : Rect}
    (hv : verify f t r = true) (hi : inside r (S*x) (S*y)) :
    ∃ (w : Noise) (a b : A), Sat w a x ∧ Sat w b y ∧ f a b = true := by
  obtain ⟨c,d,j,k,X,Y,hx,hy,p,e,g⟩ := coverage hv hi
  exact ⟨⟨X,Y,hx,hy⟩,_,_,by intro _; simp [Rep,p],by intro _; simp [Rep,e],g⟩

theorem Sat.times (h : Sat w a x) (i : Nat) : Sat w (scale i a) (i*x) := by
  simpa only [Int.cast_natCast] using h.scale' i

theorem Sat.over (h : Sat w a x) (i : Nat) : Sat w (divN a i) (x/i) := by
  simpa only [Int.cast_natCast] using h.divide i

theorem coeff (w : Noise) (i : Int) : Sat w (raw (100*i)) (i/10000000000) := by
  convert satraw w (100*i) using 1
  unfold S
  push_cast
  ring

theorem horner_sound {p e : ℝ} (ht : Sat w a (8*p-3)) (hu : Sat w b (8*p-3+8*e))
    (l : List Int) : Sat w (horner a b l).1 (evaluate l (8*p-3)) ∧
      Sat w (horner a b l).2 (delta l p e) := by
  have zero : Sat w (q 0) 0 := by simpa using satq w 0
  induction l with
  | nil => exact ⟨zero,zero⟩
  | cons i l ih =>
    have eq : evaluate (i::l) (8*p-3) = evaluate l (8*p-3)*(8*p-3)+i/10000000000 := rfl
    rw [eq,delta]
    cases l with
    | nil =>
      simp only [show evaluate [] (8*p-3) = 0 by rfl,delta,zero_mul,mul_zero,zero_add]
      exact ⟨coeff w i,zero⟩
    | cons j l =>
      have sc : Sat w (scale 8 (horner a b (j::l)).1) (8*evaluate (j::l) (8*p-3)) := by
        simpa only [Int.cast_ofNat] using ih.1.scale' 8
      exact ⟨(ih.1.mul ht).add (coeff w i),(ih.2.mul hu).add sc⟩

def F (r : Row) (p e : ℝ) :=
  evaluate r.1 (8*p-3) + 200*e*evaluate r.2 (8*p-3)
def slope (r : Row) (p e : ℝ) :=
  delta r.1 p e + 200*e*delta r.2 p e

theorem F_step (r : Row) (p e : ℝ) : F r (p+e) e = F r p e + e*slope r p e := by
  unfold F slope
  rw [divided_difference,divided_difference]
  ring

theorem poly_sound (r : Row) (hp : Sat w a x) (he : Sat w b y) :
    Sat w (poly r a b).1 (F r x y) ∧ Sat w (poly r a b).2 (slope r x y) := by
  have ht : Sat w (scale 8 a-q 3) (8*x-3) := by
    simpa only [Int.cast_ofNat] using (hp.scale' 8).sub (satq w 3)
  have hu : Sat w (scale 8 a-q 3+scale 8 b) (8*x-3+8*y) := by
    simpa only [Int.cast_ofNat] using ht.add (he.scale' 8)
  have sc : Sat w (scale 200 b) (200*y) := by
    simpa only [Int.cast_ofNat] using he.scale' 200
  obtain ⟨p,h⟩ := horner_sound ht hu r.1
  obtain ⟨q,g⟩ := horner_sound ht hu r.2
  exact ⟨p.add (sc.mul q),h.add (sc.mul g)⟩

def edgeR (i r : Nat) (e : ℝ) :=
  let a : Int := [600,740,810,850,880,900,915][i]?.getD 0
  let b : Int := [0,700,1050,1250,1400,1500,1575][i]?.getD 0
  a/10000 - r*(b/10000)*e

theorem edge_sound (i r : Nat) (he : Sat w b y) : Sat w (edge i r b) (edgeR i r y) := by
  have c (j : Int) : Sat w (raw (j*100000000)) (j/10000) := by
    convert satraw w (j*100000000) using 1
    unfold S; push_cast; ring
  exact (c _).sub (((c _).times r).mul he)

theorem half_sound (w : Noise) : Sat w half (1/2) := by
  unfold half
  convert satraw w 500000000000 using 1
  unfold S; push_cast; ring

def Q (i : Nat) (p : ℝ) :=
  let (a,h,j) := rates[i]?.getD (0,0,0)
  primitive (a/1000000) (h/1000000) (j/1000000) p

def Qs (i : Nat) (p e : ℝ) :=
  let (a,h,j) := rates[i]?.getD (0,0,0)
  a/1000000+h/1000000*(2*p-1+e)+j/1000000*((2*p-1+e)^2+e^2/3)

theorem Q_step (i : Nat) (p e : ℝ) : Q i (p+e)-Q i p = e*Qs i p e :=
  cubic_difference _ _ _ p e

theorem cubic_sound (i : Nat) (hp : Sat w a x) (he : Sat w b y) :
    Sat w (cubic i a b).1 (Q i x) ∧ Sat w (cubic i a b).2 (Qs i x y) := by
  have c (j : Int) : Sat w (raw (j*1000000)) (j/1000000) := by
    convert satraw w (j*1000000) using 1
    unfold S; push_cast; ring
  have z : Sat w (scale 2 a-q 1) (2*x-1) := by
    simpa only [Int.cast_ofNat,Int.cast_one] using (hp.scale' 2).sub (satq w 1)
  let coef := rates[i]?.getD (0,0,0)
  have A := c coef.1
  have B := c coef.2.1
  have C := c coef.2.2
  constructor
  · unfold Q primitive
    simp only [pow_two,← mul_assoc]
    have g := (hp.sub (half_sound w)).mul
      ((A.add ((B.mul z).divide 2)).add (((C.mul z).mul z).divide 3))
    simp only [Int.cast_ofNat] at g
    exact g
  · have g := (A.add (B.mul (z.add he))).add
      (C.mul ((z.add he).sqr.add (he.sqr.divide 3)))
    simp only [Int.cast_ofNat] at g
    exact g

end
end FranklWang.Barrier
