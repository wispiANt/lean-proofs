module

public import BollobasScott.RankFourFull.ScalarRows

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Coeff := List ℤ

def val (x : ℝ) : Coeff → ℝ
  | [] => 0
  | a :: p => (a:ℝ) + x*val x p

def plus : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def scale (a : ℤ) : Coeff → Coeff
  | [] => []
  | b::q => (a*b)::scale a q

def times : Coeff → Coeff → Coeff
  | [], _ => []
  | a::p, q => plus (scale a q) (0::times p q)

lemma val_plus (x : ℝ) (p q : Coeff) :
    val x (plus p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [val,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [val,plus]
    | cons b q => simp only [plus,val,ih,Int.cast_add]; ring

lemma val_scale (x : ℝ) (a : ℤ) (p : Coeff) :
    val x (scale a p) = a * val x p := by
  induction p with
  | nil => simp [val,scale]
  | cons b p ih => simp only [scale,val,ih,Int.cast_mul]; ring

lemma val_times (x : ℝ) (p q : Coeff) :
    val x (times p q) = val x p * val x q := by
  induction p with
  | nil => simp [val,times]
  | cons a p ih => rw [times,val_plus,val_scale,val,ih,val,Int.cast_zero]; ring

def linear (a b : ℤ) (p : Coeff) : Coeff := plus (scale a p) (0::scale b p)

lemma val_linear (x : ℝ) (a b : ℤ) (p : Coeff) :
    val x (linear a b p) = (a + (b:ℝ)*x)*val x p := by
  rw [linear,val_plus,val_scale,val,val_scale,Int.cast_zero]; ring

/-- Homogenize at x = (a+bz)/(128+128z), keeping the denominator polynomial. -/
def hom (a b : ℤ) : Coeff → Coeff × Coeff
  | [] => ([],[1])
  | c::p =>
    let q := hom a b p
    let d := linear 128 128 q.2
    (plus (scale c d) (linear a b q.1),d)

lemma val_hom (a b : ℤ) (x z : ℝ) (hz : 0 ≤ z)
    (hx : x * (128+128*z) = a + (b:ℝ)*z) (p : Coeff) :
    0 < val z (hom a b p).2 ∧
    val z (hom a b p).1 = val x p * val z (hom a b p).2 := by
  induction p with
  | nil => norm_num [hom,val]
  | cons c p ih =>
    simp only [hom,val_plus,val_scale,val_linear,ih.2,val]
    norm_num
    constructor
    · have := ih.1
      positivity
    · rw [← hx]
      ring

def positive : Coeff → Bool
  | [] => true
  | a::p => decide (0 ≤ a) && positive p

lemma positive_sound {p : Coeff} (h : positive p = true) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ val z p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (show (0:ℝ) ≤ (a:ℝ) by exact_mod_cast h.1) (mul_nonneg hz (ih h.2))

theorem sound {a b : ℤ} {x : ℝ} {p : Coeff} (lo : (a:ℝ) ≤ 128*x)
    (hi : 128*x < b) (test : positive (hom a b p).1 = true) :
    0 ≤ val x p := by
  let z := (128*x-a)/(b-128*x)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le)
  have hx : x * (128+128*z) = a + (b:ℝ)*z := by
    have e : z*(b-128*x) = 128*x-a := div_mul_cancel₀ _ (sub_pos.mpr hi).ne'
    linarith only [e]
  obtain ⟨pos,eq⟩ := val_hom a b x z hz hx p
  exact nonneg_of_mul_nonneg_left (eq ▸ positive_sound test hz) pos

end
end BollobasScott.RankFour.Full.Cert
