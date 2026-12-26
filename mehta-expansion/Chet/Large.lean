module

public import Chet.LargeDefs

@[expose] public section
noncomputable section
namespace Chet.Large
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def P (x : R) := (18 + 24*x - 8*x^2)/100
def K (x y : R) := x+(1-x)*y
def J (x y : R) := x^2/4 + x*(1-x)*y/2

set_option maxHeartbeats 800000
theorem supersolution {x h : R} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hh : 0 ≤ h) (hb : h ≤ 1/128) :
    h*(x+h) + (1-x-h)*x*P (x+h) ≤ (1-x+2*h)*(x+h)*P x := by
  have h2 : h^2 ≤ h := by nlinarith
  have a : 0 ≤ 9-64*h := by linarith
  have b : 0 ≤ 2-112*h-8*h^2 := by linarith
  have c : 0 ≤ 2-72*h-16*h^2 := by linarith
  have d : 0 ≤ 2-24*h-8*h^2 := by linarith
  have ht : 0 ≤ 1-x := by linarith
  have e : 0 ≤ h*((9-64*h)*(1-x)^3 + (2-112*h-8*h^2)*x*(1-x)^2 +
      (2-72*h-16*h^2)*x^2*(1-x) + (2-24*h-8*h^2)*x^3 +
      (2*x-3*(1-x))^2*(1-x)) := by positivity
  unfold P
  linarith only [e]

theorem gap {x : R} (hx : 0 ≤ x) (hu : x ≤ 1) :
    21/20*(P x + β x*K x (P x) - (β x+13/20)*J x (P x)) ≤ β x := by
  have ht : 0 ≤ 1-x := by linarith
  have e : 0 ≤ 780*x^5 + 9100*x^4*(1-x) + 28516*x^3*(1-x)^2 +
      37740*x^2*(1-x)^3 + 24112*x*(1-x)^4 + 2200*(1-x)^5 := by positivity
  unfold P β K J
  linarith only [e]
open Finset
variable {h : R} {m : ℕ} {L : ℕ → R}
theorem moments (b : Box m h L) (i : ℕ) (hi : 0 < i) (him : i ≤ m) :
    F L i + B h L i = ((i:R)-1)*(h+(1-i*h)*L i) ∧
    (2+h)*B h L i - h*F L i =
      ((i:R)-1)*(i*h*h/2+(i-1 : R)*h*(1-i*h)*L i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i
      simp [F,B]
    obtain ⟨a,c⟩ := ih (by omega) (by omega)
    have s := b.step i (by omega) (by omega)
    have e : F L (i+1) = F L i + L i := by
      unfold F
      conv_lhs => rw [Nat.add_sub_cancel, show i = i-1+1 by omega, sum_range_succ]
      rw [show i-1+1 = i by omega]
    have f : B h L (i+1) = B h L i + i*h*L i := by
      unfold B
      conv_lhs => rw [Nat.add_sub_cancel, show i = i-1+1 by omega, sum_range_succ]
      rw [show i-1+1 = i by omega, ← Nat.cast_add_one, show i-1+1 = i by omega]
    rw [e,f,Nat.cast_add_one]
    constructor
    · linarith only [a,s]
    · linarith only [c,congrArg (fun z => (i:R)*h*z) s]

theorem size (b : Box m h L) (i : ℕ) (hi : 0 < i) (him : i ≤ m) :
    0 ≤ L i ∧ (i:R)*L i ≤ P (i*h) := by
  induction him using Nat.decreasingInduction with
  | self =>
    rw [b.last,b.scale]
    unfold P
    constructor <;> norm_num
  | of_succ i him ih =>
    obtain ⟨a,c⟩ := ih (by omega)
    have hp := b.pos
    have ip : (0:R) < i := by exact_mod_cast hi
    have u := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):R) ≤ m by exact_mod_cast him) hp.le
    rw [b.scale,Nat.cast_add_one] at u
    have p : 0 ≤ 1-i*h-h := by linarith
    have q : 0 < 1-i*h+2*h := by linarith
    have s := b.step i hi (by omega)
    constructor
    · apply nonneg_of_mul_nonneg_right _ (mul_pos ip q)
      linarith only [s,hp,mul_nonneg ip.le (mul_nonneg p a)]
    · have t := supersolution (x := i*h) (mul_pos ip hp).le (by linarith) hp.le b.small
      rw [Nat.cast_add_one,add_mul _ _ h,one_mul] at c
      apply le_of_mul_le_mul_left _ (mul_pos (add_pos (mul_pos ip hp) hp) q)
      have r := mul_le_mul_of_nonneg_left c (mul_nonneg p (mul_pos ip hp).le)
      have e := congrArg (fun z => ((i:R)*h+h)*z) s
      linarith only [r,e,t]


theorem affine {x y F B i : R} (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y)
    (hp : y ≤ P x) (hi : 1 ≤ i)
    (e : i*(F+B) = (i-1)*K x y)
    (f : (i-1)*J x y ≤ i*B) :
    21/20*(y+β x*F-13/20*B) ≤ β x := by
  have ht : 0 ≤ 1-x := by linarith
  have hb : 0 ≤ β x+13/20 := by unfold β; linarith
  have a : 0 ≤ β x-(β x+13/20)*x/2 := by
    unfold β
    nlinarith
  have k : 0 ≤ K x y := by unfold K; positivity
  have j : J x y ≤ x/2*K x y := by
    unfold K J
    linarith only [sq_nonneg x]
  have d : 0 ≤ β x*K x y-(β x+13/20)*J x y := by
    linarith only [mul_nonneg a k,mul_le_mul_of_nonneg_left j hb]
  have g : β x*F-13/20*B ≤ β x*K x y-(β x+13/20)*J x y := by
    apply le_of_mul_le_mul_left _ (show 0 < i by linarith)
    have z := congrArg (fun w => β x*w) e
    linarith only [z,d,mul_le_mul_of_nonneg_left f hb]
  have r := mul_nonneg (mul_nonneg a ht) (sub_nonneg.mpr hp)
  have t := gap hx hu
  unfold K J at g t
  linarith only [t,g,r,hp]

theorem budget (b : Box m h L) (i : ℕ) (hi : 0 < i) (him : i ≤ m) :
    21/20*((i:R)*L i + β (i*h)*F L i-13/20*B h L i) ≤ β (i*h) := by
  obtain ⟨a,c⟩ := moments b i hi him
  obtain ⟨p,q⟩ := size b i hi him
  have hp := b.pos
  have ip : (1:R) ≤ i := by exact_mod_cast hi
  have x : 0 ≤ (i:R)*h := by positivity
  have u := mul_le_mul_of_nonneg_right (show (i:R) ≤ m by exact_mod_cast him) hp.le
  rw [b.scale] at u
  have y : 0 ≤ (i:R)*L i := by positivity
  have z : (i:R)*L i ≤ 1 := by unfold P at q; nlinarith
  apply affine x u y q ip
  · unfold K
    rw [a]
    ring
  · have j : J ((i:R)*h) (i*L i) ≤ i*h/2 := by
      unfold J
      linarith only [mul_le_mul_of_nonneg_left z (mul_nonneg x (sub_nonneg.mpr u)),
        sq_nonneg ((i:R)*h)]
    apply le_of_mul_le_mul_left _ (show 0 < 1+h by positivity)
    have d := mul_le_mul_of_nonneg_left j (mul_nonneg hp.le (sub_nonneg.mpr ip))
    have e := congrArg (fun w => (i:R)*w) c
    have f := congrArg (fun w => (i:R)*h*w) a
    unfold J at d ⊢
    linarith only [d,e,f]


theorem logDeriv_bound (b : Box m h L) {U w : ℕ → R}
    (i : ℕ) (hi : 0 < i) (him : i ≤ m) (box : InBox L U i) (hw : LogDeriv U w i) :
    0 ≤ w i ∧ w i ≤ β (i*h) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have prior : ∀ k ∈ range (i-1), 0 ≤ w (i-(k+1)) ∧
        w (i-(k+1)) ≤ β (↑(i-(k+1))*h) := by
      intro k hk
      apply mem_range.mp at hk
      exact ih _ (by omega) (by omega) (by omega)
        (fun j hj hji => box j hj (by omega)) (fun j hj hji => hw j hj (by omega))
    obtain ⟨a,c⟩ := box i hi le_rfl
    rw [hw i hi le_rfl]
    constructor
    · refine add_nonneg (by positivity) (sum_nonneg fun k hk => ?_)
      exact mul_nonneg (box _ (by omega) (by simp at hk; omega)).1 (prior k hk).1
    · refine le_trans ?_ (budget b i hi him)
      unfold F B
      rw [mul_sum,mul_sum,add_sub_assoc,← sum_sub_distrib,mul_add,mul_sum]
      refine add_le_add ?_ (sum_le_sum fun k hk => ?_)
      · linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := R) i)]
      · have r := prior k hk
        simp only [mem_range] at hk
        have d := mul_le_mul_of_nonneg_right (box (k+1) (by omega) (by omega)).2 r.1
        have t := mul_le_mul_of_nonneg_left r.2
          (mul_nonneg (show (0:R) ≤ 21/20 by norm_num) (size b (k+1) (by omega) (by omega)).1)
        rw [Nat.cast_sub (by omega),Nat.cast_add_one] at t
        unfold β at t ⊢
        linarith only [t,d]
