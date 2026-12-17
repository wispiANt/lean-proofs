module

public import Chet.Large
public import Chet.LargeHarmonic

@[expose] public section
noncomputable section
namespace Chet.Large
open Finset
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {h : R} {m : ℕ} {L : ℕ → R}
set_option maxHeartbeats 800000
theorem initial_identity (b : Box m h L) (i : ℕ) (hi : 0 < i) (him : i ≤ m) :
    ((m:R)-i+2)*(m-i+1 : R)*(m-i : R)*L i =
    ((m:R)+1)*m*(m-1 : R)*L 1 -
    m*((m:R)+1)*harmonic (i-1) + (2*m+1 : R)*(i-1 : R) - (i:R)*(i-1 : R)/2 := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one,Nat.sub_self,harmonic,range_zero,sum_empty]
    ring
  | succ i hi ih =>
    have s := b.step i (by omega) (by omega)
    have sc := b.scale
    have e : (i:R)*(((m:R)-i+2)*L i - (m-i-1:R)*L (i+1)) = 1 := by
      have a := congrArg (fun z => (m:R)*z) s
      have d := congrArg (fun z => (i:R)*((2-i:R)*L i + (i+1:R)*L (i+1))*z) sc
      linarith only [a,sc,d]
    have f : harmonic i = harmonic (i-1) + 1/(i:R) := by
      conv_lhs => rw [show i=i-1+1 by omega,harmonic_step]
      rw [← Nat.cast_add_one,show i-1+1=i by omega]
    have j := ih (by omega)
    rw [Nat.add_sub_cancel, f, Nat.cast_add_one]
    have ip : (0:R) < i := by exact_mod_cast hi
    have k := congrArg (fun z => ((m:R)-i)*(m-i+1:R)*z) e
    have g := congrArg (fun z => (i:R)*z) j
    have a := congrArg (fun z => (m:R)*(m+1:R)*z) (div_mul_cancel₀ (1:R) ip.ne')
    apply mul_left_cancel₀ ip.ne'
    linarith only [k,g,a]

theorem a_bound (b : Box m h L) (hm : 128 ≤ m) (u : R) (hu : 0 ≤ u)
    (hb : u ≤ 21/20*L 1) :
    1 < 1+h*(1+(m-1:R)*u) ∧ 1+h*(1+(m-1:R)*u) ≤ 21/20 := by
  have s := initial_identity b m (by omega) le_rfl
  have p : (128:R) ≤ m := by exact_mod_cast hm
  have t : 0 ≤ (m-1:R) := by linarith
  have d : (m-1:R)*L 1 ≤ harmonic (m-1) - 1 := by
    apply le_of_mul_le_mul_left _ (show (0:R) < (m:R)*(m+1:R) by
      have a : (0:R) < m := by linarith
      positivity)
    nlinarith only [s,p]
  have z := harmonic_est (R:=R) m hm
  have e : 1+(m-1:R)*u ≤ (m:R)/20 := by
    linarith only [z,d,mul_le_mul_of_nonneg_left hb t,p]
  constructor
  · have hp := b.pos
    have r := mul_nonneg t hu
    linarith only [hp,mul_nonneg hp.le r]
  · linarith only [mul_le_mul_of_nonneg_left e b.pos.le,b.scale]

theorem negative (b : Box m h L) (hm : 128 ≤ m) {U w g : ℕ → R}
    (i : ℕ) (hi : 0 < i) (him : i ≤ m) (box : InBox L U i)
    (hw : LogDeriv U w i) (hg : RootStep h g w i) :
    g i < 0 ∧ -g i ≤ h/i ∧ cross g w i ≤ 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hp := b.pos
    have v : ∀ k : ℕ, 0 < k → k ≤ i → 0 ≤ w k ∧ w k ≤ 9/10 := by
      intro k hk hki
      obtain ⟨a,c⟩ := logDeriv_bound b (U:=U) (w:=w) k hk (by omega)
        (fun j hj hjk => box j hj (by omega)) (fun j hj hjk => hw j hj (by omega))
      have t := mul_le_mul_of_nonneg_right (show (k:R) ≤ m by exact_mod_cast (show k ≤ m by omega)) hp.le
      unfold β at c
      exact ⟨a,by linarith only [t,c,b.scale]⟩
    have prior : ∀ j ∈ range (i-1), g (j+1)*(1-w (i-(j+1))) ≤ 0 ∧
        -(g (j+1)*(1-w (i-(j+1)))) ≤ h*(1/((j:R)+1)) := by
      intro j hj
      apply mem_range.mp at hj
      obtain ⟨a,c,_⟩ := ih (j+1) (by omega) (by omega) (by omega)
        (fun k hk hkj => box k hk (by omega)) (fun k hk hkj => hw k hk (by omega))
        (fun k hk hkj => hg k hk (by omega))
      obtain ⟨p,q⟩ := v (i-(j+1)) (by omega) (by omega)
      rw [Nat.cast_add_one,div_eq_mul_inv] at c
      constructor
      · exact mul_nonpos_of_nonpos_of_nonneg a.le (by linarith)
      · rw [one_div]
        linarith only [c,mul_nonpos_of_nonpos_of_nonneg a.le p]
    have upper : cross g w i ≤ 0 := sum_nonpos fun j hj => (prior j hj).1
    have lower : -(cross g w i) ≤ h*harmonic (m-1) := by
      unfold cross harmonic
      rw [← sum_neg_distrib,mul_sum]
      refine le_trans (sum_le_sum fun j hj => (prior j hj).2) ?_
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => by positivity)
    have bound : -(cross g w i) < 1/10 := by
      have p : (128:R) ≤ m := by exact_mod_cast hm
      have q : (harmonic (m-1):R) < (m:R)/10 := by linarith only [harmonic_est (R:=R) m hm,p]
      linarith only [lower,mul_lt_mul_of_pos_left q hp,b.scale]
    obtain ⟨a,c⟩ := v i hi le_rfl
    have e := hg i hi le_rfl
    have ip : (0:R) < i := by exact_mod_cast hi
    refine ⟨?_,?_,upper⟩
    · apply lt_of_mul_lt_mul_left _ ip.le
      have t : 0 < 1-w i+cross g w i := by linarith
      linarith only [e,mul_pos hp t]
    · apply (le_div_iff₀ ip).mpr
      linarith only [e,mul_nonneg hp.le a,mul_nonpos_of_nonneg_of_nonpos hp.le upper]

theorem strict (b : Box m h L) (i : ℕ) (hi : 0 < i) (him : i < m) :
    0 < L i := by
  have hp := b.pos
  have ip : (0:R) < i := by exact_mod_cast hi
  have u := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):R) ≤ m by exact_mod_cast him) hp.le
  rw [b.scale,Nat.cast_add_one] at u
  have p : 0 ≤ 1-i*h-h := by linarith
  have q : 0 < 1-i*h+2*h := by linarith
  apply pos_of_mul_pos_right _ (mul_pos ip q).le
  linarith only [b.step i hi him,hp,mul_nonneg ip.le (mul_nonneg p (size b _ (by omega) him).1)]

theorem upper_face (b : Box m h L) (hm : 128 ≤ m) {U w g : ℕ → R}
    (i : ℕ) (hi : 0 < i) (him : i < m) (box : InBox L U i)
    (hw : LogDeriv U w i) (hg : RootStep h g w i) {a : R}
    (ha : 1 < a) (hc : a ≤ 21/20) (face : U i = 21/20*L i) :
    (1-i*h-h)*(21/20*L (i+1)) < (1-i*h+h)*U i+a*g i := by
  have hp := b.pos
  have ip : (0:R) < i := by exact_mod_cast hi
  have wu : (i:R)*U i ≤ w i := by
    rw [hw i hi le_rfl]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro k hk
    apply mem_range.mp at hk
    refine mul_nonneg (box (k+1) (by omega) (by omega)).1 ?_
    exact (logDeriv_bound b (U:=U) (w:=w) _ (by omega) (by omega)
      (fun j hj hjk => box j hj (by omega)) (fun j hj hjk => hw j hj (by omega))).1
  have neg := (negative b hm i hi him.le box hw hg).2.2
  have v : 0 < U i := by rw [face]; exact mul_pos (by norm_num) (strict b i hi him)
  have t : (i:R)*U i < a*(1:R)*(w i-cross g w i) := by
    linarith only [mul_lt_mul_of_pos_right ha (mul_pos ip v),
      mul_le_mul_of_nonneg_left (show (i:R)*U i ≤ w i-cross g w i by linarith) (show 0 ≤ a by linarith)]
  have d := congrArg (fun z => a*z) (hg i hi le_rfl)
  apply lt_of_mul_lt_mul_left _ ip.le
  have e := mul_lt_mul_of_pos_left t hp
  rw [face] at e ⊢
  linarith only [b.step i hi him,d,e,mul_le_mul_of_nonneg_left hc hp.le]
