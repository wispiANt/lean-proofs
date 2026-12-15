module

public import Lee.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lee
open Finset Real

lemma power_step {p s : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p ≤ 1) (q : ℕ) :
    p^q - (p-s)^q ≤ q*s ∧
    |(p^q - (p-s)^q)*p - q*p^q*s| ≤ (q : ℝ)^2*s^2 := by
  have hp' := hs.trans hsp
  induction q with
  | zero => simp
  | succ q ih =>
    have hd := sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hsp) (sub_le_self p hs) q)
    have he : p^(q+1) - (p-s)^(q+1) = (p^q-(p-s)^q)*p + (p-s)^q*s := by
      rw [pow_succ,pow_succ]; ring
    rw [he,Nat.cast_succ]
    constructor
    · linarith only [ih.1,mul_le_of_le_one_right hd hp,
        mul_le_of_le_one_left hs (pow_le_one₀ (n := q) (sub_nonneg.mpr hsp) (by linarith))]
    have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp ih.2).1 hp'
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp ih.2).2 hp'
    have h₃ := mul_le_of_le_one_right (show 0 ≤ (q : ℝ)^2*s^2 by positivity) hp
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd hp) hs
    have h₅ := mul_le_mul_of_nonneg_right ih.1 hs
    rw [pow_succ]
    have h₆ : 0 ≤ (q : ℝ)*s^2 := by positivity
    have h₇ := mul_nonneg (mul_nonneg hd hp') hs
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,sq_nonneg s]

noncomputable def density (q : ℕ) : ℝ := ((q : ℝ)+1) * 2^(q+1)
noncomputable def drift (q : ℕ) : ℝ :=
  let k := (q : ℝ)+1
  ((q : ℝ)*k)^2 + k^2*q + 4*density q*((q : ℝ)^2*k + q + 1)

lemma density_pos (q : ℕ) : 0 < density q := by unfold density; positivity
lemma drift_pos (q : ℕ) : 0 < drift q := by unfold drift density; dsimp; positivity

lemma center_error {N D p : ℝ} (hN : 0 < N) (hD : 0 < D) (q : ℕ)
    (hs : ((q : ℝ)+1)/N ≤ p) (hp : p ≤ 1) :
    let k := (q : ℝ)+1
    let b := D*p^q - D*(p-k/N)^q
    let L := N*p*(D*p^q)/k
    b*N ≤ D*(q*k) ∧ |b*L - q*(D*p^q)^2| * N ≤ D^2*((q : ℝ)^2*k) := by
  let k := (q : ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  have h := power_step (by positivity : 0 ≤ k/N) hs hp q
  have hp' : 0 ≤ p := (div_pos hk hN).le.trans hs
  change (D*p^q-D*(p-k/N)^q)*N ≤ D*(q*k) ∧
    |(D*p^q-D*(p-k/N)^q)*(N*p*(D*p^q)/k) - q*(D*p^q)^2| * N ≤ D^2*((q : ℝ)^2*k)
  constructor
  · rw [← mul_sub, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hN).mp (by
      rw [mul_div_assoc]; exact h.1)) hD.le)
  have he : (D*p^q-D*(p-k/N)^q)*(N*p*(D*p^q)/k) - q*(D*p^q)^2 =
      (D^2*p^q*N/k)*((p^q-(p-k/N)^q)*p-q*p^q*(k/N)) := by field_simp
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^2*p^q*N/k)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ D^2*p^q*N/k)) hN.le) ?_
  calc
    _ = D^2*((q : ℝ)^2*k)*p^q := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (n := q) hp' hp)

lemma scalar_drift {N D n L E h b c : ℝ} (q : ℕ)
    (hN : 0 < N) (hD : 0 < D) (hdn : D ≤ N) (hn : n ≤ N) (he : 0 ≤ E)
    (hl : N*D ≤ 2*density q*L)
    (hh : h^2 ≤ N*E) (hh' : |h| ≤ N*D) (hb : 0 ≤ b)
    (hb' : b*N ≤ D*(q*((q : ℝ)+1)))
    (ha : |b*(n*c/((q : ℝ)+1)) - q*c^2| * N ≤ D^2*((q : ℝ)^2*(q+1)))
    (hs : h = L*((q : ℝ)+1)-n*c) :
    L*(E+n*b^2+((q : ℝ)+1)^2*(q*D)) + 2*((b*L-q*c^2)*h+D*E) + L*(N*D) ≤
      L*((1+drift q/N)*(E+N*D)) := by
  let k := (q : ℝ)+1
  let a := b*(n*c/k) - q*c^2
  let C := (q : ℝ)^2*k+q+1
  let B := ((q : ℝ)*k)^2+k^2*q
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := pos_of_mul_pos_right ((mul_pos hN hD).trans_le hl)
    (by have := density_pos q; positivity)
  have h₁ : n*b^2 ≤ D * ((q : ℝ)*k)^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hb hN.le) hb' 2
    have hd := mul_le_mul_of_nonneg_right hdn
      (show 0 ≤ D*((q : ℝ)*k)^2 by positivity)
    have hn' := mul_le_mul_of_nonneg_right hn (sq_nonneg b)
    apply le_of_mul_le_mul_right _ hN
    unfold k at *
    linarith only [h,hd,mul_le_mul_of_nonneg_right hn' hN.le]
  have h₂ : a*h ≤ D*(N*D)*((q : ℝ)^2*k) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hh' (abs_nonneg a)).trans ?_
    have ha' : |a| * N ≤ D^2*((q : ℝ)^2*k) := ha
    have hd := mul_le_mul_of_nonneg_right hdn (show 0 ≤ D^2*((q : ℝ)^2*k) by positivity)
    linarith only [hd,mul_le_mul_of_nonneg_right ha' hD.le]
  have h₃ : b*h^2/k ≤ D*q*E := by
    rw [div_le_iff₀ hk]
    have h : b*N ≤ D*(q*k) := hb'
    linarith only [mul_le_mul_of_nonneg_left hh hb, mul_le_mul_of_nonneg_right h he]
  have h₄ : (b*L-q*c^2)*h+D*E ≤ D*C*(E+N*D) := by
    rw [show (b*L-q*c^2)*h = a*h+b*h^2/k by
      unfold a k; rw [hs]; field_simp; ring]
    unfold C
    linarith only [h₂,h₃,show 0 ≤ D*((q : ℝ)^2*k)*E by positivity,
      show 0 ≤ D*(q+1 : ℝ)*(N*D) by positivity]
  have h₅ := mul_le_mul_of_nonneg_right hl (show 0 ≤ C*(E+N*D) by unfold C; positivity)
  have h₆ : N*(n*b^2+k^2*(q*D)) ≤ B*(E+N*D) := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left h₁ hN.le,show 0 ≤ (((q : ℝ)*k)^2+k^2*q)*E by positivity]
  have h₇ : drift q = B + 4*density q*C := rfl
  rw [h₇]
  apply le_of_mul_le_mul_right _ hN
  have heq : (B + 4*density q*C)/N*N = B + 4*density q*C := div_mul_cancel₀ _ hN.ne'
  unfold k at *
  linarith only [mul_le_mul_of_nonneg_right h₄ hN.le,h₅,mul_le_mul_of_nonneg_left h₆ hL.le,
    congrArg (fun x : ℝ => L*x*(E+N*D)) heq]

end Lee
