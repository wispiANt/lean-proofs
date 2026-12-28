module

public import BoundProof.First45.Near

@[expose] public section

open Finset
namespace First45
variable {τ T₁ : ℝ}

noncomputable def rA (r t J : ℕ) : ℝ := (r:ℝ)*J/(t+r*J)
noncomputable def rE (r N d J : ℕ) : ℝ := (r:ℝ)*((d:ℝ)-J)/(N-r*J)

/-- what is used about the index `J`, first part -/
structure Rt0 (a B Y δ : ℝ) (I r t N d J : ℕ) : Prop where
  r1 : 0 < r
  J1 : I + 1 ≤ J
  Jd : J + I + 1 ≤ d
  JN : r*(J+I+1) ≤ N
  aA : a ≤ rA r t J
  EB : rE r N d J ≤ B
  inn : ∀ M' a' : ℕ, |(M':ℝ) - (t+r*J:ℕ)| ≤ Y*r → |(a':ℝ) - J| ≤ I →
    J ≤ t+r*J ∧ a' ≤ M' ∧ |lc M' a' - lc (t+r*J) J - (a'-J)*Real.log ((t+r*J:ℕ)/J) - (M'-(t+r*J:ℕ))*(J/(t+r*J:ℕ))| ≤ δ
  out : ∀ M' a' : ℕ, |(M':ℝ) - (N-r*J:ℕ)| ≤ Y*r → |(a':ℝ) - (d-J:ℕ)| ≤ I →
    d-J ≤ N-r*J ∧ a' ≤ M' ∧ |lc M' a' - lc (N-r*J) (d-J) - (a'-(d-J:ℕ))*Real.log ((N-r*J:ℕ)/(d-J:ℕ)) - (M'-(N-r*J:ℕ))*((d-J:ℕ)/(N-r*J:ℕ))| ≤ δ

/-- `κ = E - A - log (E / A)` -/
noncomputable def kp (r t N d J : ℕ) : ℝ := rE r N d J - rA r t J - Real.log (rE r N d J / rA r t J)

/-- what is used about the index `J` -/
structure Rt (a B Y δ : ℝ) (I r t N d J : ℕ) : Prop extends Rt0 a B Y δ I r t N d J where
  kap : |kp r t N d J| ≤ δ

namespace Rt0
variable {a B Y δ : ℝ} {I r t N d J : ℕ} (H : Rt0 a B Y δ I r t N d J)
include H

theorem facts : (0:ℝ) < r ∧ (0:ℝ) < J ∧ ((t+r*J:ℕ):ℝ) = t+r*J ∧ (0:ℝ) < t+r*J ∧ ((N-r*J:ℕ):ℝ) = N-r*J ∧ (r:ℝ)*(I+1) ≤ N-r*J ∧
    ((d-J:ℕ):ℝ) = d-J ∧ (I:ℝ)+1 ≤ d-J := by
  have h1 := H.r1; have h2 := H.J1; have h3 := H.Jd; have h4 := H.JN
  have h5 : r*(J+I+1) = r*J + r*(I+1) := by ring
  have r0 : (0:ℝ) < r := by exact_mod_cast h1
  have J0 : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  refine ⟨r0, J0, by push_cast; ring, by positivity, by rw [Nat.cast_sub (by omega)]; push_cast; ring, ?_, Nat.cast_sub (by omega), ?_⟩
  · have : (r:ℝ)*J + r*(I+1) ≤ N := by exact_mod_cast h5 ▸ h4
    linarith
  · have : (J:ℝ) + I + 1 ≤ d := by exact_mod_cast h3
    linarith

theorem A_eq : rA r t J = r * ((J:ℝ)/(t+r*J:ℕ)) := by rw [H.facts.2.2.1, rA]; ring
theorem E_eq : rE r N d J = r * (((d-J:ℕ):ℝ)/(N-r*J:ℕ)) := by
  obtain ⟨-, -, -, -, h5, -, h7, -⟩ := H.facts
  rw [h5, h7, rE]; ring

theorem pos : 0 < rA r t J ∧ 0 < rE r N d J := by
  obtain ⟨r0, J0, h3, h4, h5, h6, h7, h8⟩ := H.facts
  have : (0:ℝ) ≤ I := Nat.cast_nonneg _
  unfold rA rE
  have : (0:ℝ) < N - r*J := lt_of_lt_of_le (by positivity) h6
  have : (0:ℝ) < d - J := by linarith
  exact ⟨by positivity, by positivity⟩

/-- `log (E / A)` as a difference -/
theorem log_eq : Real.log (rE r N d J / rA r t J) =
    Real.log ((t+r*J:ℕ)/J) - Real.log ((N-r*J:ℕ)/(d-J:ℕ)) := by
  obtain ⟨r0, J0, h3, h4, h5, h6, h7, h8⟩ := H.facts
  have : (0:ℝ) ≤ I := Nat.cast_nonneg _
  have x1 : (0:ℝ) < (t+r*J:ℕ) := by rw [h3]; exact h4
  have x2 : (0:ℝ) < (N-r*J:ℕ) := by rw [h5]; exact lt_of_lt_of_le (by positivity) h6
  have x3 : (0:ℝ) < (d-J:ℕ) := by rw [h7]; linarith
  rw [← Real.log_div (by positivity) (by positivity), H.A_eq, H.E_eq]
  congr 1; field_simp

/-- neighbouring ranks -/
theorem cmp (hY : (I:ℝ) ≤ Y) {J' : ℕ} (h : |(J':ℝ) - J| ≤ I) : r*J' ≤ N ∧ J' ≤ d ∧ 0 < Wt r t N d J' ∧
    |Real.log (Wt r t N d J') - Real.log (Wt r t N d J) + kp r t N d J * (J'-J)| ≤ 2*δ := by
  obtain ⟨r0, J0, h3, h4, h5, h6, h7, h8⟩ := H.facts
  obtain ⟨g1, g2⟩ := abs_le.mp h
  have a1 : J' ≤ J + I := by exact_mod_cast (show (J':ℝ) ≤ J + I by linarith)
  have a2 : J' ≤ d := by have := H.Jd; omega
  have a3 : r*J' ≤ N := (Nat.mul_le_mul_left r (by omega)).trans H.JN
  have e1 : ((N-r*J':ℕ):ℝ) = N - r*J' := by rw [Nat.cast_sub a3]; push_cast; ring
  have e2 : ((d-J':ℕ):ℝ) = d - J' := Nat.cast_sub a2
  have m1 : |((t+r*J':ℕ):ℝ) - (t+r*J:ℕ)| ≤ Y*r := by
    push_cast
    rw [show (t:ℝ)+r*J'-(t+r*J) = r*(J'-J) by ring, abs_mul, abs_of_pos r0, mul_comm]; gcongr; exact h.trans hY
  have m2 : |((N-r*J':ℕ):ℝ) - (N-r*J:ℕ)| ≤ Y*r := by
    rw [e1, h5, show (N:ℝ)-r*J'-(N-r*J) = -(r*(J'-J)) by ring, abs_neg, abs_mul, abs_of_pos r0, mul_comm]; gcongr; exact h.trans hY
  obtain ⟨b1, b2, b3⟩ := H.inn _ J' m1 h
  obtain ⟨c1, c2, c3⟩ := H.out _ (d-J') m2 (by rw [e2, h7, show (d:ℝ)-J'-(d-J) = -(J'-J) by ring, abs_neg]; exact h)
  have hp : ∀ {x y : ℕ}, y ≤ x → (0:ℝ) < x.choose y := fun h => by exact_mod_cast Nat.choose_pos h
  refine ⟨a3, a2, mul_pos (hp b2) (hp c2), ?_⟩
  unfold Wt
  rw [Real.log_mul (hp b2).ne' (hp c2).ne', Real.log_mul (hp b1).ne' (hp c1).ne']
  change |lc _ _ + lc _ _ - (lc _ _ + lc _ _) + _| ≤ _
  rw [kp, H.log_eq, H.A_eq, H.E_eq]
  have := abs_add_le _ _ |>.trans (add_le_add b3 c3)
  rw [e1, e2] at this
  rw [h7, h5] at this ⊢
  push_cast at this ⊢
  convert this using 2 <;> ring

end Rt0

theorem up_pow {f : ℕ → ℝ} {J i₀ : ℕ} (h : ∀ i < i₀, 2 * f (J+i) ≤ f (J+i+1)) : 2^i₀ * f J ≤ f (J+i₀) := by
  induction i₀ with
  | zero => simp
  | succ i ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h i (by omega)
    rw [pow_succ, ← add_assoc]; linarith

theorem Wt_pos {r t N d j : ℕ} (hr : 0 < r) (h : d - j ≤ N - r*j) : 0 < Wt r t N d j := by
  unfold Wt
  have h1 := Nat.choose_pos (show j ≤ t + r*j by have := Nat.le_mul_of_pos_left j hr; omega)
  have h2 := Nat.choose_pos h
  positivity

set_option maxHeartbeats 1000000 in
theorem rates (h1 : 1 < τ) (hT : 1 ≤ T₁) (Z : ℕ) : ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ ∀ (K Y δ : ℝ) (I : ℕ), 0 ≤ Y → 0 < δ →
    ∃ C : ℕ, ∀ r t n N d J : ℕ, Reg τ T₁ C r t n N d → r*J ≤ Z*t → r*J < N → J ≤ d → d - J ≤ N - r*J →
    (∀ j, r*j ≤ N → j ≤ d → Wt r t N d j ≤ K * Wt r t N d J) → Rt a B Y δ I r t N d J := by
  obtain ⟨a₁, a10, a11, C₁, hC₁⟩ := small_ratio h1.le hT
  have hT0 : 0 < T₁ := by linarith
  obtain ⟨X, hX1, hX⟩ := big_ratio (τ := τ) (T₁ := T₁) (a := a₁/(4*((Z:ℝ)+1))) (by positivity)
  have hτ : 0 < τ - 1 := by linarith
  refine ⟨a₁/(2*((Z:ℝ)+1)), 2*X, by positivity, by linarith, fun K Y δ I hY hδ => ?_⟩
  obtain ⟨i₀, hi₀⟩ := pow_unbounded_of_one_lt K (one_lt_two : (1:ℝ) < 2)
  -- an index range that makes `kap` small
  obtain ⟨I₁, hI₁⟩ := exists_nat_ge ((Real.log (max K 1) + 2)/δ)
  set I' := I + I₁ + 1 with hI'
  set δ' := min δ 1 with hδ'
  have d0 : 0 < δ' := by positivity
  obtain ⟨C₂, hC₂⟩ := near 1 (Y+I') I' one_pos (by positivity) d0
  obtain ⟨C₃, hC₃⟩ := near (2*X) (Y+I') I' (by linarith) (by positivity) d0
  set c : ℝ := C₁ + C₂ + C₃ + (2*(i₀+C₂+I'+2)+4*i₀)/a₁ + T₁*(2*X*i₀+C₃+2*X*(I'+2))/(τ-1) with hc
  obtain ⟨C, hC⟩ := exists_nat_ge c
  have hId : δ' ≤ δ := min_le_left _ _
  have hd1 : δ' ≤ 1 := min_le_right _ _
  clear_value I' δ' c
  refine ⟨C, fun r t n N d J R hJZ hJN hJd hdP hW => ?_⟩
  have hr3 := R.r3; have r0 := R.r0; have hN := R.hN; have NR := R.NR
  have z1 : (0:ℝ) ≤ (2*(i₀+C₂+I'+2)+4*i₀)/a₁ := by positivity
  have z2 : (0:ℝ) ≤ T₁*(2*X*i₀+C₃+2*X*(I'+2))/(τ-1) := by
    have : 0 ≤ X := by linarith
    positivity
  have R1 : Reg τ T₁ C₁ r t n N d := R.mono (by
    have : (0:ℝ) ≤ C₂ := Nat.cast_nonneg _
    have : (0:ℝ) ≤ C₃ := Nat.cast_nonneg _
    have : (C₁:ℝ) ≤ C := by linarith
    exact_mod_cast this)
  have hWJ : 0 < Wt r t N d J := Wt_pos (by omega) hdP
  have hZ1 : (0:ℝ) < (Z:ℝ)+1 := by positivity
  have hCt : (C:ℝ)*r ≤ t := by exact_mod_cast R.ht
  have hJZ' : (r:ℝ)*J ≤ Z*t := by exact_mod_cast hJZ
  have hJN' : (r:ℝ)*J < N := by exact_mod_cast hJN
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  -- lower bound for `J`
  have hKW := mul_lt_mul_of_pos_right hi₀ hWJ
  have hJ1 : a₁*t < r*(J+i₀) := by
    by_contra hn
    push Not at hn
    have h2 := up_pow (f := Wt r t N d) (J := J) (i₀ := i₀) fun i hi => (hC₁ r t n N d (J+i) R1 (by
      refine le_trans ?_ hn
      have h3 : (i:ℝ)+1 ≤ i₀ := by exact_mod_cast hi
      push_cast; exact mul_le_mul_of_nonneg_left (by linarith) r0.le)).2.2
    have h3 : r*(J+i₀) ≤ N ∧ J+i₀ ≤ d := by
      rcases Nat.eq_zero_or_pos i₀ with h | h
      · rw [h]; exact ⟨hJN.le, hJd⟩
      · have := hC₁ r t n N d (J+i₀-1) R1 (by
          rw [Nat.cast_sub (by omega)]; push_cast
          refine le_trans (le_of_eq ?_) hn; ring)
        rw [show J+i₀-1+1 = J+i₀ by omega] at this
        exact ⟨this.1, this.2.1⟩
    have h4 := hW _ h3.1 h3.2
    linarith
  have n1 : (0:ℝ) ≤ C₁ := Nat.cast_nonneg _
  have n2 : (0:ℝ) ≤ C₂ := Nat.cast_nonneg _
  have n3 : (0:ℝ) ≤ C₃ := Nat.cast_nonneg _
  have n4 : (0:ℝ) ≤ i₀ := Nat.cast_nonneg _
  have n5 : (0:ℝ) ≤ I' := Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ r*C₂ := by positivity
  have p3 : (0:ℝ) ≤ r*C₃ := by positivity
  have p4 : (0:ℝ) ≤ r*i₀ := by positivity
  have p5 : (0:ℝ) ≤ r*I' := by positivity
  have hX0 : 0 ≤ X := by linarith
  have p6 : (0:ℝ) ≤ X*(r*i₀) := by positivity
  have p7 : r*(I'+2) ≤ X*(r*(I'+2)) := le_mul_of_one_le_left (by positivity) hX1
  have p8 : r*(i₀:ℝ) ≤ X*(r*i₀) := le_mul_of_one_le_left p4 hX1
  have q1 : (2*(i₀+C₂+I'+2)+4*i₀)/a₁ ≤ C := by linarith
  have q1' : (2*((i₀:ℝ)+C₂+I'+2)+4*i₀)*r ≤ a₁*t := by
    rw [div_le_iff₀ a10] at q1
    calc _ ≤ (C*a₁)*r := by gcongr
      _ = a₁*(C*r) := by ring
      _ ≤ _ := by gcongr
  have hJ2 : a₁*t/2 ≤ r*J := by linarith
  have hJ3 : (C₂:ℝ)+I'+2 ≤ J := by
    have : r*((C₂:ℝ)+I'+2) ≤ r*J := by linarith
    exact le_of_mul_le_mul_left this r0
  -- the outer sizes
  have q2 : T₁*(2*X*i₀+C₃+2*X*(I'+2))/(τ-1) ≤ C := by linarith
  have q2' : (2*X*i₀+C₃+2*X*(I'+2))*r ≤ (τ-1)*N := by
    rw [div_le_iff₀ hτ] at q2
    have h2 := R.Nbig
    have h3 : T₁*((2*X*i₀+C₃+2*X*(I'+2))*r) ≤ T₁*((τ-1)*N) := by
      calc _ = (T₁*(2*X*i₀+C₃+2*X*(I'+2)))*r := by ring
        _ ≤ (C*(τ-1))*r := by gcongr
        _ = (τ-1)*(r*C) := by ring
        _ ≤ (τ-1)*(T₁*N) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hlo := R.lo
  have hdJ : (τ-1)*N + (N-r*J) ≤ r*((d:ℝ)-J) := by linarith
  have hdJ2 : (C₃:ℝ)+I'+2 ≤ d - J := by
    have : r*((C₃:ℝ)+I'+2) ≤ r*((d:ℝ)-J) := by
      have : 0 ≤ 2*X*i₀*r := by positivity
      linarith
    exact le_of_mul_le_mul_left this r0
  have hE : r*((d:ℝ)-J) ≤ 2*X*(N-r*J) := by
    by_contra hn
    push Not at hn
    have hi : i₀ ≤ J := by
      have : ((i₀:ℝ)) ≤ J := by
        have : r*(i₀:ℝ) ≤ r*J := by linarith
        exact le_of_mul_le_mul_left this r0
      exact_mod_cast this
    have h2 := up_pow (f := fun i => Wt r t N d (J-i)) (J := 0) (i₀ := i₀) fun i hi' => by
      have e : J - i = (J-(i+1)) + 1 := by omega
      have e' : ((J-(i+1):ℕ):ℝ) = J - (i+1) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hi2 : (i:ℝ)+1 ≤ i₀ := by exact_mod_cast hi'
      have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have := hX C r t n N d (J-(i+1)) R (by
          rw [e', show (J:ℝ)-(i+1)+1 = J - i by ring]
          have h5 : r*(i:ℝ) ≤ r*i₀ := mul_le_mul_of_nonneg_left (by linarith) r0.le
          have h6 : (0:ℝ) ≤ r*i := by positivity
          have h3 : a₁*t/4 ≤ r*((J:ℝ)-i) := by linarith
          have h4 : (t:ℝ)+r*(J-i) ≤ (Z+1)*t := by linarith
          calc _ ≤ a₁/(4*((Z:ℝ)+1))*((Z+1)*t) := by gcongr
            _ = a₁*t/4 := by field_simp
            _ ≤ _ := h3) (by rw [← e]; exact (Nat.mul_le_mul_left r (by omega)).trans hJN.le) (by omega) (by
          rw [e']
          have h3 : X*(r*((i:ℝ)+1)) ≤ X*(r*i₀) := by gcongr
          have h4 : 0 ≤ r*((i:ℝ)+1) := by positivity
          have h5 : 0 ≤ (C₃+2*X*(I'+2))*r := by positivity
          have h6 : 2*(X*(r*i₀)) ≤ r*((d:ℝ)-J) := by linarith
          linarith)
      rw [← e] at this
      simp only [zero_add]
      linarith
    simp only [zero_add, Nat.sub_zero] at h2
    have h4 := hW (J-i₀) ((Nat.mul_le_mul_left r (by omega)).trans hJN.le) (by omega)
    linarith
  -- the local estimates
  have eN : ((N-r*J:ℕ):ℝ) = N - r*J := by rw [Nat.cast_sub hJN.le]; push_cast; ring
  have ed : ((d-J:ℕ):ℝ) = d - J := Nat.cast_sub hJd
  have hrC2 : C₂ ≤ r := by
    have h2 : (C₂:ℝ) ≤ C := by linarith
    have : C₂ ≤ C := by exact_mod_cast h2
    exact this.trans R.hr
  have hrC3 : C₃ ≤ r := by
    have h2 : (C₃:ℝ) ≤ C := by linarith
    have : C₃ ≤ C := by exact_mod_cast h2
    exact this.trans R.hr
  have near1 := fun M' a' => hC₂ r (t+r*J) J M' a' hrC2 (by
    have : (C₂:ℝ) ≤ J := by linarith
    exact_mod_cast this) (by push_cast; linarith)
  have near2 := fun M' a' => hC₃ r (N-r*J) (d-J) M' a' hrC3 (by
    have : (C₃:ℝ) ≤ (d-J:ℕ) := by rw [ed]; linarith
    exact_mod_cast this) (by rw [eN, ed]; exact hE)
  have hMI : (r:ℝ)*(I'+2) ≤ N - r*J := by
    have h2 : 2*X*(r*(I'+2)) ≤ 2*X*(N-r*J) := by
      have : 0 ≤ (2*X*i₀+C₃)*r := by positivity
      linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hI1 : (I:ℝ) ≤ I' := by rw [hI']; push_cast; linarith [(Nat.cast_nonneg I₁ : (0:ℝ) ≤ I₁)]
  -- the first part, once with the large index range and once with the required one
  have big : Rt0 (a₁/(2*((Z:ℝ)+1))) (2*X) (Y+I') δ' I' r t N d J := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, near1, near2⟩
    · exact_mod_cast (show (I':ℝ)+1 ≤ J by linarith)
    · exact_mod_cast (show (J:ℝ)+I'+1 ≤ d by linarith)
    · exact_mod_cast (show (r:ℝ)*(J+I'+1) ≤ N by linarith)
    · unfold rA
      rw [le_div_iff₀ (by have := mul_pos r0 (show (0:ℝ) < J by linarith); linarith)]
      calc _ ≤ a₁/(2*((Z:ℝ)+1))*((Z+1)*t) := by gcongr; linarith
        _ = a₁*t/2 := by field_simp
        _ ≤ _ := hJ2
    · unfold rE; rw [div_le_iff₀ (by have := mul_pos r0 (show (0:ℝ) < I'+2 by linarith); linarith)]; exact hE
  have small : Rt0 (a₁/(2*((Z:ℝ)+1))) (2*X) Y δ I r t N d J := by
    refine ⟨by omega, by have := big.J1; omega, by have := big.Jd; omega,
      (Nat.mul_le_mul_left r (by omega)).trans big.JN, big.aA, big.EB, fun M' a' h2 h3 => ?_, fun M' a' h2 h3 => ?_⟩
    · obtain ⟨x1, x2, x3⟩ := near1 M' a' (h2.trans (by gcongr; linarith)) (h3.trans hI1)
      exact ⟨x1, x2, x3.trans hId⟩
    · obtain ⟨x1, x2, x3⟩ := near2 M' a' (h2.trans (by gcongr; linarith)) (h3.trans hI1)
      exact ⟨x1, x2, x3.trans hId⟩
  refine ⟨small, ?_⟩
  -- `κ` is small, since ranks at distance `I'` on both sides are not much larger
  have hK1 : 0 < max K 1 := by positivity
  have key : ∀ J' : ℕ, |(J':ℝ)-J| ≤ I' → - kp r t N d J * (J'-J) ≤ Real.log (max K 1) + 2 := by
    intro J' h2
    obtain ⟨x1, x2, x3, x4⟩ := big.cmp (by linarith) h2
    have h3 : Wt r t N d J' ≤ max K 1 * Wt r t N d J :=
      (hW J' x1 x2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hWJ.le)
    have h4 := Real.log_le_log x3 h3
    rw [Real.log_mul hK1.ne' hWJ.ne'] at h4
    have := (abs_le.mp x4).1
    linarith
  have hI'0 : (0:ℝ) < I' := by rw [hI']; positivity
  have k1 := key (J+I') (by push_cast; rw [add_sub_cancel_left, abs_of_pos hI'0])
  have k2 := key (J-I') (by rw [Nat.cast_sub (by have := big.J1; omega), sub_sub_cancel_left, abs_neg, abs_of_pos hI'0])
  rw [Nat.cast_sub (by have := big.J1; omega)] at k2
  push_cast at k1
  have h5 : Real.log (max K 1) + 2 ≤ δ * I' := by
    rw [div_le_iff₀ hδ] at hI₁
    have : (I₁:ℝ) ≤ I' := by rw [hI']; push_cast; linarith [(Nat.cast_nonneg I : (0:ℝ) ≤ I)]
    have := mul_le_mul_of_nonneg_left this hδ.le
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_of_mul_le_mul_right (a := (I':ℝ)) ?_ hI'0; linarith
  · refine le_of_mul_le_mul_right (a := (I':ℝ)) ?_ hI'0; linarith

end First45
