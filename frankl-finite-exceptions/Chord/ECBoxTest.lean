module

public import Chord.BoxCover

@[expose] public section

/-! One integer test for all bounds E and C. With B = 1+ra-j and A = A₀+A₁a the expression is
γ(f·ra-D)+(τ-A)B+AW-A₁r+C+aE, where W is replaced by its lower bound. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- p+q·μ-n-o·μ in units 2^-20 -/
structure Lin where
  (p q n o : Nat)

noncomputable def lo (L : Lin) (m₀ m₁ : Nat) (k : Nat → Bool) : Bool :=
  Lin.rec (fun p q n o => seq (Nat.sub (Nat.add p (Nat.div (Nat.mul q m₀) 16384))
    (Nat.add (Nat.add n (Nat.div (Nat.mul o m₁) 16384)) 2)) k) L
noncomputable def hi (L : Lin) (m₀ m₁ : Nat) (k : Nat → Bool) : Bool :=
  Lin.rec (fun p q n o => seq (Nat.sub (Nat.add (Nat.add p (Nat.div (Nat.mul q m₁) 16384)) 2)
    (Nat.add n (Nat.div (Nat.mul o m₀) 16384))) k) L
def flip (L : Lin) : Lin := ⟨L.n,L.o,L.p,L.q⟩

structure ETest where
  (kind τ : Nat)
  (f A₀ A₁ C E : Lin)
  (v₀ v₁ v₂ n₀ n₁ : Nat)

noncomputable def etest (a₀ a₁ m₀ m₁ : Nat) (B : Bounds) (T : ETest) : Bool :=
  Bounds.rec (fun ral rah _ _ rl rh kl kh Dl Dh q₀ p₀ _ =>
  ETest.rec (fun kind τ f A₀ A₁ C E v₀ v₁ v₂ n₀ n₁ =>
  lo f m₀ m₁ fun fl => hi f m₀ m₁ fun fh => lo (flip f) m₀ m₁ fun gl => hi (flip f) m₀ m₁ fun gh =>
  lo A₀ m₀ m₁ fun A₀l => hi A₀ m₀ m₁ fun A₀h => lo A₁ m₀ m₁ fun A₁l => hi A₁ m₀ m₁ fun A₁h =>
  lo C m₀ m₁ fun Cl => hi (flip C) m₀ m₁ fun Ch => lo E m₀ m₁ fun El => hi (flip E) m₀ m₁ fun Eh =>
  seq (Nat.add kl (Nat.div (Nat.mul fl rl) 1048576)) fun j₁ =>
  seq (Nat.succ (Nat.div (Nat.mul gh rh) 1048576)) fun j₂ =>
  seq (Nat.succ (Nat.add kh (Nat.div (Nat.mul fh rh) 1048576))) fun j₃ =>
  seq (Nat.div (Nat.mul gl rl) 1048576) fun j₄ =>
  seq (Nat.add A₀l (Nat.div (Nat.mul A₁l a₀) 1024)) fun Al =>
  seq (Nat.add A₀h (Nat.succ (Nat.div (Nat.mul A₁h a₁) 1024))) fun Ah =>
  seq (Nat.sub (Nat.add v₀ (Nat.div (Nat.mul v₂ (Nat.div (Nat.mul m₁ m₁) 16384)) 16384))
    (Nat.succ (Nat.div (Nat.mul v₁ m₁) 16384))) fun V =>
  seq (Nat.add n₀ (Nat.div (Nat.add (Nat.mul n₁ m₁) 16383) 16384)) fun y =>
  seq (Nat.div (Nat.mul p₀ 1048576) (Nat.succ (Nat.add q₀ (Nat.div (Nat.mul
    (Nat.succ (Nat.div (Nat.mul y (Nat.sub 1048576 y)) 1048576)) p₀) 1048576)))) fun sat =>
  seq (Nat.add (Nat.add (Nat.mul Al (Nat.div (Nat.mul V sat) 1048576))
      (Nat.mul (Nat.sub τ Ah) (Nat.sub (Nat.add (Nat.add 1048576 ral) j₄) j₃)))
    (Nat.mul 1048576 (Nat.add Cl (Nat.div (Nat.mul El a₀) 1024)))) fun P =>
  seq (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub Ah τ) (Nat.sub (Nat.add (Nat.add 1048576 rah) j₂) j₁))
      (Nat.mul (Nat.sub τ Al) (Nat.sub j₃ (Nat.add (Nat.add 1048576 ral) j₄)))) (Nat.mul A₁h rh))
    (Nat.mul 1048576 (Nat.add Ch (Nat.succ (Nat.div (Nat.mul Eh a₁) 1024))))) fun N =>
  Nat.rec (Nat.ble N P) (fun k _ => Nat.rec
    (Nat.ble (Nat.add (Nat.add N (Nat.mul gh rah)) (Nat.mul Dh 1048576)) (Nat.add P (Nat.mul fl ral)))
    (fun _ _ => Nat.ble (Nat.add N (Nat.mul fh rah)) (Nat.add (Nat.add P (Nat.mul gl ral)) (Nat.mul Dl 1048576))) k) kind) T) B

/-- `x` is the linear form at μ, up to rounding. -/
def IsLin (L : Lin) (x μ : ℝ) : Prop := |1048576*x-(L.p+L.q*μ-(L.n+L.o*μ))| ≤ 1

theorem IsLin.flip {L : Lin} {x μ : ℝ} (h : IsLin L x μ) : IsLin (flip L) (-x) μ := by
  unfold IsLin MeanBox.flip at *; rw [← abs_neg]; refine le_of_eq_of_le ?_ h; congr 1; dsimp only; ring

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num

theorem lo_hi_sound {L : Lin} {x μ : ℝ} {m₀ m₁ : ℕ} (h : IsLin L x μ) (h₀ : (m₀ : ℝ)/16384 ≤ μ)
    (h₁ : μ ≤ (m₁ : ℝ)/16384) : ∃ l u l' u' : ℕ,
      (∀ k, lo L m₀ m₁ k = k l) ∧ (∀ k, hi L m₀ m₁ k = k u) ∧ (∀ k, lo (flip L) m₀ m₁ k = k l') ∧
      (∀ k, hi (flip L) m₀ m₁ k = k u') ∧ (l : ℝ)-u' ≤ 1048576*x ∧ 1048576*x ≤ (u : ℝ)-l' ∧
      (l : ℝ) ≤ max (1048576*x) 0 ∧ (l' : ℝ) ≤ max (-(1048576*x)) 0 := by
  obtain ⟨p,q,n,o⟩ := L
  have k₁ := abs_le.mp h
  simp only at k₁
  have a₁ := mul_le_mul_of_nonneg_left h₀ (c q); have a₂ := mul_le_mul_of_nonneg_left h₁ (c q)
  have a₃ := mul_le_mul_of_nonneg_left h₀ (c o); have a₄ := mul_le_mul_of_nonneg_left h₁ (c o)
  have b₁ := fl (q*m₀) 16384; have b₂ := cl (q*m₁) (d := 16384) (by norm_num)
  have b₃ := fl (o*m₀) 16384; have b₄ := cl (o*m₁) (d := 16384) (by norm_num)
  push_cast at b₁ b₂ b₃ b₄
  refine ⟨_,_,_,_,fun k => seq_eq _ k,fun k => seq_eq _ k,fun k => seq_eq _ k,fun k => seq_eq _ k,?_,?_,?_,?_⟩
  · change ((p+q*m₀/16384-(n+o*m₁/16384+2) : ℕ) : ℝ)-(n+o*m₁/16384+2-(p+q*m₀/16384) : ℕ) ≤ _
    rcases le_total (p+q*m₀/16384) (n+o*m₁/16384+2) with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]; push_cast; linarith
  · change _ ≤ ((p+q*m₁/16384+2-(n+o*m₀/16384) : ℕ) : ℝ)-(n+o*m₀/16384-(p+q*m₁/16384+2) : ℕ)
    rcases le_total (p+q*m₁/16384+2) (n+o*m₀/16384) with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]; push_cast; linarith
  · change ((p+q*m₀/16384-(n+o*m₁/16384+2) : ℕ) : ℝ) ≤ _
    refine (sub_le_max (x := p+q*μ) (y := n+o*μ+1) ?_ ?_).trans (max_le_max_right _ ?_)
    · push_cast; linarith
    · push_cast; linarith
    · linarith
  · change ((n+o*m₀/16384-(p+q*m₁/16384+2) : ℕ) : ℝ) ≤ _
    refine (sub_le_max (x := n+o*μ) (y := p+q*μ+1) ?_ ?_).trans (max_le_max_right _ ?_)
    · push_cast; linarith
    · push_cast; linarith
    · linarith

end Chord.AnalyticKernel.MeanBox
