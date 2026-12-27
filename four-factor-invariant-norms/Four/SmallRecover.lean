module

public import Four.SmallTrace

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1500000
variable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ} [NeZero n] {k : ℕ}
variable {P Q : Mat d ℂ} {A : Fin n → Mat d ℂ}

def kleinPhases : Three.Phases 4 where
  w i j := (Klein.w i j : ℂ)
  unit i j := by
    simp only [Klein.w]
    split <;> norm_num
  ortho i j := by
    have t := congrArg (fun z : ℤ => (z : ℂ)) (Klein.w_ortho i j)
    rw [← Klein.sum_four] at t
    simp only [Int.cast_sum,Int.cast_mul] at t
    simp only [star_intCast]
    rw [t]
    split <;> norm_num

/-- A family of unitary translates with orthogonal scalar phases. -/
lemma phase_system (hn : 4 ≤ n) (hu : n ≤ 7) :
    ∃ (U : Fin n → unitaryGroup (Fin n × d) ℂ) (w : Three.Phases n),
      Translated U ∧ ∀ a, (U a).val = diagonal (fun i => w.w a i.1) := by
  rcases hn.eq_or_lt with h|h
  · subst n
    exact ⟨Klein.U,kleinPhases,klein_translation,fun _ => rfl⟩
  obtain ⟨p⟩ := cyclic_exists n
  exact ⟨p.unitaryPhase,p.toPhases,cyclic_translation h hu p,fun _ => rfl⟩

omit [NeZero n] in
lemma column_eq (U : Fin n → unitaryGroup (Fin n × d) ℂ) (w : Three.Phases n)
    (e : ∀ a, (U a).val = diagonal (fun i => w.w a i.1)) (a : Fin n) :
    columns U (colMap A) a = w.column a A := by
  rw [columns,e,Three.Phases.column]
  ext r j
  simp only [diagonal_mul,Matrix.sum_apply,Matrix.smul_apply,Three.Phases.piece,coord]
  simp [smul_eq_mul,ite_mul]

omit [NeZero n] in
lemma common_of_vanish (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P) (q : Proj Q)
    (U : Fin n → unitaryGroup (Fin n × d) ℂ) (w : Three.Phases n)
    (e : ∀ a, (U a).val = diagonal (fun i => w.w a i.1))
    (v : Vanish (columns U (colMap A)) P Q) :
    S A * Q = 0 ∧ ∀ i, A i*P = avg n • (S A*P) := by
  apply w.recover (by omega) ha q p
  intro a b c g
  obtain ⟨x,y⟩ := v a b g.1
  rw [column_eq U w e] at x
  rw [column_eq U w e,column_eq U w e] at y
  constructor
  · rw [Two.liftM,x,Matrix.zero_mul]
  · rw [Three.Phases.big,Two.liftM,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (w.column a A * P),
      y,Matrix.mul_zero,Matrix.zero_mul]

lemma recover (hn : 4 ≤ n) (hu : n ≤ 7) (g : Goal (Fin n × d) n T)
    (sh : Sharp (Fin n × d) n T) (ha : ∀ i, 0 ≤ A i)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) (et : tr P + tr Q = k)
    (hk : k ≤ Fintype.card d)
    (eq : tr ((P-Q)*scaled A) = ky (fourthHerm ha) k) :
    (S A * Q = 0 ∧ ∀ i, A i*P = avg n • (S A*P)) ∨
      (∀ i, A i = avg n • S A) := by
  obtain ⟨U,w,h,e⟩ := phase_system (d := d) hn hu
  have z : compressed (colMap A) = scaled A := compress_multiplier _ _ (col_coord ha)
  have v := (sharp_bound g U h (colMap A) p q o et hk).2 sh
    (by simpa only [z,ky,col_gram ha] using eq)
  rcases v with a|a
  · left; exact common_of_vanish hn ha p q U w e a
  · right
    have s := (common_of_vanish hn ha (P := 1) (Q := 0) ⟨by simp,by simp⟩
      ⟨by simp,by simp⟩ U w e a).2
    simpa only [Matrix.mul_one] using s

end
end UI4.Small
