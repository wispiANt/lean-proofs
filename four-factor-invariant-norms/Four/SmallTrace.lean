module

public import Four.SmallCyclic
public import Four.SmallRank

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 2000000
variable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ} [NeZero n] {k : ℕ}
variable {P Q Z : Mat d ℂ}
local notation "M" => Mat (Fin n × d) ℂ
local notation "E" => coord d ℂ (n := n)

def columns (U : Fin n → unitaryGroup (Fin n × d) ℂ) (D : Matrix (Fin n × d) d ℂ)
    (i : Fin n) := (U i).val * D

def compressed (D : Matrix (Fin n × d) d ℂ) :=
  Dᴴ * multiplier E (D*Dᴴ) (D*Dᴴ) (D*Dᴴ) * D

omit [NeZero n] in
lemma hermitian (D : Matrix (Fin n × d) d ℂ) : (compressed D).IsHermitian := by
  let A := fun i : Fin n => Dᴴ * E i * D
  have ha (i) : 0 ≤ A i := by
    have h : Proj (E i) := ⟨by simp [coord,diagonal_conjTranspose],by rw [coord_mul,ite_eq_left rfl]⟩
    exact (h.pos.posSemidef.conjTranspose_mul_mul_same D).nonneg
  rw [compressed,compress_multiplier D E (A := A) (fun _ => rfl)]
  exact scaledHerm ha

lemma column_family (U : Fin n → unitaryGroup (Fin n × d) ℂ) (h : Translated U)
    (D : Matrix (Fin n × d) d ℂ) : Family (columns U D) (Dᴴ*D) (compressed D) := by
  intro i
  have u : (U i).valᴴ * (U i).val = 1 := (U i).property.1
  have x (j) : columns U D j * (columns U D j)ᴴ = (U j).val * (D*Dᴴ) * (U j).valᴴ := by
    simp only [columns,conjTranspose_mul,Matrix.mul_assoc]
  simp only [x]
  rw [h (D*Dᴴ) i]
  have a (Y : Matrix (Fin n × d) d ℂ) :
      (U i).valᴴ * ((U i).val * Y) = Y := by rw [← Matrix.mul_assoc,u,Matrix.one_mul]
  simp only [columns,conjTranspose_mul,compressed,Matrix.mul_assoc,a,and_self]

omit [NeZero n] in
lemma fourth (D : Matrix (Fin n × d) d ℂ) : 0 ≤ (Dᴴ*D)^4 := by
  have h := (posSemidef_conjTranspose_mul_self ((Dᴴ*D)*(Dᴴ*D))).nonneg
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,pow_succ,pow_zero,
    Matrix.one_mul,Matrix.mul_assoc] using h

lemma sharp_bound (g : Goal (Fin n × d) n T)
    (U : Fin n → unitaryGroup (Fin n × d) ℂ) (h : Translated U)
    (D : Matrix (Fin n × d) d ℂ)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) (et : tr P + tr Q = k)
    (hk : k ≤ Fintype.card d) :
    tr ((P-Q)*compressed D) ≤ ky (fourth D).posSemidef.isHermitian k ∧
    (Sharp (Fin n × d) n T →
      tr ((P-Q)*compressed D) = ky (fourth D).posSemidef.isHermitian k →
      Vanish (columns U D) P Q ∨ Vanish (columns U D) 1 0) := by
  let l := posSemidef_conjTranspose_mul_self D
  let W := l.isHermitian.eigenvectorUnitary
  let x := l.isHermitian.eigenvalues
  have e : Dᴴ*D = spec W x := spectral _
  have f : (Dᴴ*D)^4 = (1:ℝ) • spec W (fun i => x i^4) := by
    rw [e,one_smul]
    simp only [pow_succ,pow_zero,spec_mul,one_mul]
  have b := spec_fan W (f := fun i => x i^4) (fun i => pow_nonneg (l.eigenvalues_nonneg i) 4)
    1 zero_le_one f (fourth D) hk
  have a := column_family U h D
  rw [e] at a
  rw [b,one_mul]
  exact family_bound g _ W x l.eigenvalues_nonneg a (hermitian D) p q o (by rw [tr_add,et]) hk

lemma trace_goal (g : Goal (Fin n × d) n T)
    (U : Fin n → unitaryGroup (Fin n × d) ℂ) (h : Translated U) : TraceGoal n d ℂ := by
  intro D P Q k p q o et hk
  dsimp only
  rw [Matrix.sub_mul,tr_sub,trace_lift,trace_lift,← tr_sub,← Matrix.sub_mul]
  exact (sharp_bound g U h D p q o et hk).1

theorem fourier_of_goal (hn : 4 ≤ n) (hu : n ≤ 7)
    (g : Goal (Fin n × d) n T) (p : Cyclic n) : FourierGoal p d := by
  have h : TraceGoal n d ℂ := by
    rcases hn.eq_or_lt with h|h
    · subst n
      exact trace_goal g _ klein_translation
    · exact trace_goal g _ (cyclic_translation h hu p)
  intro D P Q k hp hq o t hk
  have a := h D P Q k hp hq o t hk
  dsimp only at a
  rw [p.cubic_eq hn] at a
  exact a

end
end UI4.Small
