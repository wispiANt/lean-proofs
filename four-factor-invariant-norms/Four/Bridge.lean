module

public import Four.Residual
public import Four.Twists
public import UI3.Embed

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
set_option maxHeartbeats 1200000

/-- Real coefficients of the trilinear multiplier, in factored form. -/
def coefficient (a b c : Fin n) : ℝ :=
  signWeight b * direction b a * direction b c + remainder a b c

lemma cancellation (hn : 4 ≤ n) (a c : Fin n) : ∑ b, coefficient a b c = 0 := by
  obtain ⟨p⟩ := cyclic_exists n
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_zero,coefficient,p.factorization hn]
    using p.sum_weight a c

def cubicForm {m : Type*} [Fintype m] (X : Fin n → Mat m K) :=
  ∑ b, ∑ a, ∑ c, coefficient a b c • (X a * X b * X c)

lemma Cyclic.cubic_eq (p : Cyclic n) (hn : 4 ≤ n) (X : Mat (Fin n × d) ℂ) :
    multiplier (coord d ℂ) X X X = cubicForm (fun a => p.twist a X) := by
  rw [p.expansion]
  simp only [Fintype.sum_prod_type,p.factorization hn,cubicForm,coefficient,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [sum_comm]
  rfl

def FourierGoal (p : Cyclic n) (d : Type*) [Fintype d] [DecidableEq d] :=
  ∀ (D : Matrix (Fin n × d) d ℂ) (P Q : Mat d ℂ) (k : ℕ),
    Proj P → Proj Q → P*Q = 0 → tr P + tr Q = k → k ≤ Fintype.card d →
    tr ((Two.liftM D P - Two.liftM D Q) *
      cubicForm (fun a => p.twist a (D*Dᴴ))) ≤
      ky (show ((Dᴴ*D)^4).IsHermitian by change (((Dᴴ*D)^4)ᴴ) = _; simp) k

lemma trace_of_fourier {p : Cyclic n} (hn : 4 ≤ n) (h : FourierGoal p d) :
    TraceGoal n d ℂ := by
  intro D P Q k hp hq o t hk
  dsimp only
  rw [p.cubic_eq hn]
  exact h D P Q k hp hq o t hk

omit [NeZero n] in
lemma complex_scaled (A : Fin n → Mat d K) :
    scaled (fun i => Three.cm (A i)) = Three.cm (scaled A) := by
  simp only [scaled,Three.cm_scale,F₄,map_sum,apply_ite Three.cm,map_mul,map_zero]

omit [NeZero n] in
/-- It suffices to handle complex data. Tests cross the embedding individually,
so equality of real and complex Ky Fan norms for arbitrary inputs is unnecessary. -/
lemma ky_of_complex (tb : TraceGoal n d ℂ) {A : Fin n → Mat d K}
    (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k := by
  suffices ∀ j, j ≤ Fintype.card d →
      ky (scaledHerm ha) j ≤ ky (fourthHerm ha) j by
    simpa only [ky,fan,min_assoc,min_self] using this _ (min_le_right k (Fintype.card d))
  intro j hj
  obtain ⟨P,Q,p,q,o,t,u,_⟩ := select (scaledHerm ha) hj
  let B := fun i => Three.cm (A i)
  have hb : ∀ i, 0 ≤ B i := fun i => Three.cm_pos (ha i)
  have g := tb (colMap B) (Three.cm P) (Three.cm Q) j (Three.cm_proj p) (Three.cm_proj q)
    (by rw [← map_mul,o,map_zero]) (by rw [Three.cm_tr,Three.cm_tr,t]) hj
  dsimp only at g
  rw [Matrix.sub_mul,tr_sub,trace_lift,trace_lift,compress_multiplier _ _ (col_coord hb),
    show scaled B = _ from complex_scaled A,← map_mul,← map_mul,Three.cm_tr,Three.cm_tr] at g
  have hs := (fourthPos ha).posSemidef
  let U := hs.isHermitian.eigenvectorUnitary
  let x := hs.isHermitian.eigenvalues
  have e : S A ^ 4 = spec U x := spectral _
  have f : S B ^ 4 = (1:ℝ) • spec (Three.cmU U) x := by
    rw [one_smul,← Three.cm_spec,← e,map_pow,show S B = Three.cm (S A) by simp [B,S]]
  have r := spec_fan (Three.cmU U) hs.eigenvalues_nonneg 1 zero_le_one f (fourthPos hb) hj
  have s := spec_fan U hs.eigenvalues_nonneg 1 zero_le_one
    (by rw [one_smul,e] : S A ^ 4 = (1:ℝ) • spec U x) (fourthPos ha) hj
  rw [u,s,← r]
  simpa only [ky,col_gram hb] using g

theorem norm_of_fourier {p : Cyclic n} (hn : 4 ≤ n) (h : FourierGoal p d)
    {A : Fin n → Mat d K} (ha : ∀ i, 0 ≤ A i) (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) :=
  norm_of_ky hn ha (ky_of_complex (trace_of_fourier hn h) ha) N hN

end
end UI4
