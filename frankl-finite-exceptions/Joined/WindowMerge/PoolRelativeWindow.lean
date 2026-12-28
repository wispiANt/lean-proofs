module

public import Joined.WindowMerge.PoolPolynomial
public import Joined.WindowMerge.RelativeWindow

@[expose] public section

open Filter Topology
namespace WindowMerge
noncomputable section

set_option maxHeartbeats 600000 in
theorem reset_pool_relative_window (A R γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (q : ℕ) (hq : 0 < q) :
    let C := 3+|A|+1/γ+2*(q:ℝ)+(2:ℝ)^(2*(2*q))
    let D (i : ℕ) := 8*(i.factorial:ℝ)*Real.exp (7+4*(i:ℝ)^2)*(880000:ℝ)^i
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {M K : ℕ} {I O : Type*}
      [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
      [Nonempty (PoolPositions K I O ≃ Fin M)]
      (v : Fin M → ℝ) (l s a d : ℝ),
      l = γ*a*d → 1 ≤ a → a ≤ A → |s| ≤ R*Real.sqrt (Real.log (1/τ)) →
      1 < M → 0 < d → ⌊l+l⌋₊ ≤ K →
      0 < K+Fintype.card I → K+Fintype.card I < M →
      ⌊l+l⌋₊ ≤ M-(K+Fintype.card I) →
      ((K+Fintype.card I : ℕ) : ℝ) = a*d →
      (∑ i, v i) = 0 → d*(∑ i, (v i)^2) = (M:ℝ)-1 →
      (∀ i, |v i| ≤ τ) → 5*((K+Fintype.card I:ℕ):ℝ) ≤ 3*M →
    let k := K+Fintype.card I
    let σ := (k:ℝ)*(M-k)/(M*d)
    let c := -s*d/l
    let P := PoolPositions K I O ≃ Fin M
    let w : ℝ := 1/Fintype.card P
    let f (n : Fin (⌊l+l⌋₊+1)) (p : P) :=
      ∏ i ∈ Finset.range n.val, (1+c*poolSlot v i p)
    let mass (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w else 0
    let num (n : Fin (⌊l+l⌋₊+1)) (U : Finset (Fin M)) :=
      ∑ p : P, if referencePool p = U then w*f n p else 0
    let proxy (U : Finset (Fin M)) := Real.exp (-(s*(∑ i ∈ U, v i)+s^2/2)/σ)
    let F (U : Finset (Fin M)) := ((∑ n, resetCountMass l n*num n U)/mass U)/proxy U
    (∑ U, mass U*|F U-1|^q) ≤ D q*((C*(1+|s|))^14*τ)^q ∧
    (∑ U, mass U*(if F U < 1/2 ∨ 2 < F U then 1 else 0)) ≤ D (2*q)*4^q*τ^q := by
  intro C D
  filter_upwards [relative_window_small C R,eventually_mem_nhdsWithin] with τ ht hτ
  intro M K I O _ _ _ _ _ v l s a d hl ha hA hs hM hd hK hk₀ hk hj he hz hnorm hv hr
  intro k σ c P w f mass num proxy F
  let B := C*(1+|s|)
  have hτ₀ : 0 < τ := hτ
  have ha₀ : 0 < a := by linarith only [ha]
  have hl₀ : 0 < l := by rw [hl]; positivity
  have hp₀ : (0:ℝ) ≤ 2^(2*(2*q)) := by positivity
  have hγ₀ : 0 < 1/γ := by positivity
  have hC : 3 ≤ C := by unfold C; linarith only [hp₀,hγ₀,abs_nonneg A,Nat.cast_nonneg (α := ℝ) q]
  have hCB : C ≤ B := le_mul_of_one_le_right (by linarith only [hC]) (by linarith only [abs_nonneg s])
  have hB := hC.trans hCB
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have haB : a ≤ B := by
    apply le_trans _ hCB
    unfold C
    linarith only [hA,hp₀,hγ₀,le_abs_self A,Nat.cast_nonneg (α := ℝ) q]
  have hsB : |s| ≤ B := by
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [hC] : 1 ≤ C))
  have hlB : d ≤ B*l := by
    have hinv : 1/γ ≤ B := by
      apply le_trans _ hCB
      unfold C
      linarith only [hp₀,hγ₀,abs_nonneg A,Nat.cast_nonneg (α := ℝ) q]
    rw [hl]
    have h₁ := (div_le_iff₀ hγ).mp hinv
    rw [← mul_assoc,← mul_assoc]
    exact le_mul_of_one_le_left hd.le (one_le_mul_of_one_le_of_one_le h₁ ha)
  have hla : l ≤ a*d := by
    rw [hl,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hγ'
  have hsmall : 100000000*B^28*τ ≤ 1 := ht s hs
  have hsm : 100000000*B^20*τ ≤ 1 := by
    refine le_trans ?_ hsmall
    gcongr; norm_num
  have hm (i : ℕ) (hi : 0 < i) (hi' : i ≤ 2*q) :
      (∑ U, mass U*|F U-1|^i) ≤ D i*(B^14*τ)^i := by
    have hiB : (i:ℝ) ≤ B := by
      have hi'' : (i:ℝ) ≤ 2*q := by exact_mod_cast hi'
      apply le_trans _ hCB
      unfold C
      linarith only [hi'',hp₀,hγ₀,abs_nonneg A]
    have hpB : (2:ℝ)^(2*i) ≤ B := by
      refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.mul_le_mul_left 2 hi')).trans (le_trans ?_ hCB)
      unfold C
      linarith only [hp₀,hγ₀,abs_nonneg A,Nat.cast_nonneg (α := ℝ) q]
    have hh := reset_pool_polynomial_error (K := K) (I := I) (O := O) v l s a d τ B i hi hl₀
      hM hd hK hk₀ hk hj he hz hnorm hτ₀.le hv hr hB haB hsB hiB hpB ha hlB hla hsm
    exact hh.trans_eq (by unfold D; rw [mul_assoc 880000,mul_pow,← mul_assoc])
  refine ⟨hm q hq (by omega),relative_window_tail mass F ?_ (D (2*q)) B τ q hτ₀.le
    (by unfold D; positivity) ?_ (hm (2*q) (by omega) le_rfl)⟩
  · intro U
    exact Finset.sum_nonneg fun p _ => by split <;> positivity
  · rw [mul_assoc] at hsmall
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ B^28*τ) (by norm_num : (1:ℝ) ≤ 100000000)).trans hsmall
end
end WindowMerge
