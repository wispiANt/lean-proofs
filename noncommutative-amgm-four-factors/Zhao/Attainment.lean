module

public import Zhao.Model

@[expose] public section

/-! Isometric embedding and padding of the extremal model. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

lemma embed (h : m ≤ d) : Nonempty (V K m →ₗᵢ[K] V K d) := by
  let a := basis K d ∘ Fin.castLE h
  have ho : Orthonormal K a := (basis K d).orthonormal.comp _ (Fin.castLE_injective h)
  refine ⟨{ (synth a).toLinearMap with norm_map' := fun x => ?_ }⟩
  change ‖synth a x‖ = ‖x‖
  have he : ⟪synth a x, synth a x⟫_K = ⟪x,x⟫_K := by
    conv_rhs => rw [← (basis K m).sum_repr' x]
    simp only [synth, _root_.sum_apply, rankOne_apply, ho.inner_sum,
      (basis K m).orthonormal.inner_sum]
  have hh := congrArg re he
  simp only [inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (synth a x), norm_nonneg x]

lemma adj_isometry (T : V K m →ₗᵢ[K] V K d) (x : V K d) :
    ‖adjoint T.toContinuousLinearMap x‖ ≤ ‖x‖ := by
  have h := T.toContinuousLinearMap.opNorm_le_bound (M := 1) zero_le_one
    (fun y => by change ‖T y‖ ≤ _; rw [T.norm_map, one_mul])
  have h' := (adjoint T.toContinuousLinearMap).le_opNorm x
  rw [LinearIsometryEquiv.norm_map] at h'
  simpa using h'.trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

/-- Pad the square model by zero operators and embed its range. -/
lemma padded (hm : 1 ≤ m) (hn : m ≤ n) (hd : m ≤ d) :
    ∃ (A : Fin n → Op K d) (v : V K d), Data A ∧ ‖v‖ = 1 ∧ loss A v = endpoint m := by
  obtain ⟨T⟩ := embed (K := K) hd
  let b := u K m (1/2)
  let B := model K m (1/2)
  let w := flat K m
  let v := T w
  let C := fun i => proj (T (b i))
  let A := Function.extend (Fin.castLE hn) C (fun _ => (0 : Op K d))
  have zero (i) (hi : i ∉ Set.range (Fin.castLE hn)) : A i = 0 :=
    Function.extend_apply' _ _ _ hi
  have atCast (j) : A (Fin.castLE hn j) = C j := (Fin.castLE_injective hn).extend_apply _ _ _
  have act (j) : A (Fin.castLE hn j) v = T (B j w) := by
    simp only [atCast, C, proj, v, B, model, rankOne_apply, T.inner_map_map, map_smul, b]
  have hdata : Data B := model_data hm (by norm_num) (by norm_num)
  refine ⟨A,v,⟨?_,?_⟩, by rw [show v = T w from rfl, T.norm_map]; exact flat_unit hm, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range (Fin.castLE hn)
    · obtain ⟨j,rfl⟩ := hi
      rw [atCast]
      exact isPositive_rankOne_self _
    · rw [zero _ hi]
      exact isPositive_zero
  · intro x
    let y := adjoint T.toContinuousLinearMap x
    have e : ∑ j, re ⟪y,B j y⟫_K = ∑ i, re ⟪x,A i x⟫_K := by
      apply Fintype.sum_of_injective _ (Fin.castLE_injective hn)
      · intro i hi; simp [zero _ hi]
      · intro j
        rw [atCast, show C j = proj (T (b j)) from rfl, form,
          show B j = proj (b j) from rfl, form, show y = adjoint T.toContinuousLinearMap x from rfl,
          adjoint_inner_right]
        rfl
    rw [← e]
    exact (hdata.total y).trans (pow_le_pow_left₀ (norm_nonneg _) (adj_isometry T x) 2)
  · have e1 : ∑ j, ‖B j w‖^2 = ∑ i, ‖A i v‖^2 := by
      apply Fintype.sum_of_injective _ (Fin.castLE_injective hn)
      · intro i hi; simp [zero _ hi]
      · intro j; rw [act, T.norm_map]
    have e2 : ∑ j, T (B j w) = ∑ i, A i v := by
      apply Fintype.sum_of_injective _ (Fin.castLE_injective hn)
      · intro i hi; simp [zero _ hi]
      · intro j; rw [act]
    rw [loss, ← e1, ← e2, ← map_sum, T.norm_map]
    change loss (model K m (1/2)) (flat K m) = _
    rw [model_loss hm (by norm_num)]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    unfold endpoint
    field_simp
    ring

theorem attainment (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (A : Fin n → Op K d) (v : V K d), Data A ∧ ‖v‖ = 1 ∧
      loss A v = endpoint (min n d) :=
  padded (by omega) (min_le_left _ _) (min_le_right _ _)

end Zhao
