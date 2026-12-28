module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Joined.Recover.PrefixPrice

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 1100000 in
/-- Round a convex combination above a common threshold with only a
lower bound on the coordinates. Upward rounding preserves the sum of
the nonnegative translated coordinates. -/
theorem round_prefix_above {ι κ : Type*} [Nonempty ι] [Fintype κ]
    (f : ι → κ → ℝ) {x : κ → ℝ} (hx : x ∈ convexHull ℝ (Set.range f))
    (A t : ℝ) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hf : ∀ i j, -A ≤ f i j) (hAbove : ∀ j, t ≤ x j)
    (r : ℕ) (hr : Fintype.card κ+1 ≤ r) :
    ∃ rows : Fin r → ι, ∀ j,
      (r : ℝ)*t-(Fintype.card κ+1 : ℕ)*(A+t) ≤ ∑ i, f (rows i) j := by
  classical
  obtain ⟨σ,hσ,z,w,hz,hind,hwpos,hw,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype σ := hσ
  let q := Fintype.card κ+1
  let r₀ := r-q
  have hdim : Fintype.card σ ≤ q := by
    change Fintype.card σ ≤ Fintype.card κ+1
    rw [← Module.finrank_fintype_fun_eq_card (η := κ) ℝ]
    exact hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hz' (i : σ) : ∃ a, f a = z i := hz (Set.mem_range_self i)
  choose u hu using hz'
  let c (i : σ) : ℕ := ⌈(r₀ : ℝ)*w i⌉₊
  have hwc (i : σ) : (r₀ : ℝ)*w i ≤ (c i : ℝ) := Nat.le_ceil _
  have hcw (i : σ) : (c i : ℝ) ≤ (r₀ : ℝ)*w i+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hwpos i).le)).le
  have hsum : (∑ i, (r₀ : ℝ)*w i)=r₀ := by rw [← mul_sum,hw,mul_one]
  have hRq : r₀+q=r := Nat.sub_add_cancel hr
  have hC : ∑ i, c i ≤ r := by
    have h := sum_le_sum (s := (univ : Finset σ)) (fun i _ => hcw i)
    rw [sum_add_distrib,hsum,sum_const,nsmul_eq_mul,card_univ,mul_one] at h
    have h' : ∑ i, c i ≤ r₀+Fintype.card σ := by exact_mod_cast h
    exact h'.trans (hRq ▸ Nat.add_le_add_left hdim r₀)
  let k := r-∑ i,c i
  have hK : (∑ i, c i)+k=r := Nat.add_sub_of_le hC
  let S := (Σ i : σ, Fin (c i)) ⊕ Fin k
  have he : Fintype.card S = r := by
    simpa only [S,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] using hK
  let e : S ≃ Fin r := Fintype.equivFinOfCardEq he
  let u₀ : ι := Classical.choice (inferInstance : Nonempty ι)
  let R : S → ι := Sum.elim (fun i => u i.1) (fun _ => u₀)
  refine ⟨R ∘ e.symm,fun j => ?_⟩
  have hRows : (∑ i, (f ((R ∘ e.symm) i) j+A)) =
      (∑ i : σ, (c i : ℝ)*(z i j+A))+(k : ℝ)*(f u₀ j+A) := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e.symm (fun i => f (R i) j+A),Fintype.sum_sum_type]
    change (∑ a : Σ i : σ, Fin (c i), (f (u a.1) j+A)) + (∑ _ : Fin k, (f u₀ j+A)) = _
    rw [Fintype.sum_sigma' (fun i (_ : Fin (c i)) => f (u i) j+A)]
    simp [hu,nsmul_eq_mul,mul_add]
  have hZ : (∑ i : σ, (w i)*z i j) = x j := by
    have he := congrFun hx j
    rwa [Finset.sum_apply] at he
  have hA' (i : σ) : 0 ≤ z i j+A := by
    rw [← hu i]
    linarith only [hf (u i) j]
  have hs := sum_le_sum (s := (univ : Finset σ)) (fun i _ =>
    mul_le_mul_of_nonneg_right (hwc i) (hA' i))
  have hEq : (∑ i : σ, (r₀ : ℝ)*w i*(z i j+A))=(r₀ : ℝ)*(x j+A) := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    congr 1
    simp_rw [mul_add]
    rw [sum_add_distrib,hZ,← sum_mul,hw,one_mul]
  rw [hEq] at hs
  have hh : (r₀ : ℝ)*(t+A) ≤ ∑ i, (f ((R ∘ e.symm) i) j+A) := by
    rw [hRows]
    have hL := mul_le_mul_of_nonneg_left (add_le_add_right (hAbove j) A) (Nat.cast_nonneg r₀)
    have hP : 0 ≤ (k : ℝ)*(f u₀ j+A) := mul_nonneg (Nat.cast_nonneg k)
      (by linarith only [hf u₀ j])
    linarith only [hs,hP,hL]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  have heq : (r₀ : ℝ)+(q : ℝ)=r := by exact_mod_cast hRq
  change (r : ℝ)*t-(q : ℝ)*(A+t) ≤ _
  have hlin : (r₀ : ℝ)*(t+A)-(r : ℝ)*A=(r : ℝ)*t-(q : ℝ)*(A+t) := by
    nlinarith only [congrArg (fun x : ℝ => x*(t+A)) heq]
  rw [← hlin]
  linarith only [hh]

end Window.Recover
