module

public import Badea.Pair

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Ring.Commute

@[expose] public section

/-!
Real commutant and complexification arguments for Badea's Remark 4.4.
The pair (x,y) with T y = C x encodes a point on the graph of the
unbounded complex structure. We need no topology on its domain.
-/

open Filter Topology

namespace Badea

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {T C S B : H →L[ℝ] H}

/-- Transitivity makes every nonzero commutant element injective. -/
theorem commutant_injective
    (htrans : ∀ W : Submodule ℝ H, IsClosed (W : Set H) →
      (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hc : Commute B T) (hne : B ≠ 0) : Function.Injective B := by
  have hinv : ∀ x ∈ LinearMap.ker B.toLinearMap, T x ∈ LinearMap.ker B.toLinearMap := by
    intro x hx
    change B x = 0 at hx
    change (B * T) x = 0
    rw [hc.eq, mul_apply_eq_comp, hx, map_zero]
  rcases htrans _ B.isClosed_ker hinv with hk | hk
  · exact LinearMap.ker_eq_bot.mp hk
  · exfalso
    apply hne
    ext x
    change x ∈ LinearMap.ker B.toLinearMap
    rw [hk]
    exact Submodule.mem_top

/-- A strong limit of real monomials commutes with the whole commutant. -/
theorem commute_strong_monomial {a : ℕ → ℝ} {k : ℕ → ℕ}
    (hlim : ∀ x, Tendsto (fun n : ℕ => a n • (T ^ k n) x) atTop (𝓝 (B x)))
    (hc : Commute S T) : Commute S B := by
  show S * B = B * S
  ext x
  have h := (S.continuous.tendsto (B x)).comp (hlim x)
  apply tendsto_nhds_unique h
  refine (hlim (S x)).congr' (Eventually.of_forall fun n => ?_)
  change a n • (T ^ k n) (S x) = S (a n • (T ^ k n) x)
  rw [map_smul]
  exact congrArg (fun F : H →L[ℝ] H => a n • F x) (hc.pow_right (k n)).eq.symm

/-- The real monomial approximation is essential here. No commutation
of S with C is assumed. -/
theorem no_commuting_structure {a : ℕ → ℝ} {k : ℕ → ℕ}
    (htrans : ∀ W : Submodule ℝ H, IsClosed (W : Set H) →
      (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hinj : Function.Injective T) (hTC : Commute T C) (hC : C * C = -(T * T))
    (hlim : ∀ x, Tendsto (fun n : ℕ => a n • (T ^ k n) x) atTop (𝓝 ((T * C) x)))
    (hJ : ∀ K : ℝ, ∃ x y : H, K * ‖x‖ < ‖y‖ ∧ T y = C x) :
    ¬ ∃ S : H →L[ℝ] H, Commute S T ∧ S ^ 2 = -1 := by
  rintro ⟨S, hST, hS⟩
  rw [pow_two] at hS
  let B := T * C
  let A := T * T * S
  have hBT : Commute B T := (Commute.refl T).mul_left hTC.symm
  have hAT : Commute A T := ((Commute.refl T).mul_left (Commute.refl T)).mul_left hST
  have hAB : Commute A B :=
    (hBT.symm.mul_left hBT.symm).mul_left (commute_strong_monomial hlim hST)
  have hsq : A * A = B * B := by
    dsimp [A, B]
    rw [(hST.mul_right hST).mul_mul_mul_comm, hTC.symm.mul_mul_mul_comm, hS, hC]
    simp only [mul_neg, mul_one, mul_assoc]
  have hf : (A - B) * (A + B) = 0 := by
    rw [sub_mul, mul_add, mul_add, hsq, hAB.eq]
    abel
  obtain ⟨x, y, hxy, hy⟩ := hJ ‖S‖
  have hnorm : ‖S x‖ = ‖y‖ := by
    by_cases hn : A - B = 0
    · have he : S x = y := by
        apply hinj
        apply hinj
        rw [hy]
        exact congrArg (fun F : H →L[ℝ] H => F x) (sub_eq_zero.mp hn)
      rw [he]
    have hi := commutant_injective htrans (hAT.sub_left hBT) hn
    have he : (A + B) x = 0 := by
      apply hi
      rw [map_zero]
      change ((A - B) * (A + B)) x = 0
      rw [hf]
      rfl
    change A x + B x = 0 at he
    have hneg : S x = -y := by
      apply hinj
      apply hinj
      rw [map_neg, map_neg, hy]
      exact eq_neg_of_add_eq_zero_left he
    rw [hneg, norm_neg]
  rw [← hnorm] at hxy
  exact (not_lt_of_ge (S.le_opNorm x)) hxy

/-- In real and imaginary coordinates the usual complexification carries
the product topology. The third conjunct gives closure under every complex
scalar a + ib. The last conjunct gives invariance under the complexification
of T. -/
theorem complexification_invariant
    (hinj : Function.Injective T) (hTC : Commute T C) (hC : C * C = -(T * T))
    (hJ : ∀ K : ℝ, ∃ x y : H, K * ‖x‖ < ‖y‖ ∧ T y = C x) :
    ∃ W : Submodule ℝ (H × H), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (∀ a b : ℝ, ∀ x y : H, (x,y) ∈ W →
        (a • x - b • y, b • x + a • y) ∈ W) ∧
      IsClosed (W : Set (H × H)) ∧
      (∀ x y : H, (x,y) ∈ W → (T x, T y) ∈ W) := by
  have hcomm (x : H) : T (C x) = C (T x) :=
    congrArg (fun F : H →L[ℝ] H => F x) hTC.eq
  let W : Submodule ℝ (H × H) :=
    { carrier := {z | C z.1 = T z.2 ∧ C z.2 = -T z.1}
      zero_mem' := by simp
      add_mem' := by
        rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy⟩ ⟨hu,hv⟩
        change C x = T y at hx
        change C y = -T x at hy
        change C u = T v at hu
        change C v = -T u at hv
        change C (x + u) = T (y + v) ∧ C (y + v) = -T (x + u)
        simp [hx, hy, hu, hv, add_comm]
      smul_mem' := by
        rintro a ⟨x,y⟩ ⟨hx,hy⟩
        change C x = T y at hx
        change C y = -T x at hy
        change C (a • x) = T (a • y) ∧ C (a • y) = -T (a • x)
        simp [hx, hy] }
  obtain ⟨x,y,hpos,hy⟩ := hJ 0
  rw [zero_mul] at hpos
  have hne := norm_pos_iff.mp hpos
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · have hxy : (x,y) ∈ W := by
      refine ⟨hy.symm, hinj ?_⟩
      change T (C y) = T (-T x)
      rw [hcomm, hy, map_neg]
      exact congrArg (fun F : H →L[ℝ] H => F x) hC
    intro hw
    rw [hw, Submodule.mem_bot] at hxy
    exact hne (congrArg Prod.snd hxy)
  · intro hw
    have hz : (0,y) ∈ W := by rw [hw]; exact Submodule.mem_top
    have he : C 0 = T y := hz.1
    rw [map_zero] at he
    exact hne (hinj (he.symm.trans (map_zero T).symm))
  · rintro a b u v huv
    have hrot : (-v,u) ∈ W := by
      obtain ⟨hu,hv⟩ := huv
      change C u = T v at hu
      change C v = -T u at hv
      change C (-v) = T u ∧ C u = -T (-v)
      simp [hu, hv]
    rw [add_comm (b • u), sub_eq_add_neg, ← smul_neg]
    exact W.add_mem (W.smul_mem a huv) (W.smul_mem b hrot)
  · exact (isClosed_eq (C.continuous.comp continuous_fst)
        (T.continuous.comp continuous_snd)).inter
      (isClosed_eq (C.continuous.comp continuous_snd)
        (T.continuous.comp continuous_fst).neg)
  · rintro u v ⟨hu,hv⟩
    change C u = T v at hu
    change C v = -T u at hv
    change C (T u) = T (T v) ∧ C (T v) = -T (T u)
    rw [← hcomm, ← hcomm v, hu, hv, map_neg]
    exact ⟨rfl, rfl⟩

open scoped InnerProductSpace

/-- Separation by the real span of the degree-at-least-two tests gives
both injectivity and transitivity. The second family represents the
imaginary coefficients using B = CT. -/
theorem separation_transitive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {T C : E →L[ℝ] E} {a : ℕ → ℝ} {k : ℕ → ℕ}
    (hlim : ∀ x, Tendsto (fun n : ℕ => a n • (T ^ k n) x) atTop (𝓝 ((C * T) x)))
    (hsep : ∀ x y : E, x ≠ 0 → y ≠ 0 →
      ∃ z ∈ Submodule.span ℝ
        (Set.range (fun j : ℕ => (T ^ j) (T (T x))) ∪
         Set.range (fun j : ℕ => (T ^ j) (C (T x)))), 0 < ⟪z, y⟫_ℝ) :
    Function.Injective T ∧
      ∀ W : Submodule ℝ E, IsClosed (W : Set E) →
        (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    by_contra hne
    obtain ⟨z, hz, hpos⟩ := hsep x x hne hne
    have hz0 : z ∈ (⊥ : Submodule ℝ E) := by
      refine Submodule.span_le.mpr ?_ hz
      rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩) <;> simp [hx]
    change z = 0 at hz0
    rw [hz0, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  intro W hclosed hinv
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  have hpow (x : E) (hx : x ∈ W) (j : ℕ) : (T ^ j) x ∈ W := by
    induction j with
    | zero => rw [pow_zero]; exact hx
    | succ j ih => rw [pow_succ']; exact hinv _ ih
  let _ : CompleteSpace W := hclosed.completeSpace_coe
  by_contra htop
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp htop)
  have hb : C (T x) ∈ W :=
    hclosed.mem_of_tendsto (hlim x) (Eventually.of_forall fun n => W.smul_mem _ (hpow x hx (k n)))
  obtain ⟨z,hz,hpos⟩ := hsep x y hx0 hy0
  have hzw : z ∈ W := by
    refine Submodule.span_le.mpr ?_ hz
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact hpow _ (hinv _ (hinv _ hx)) j
    · exact hpow _ hb j
  exact (ne_of_gt hpos) (Submodule.inner_right_of_mem_orthogonal hzw hy)

/-- The complexified operator and its nontrivial closed complex invariant
subspace. We use the product topology, equivalent to the Hilbert sum topology. -/
theorem complex_invariant_submodule
    (hinj : Function.Injective T) (hTC : Commute T C) (hC : C * C = -(T * T))
    (hJ : ∀ K : ℝ, ∃ x y : H, K * ‖x‖ < ‖y‖ ∧ T y = C x) :
    letI := pairModule H
    ∃ U : H × H →L[ℂ] H × H, (∀ x y, U (x,y) = (T x,T y)) ∧
      ∃ W : Submodule ℂ (H × H), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsClosed (W : Set (H × H)) ∧
        ∀ z ∈ W, U z ∈ W := by
  let _ := pairModule H
  obtain ⟨W,hbot,htop,hsc,hcl,hinv⟩ := complexification_invariant hinj hTC hC hJ
  let U : H × H →L[ℂ] H × H :=
    { toFun := fun z => (T z.1, T z.2)
      map_add' := by intros; simp
      map_smul' := by
        rintro c ⟨x,y⟩
        change (T (c.re • x - c.im • y), T (c.im • x + c.re • y)) =
          (c.re • T x - c.im • T y, c.im • T x + c.re • T y)
        simp
      cont := (T.continuous.comp continuous_fst).prodMk (T.continuous.comp continuous_snd) }
  let V : Submodule ℂ (H × H) :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      smul_mem' := fun c z hz => hsc c.re c.im z.1 z.2 hz }
  refine ⟨U, fun _ _ => rfl, V, ?_, ?_, hcl, fun z hz => hinv z.1 z.2 hz⟩
  · intro hv
    apply hbot
    exact SetLike.ext fun z => show z ∈ V ↔ z ∈ (⊥ : Submodule ℂ (H × H)) by rw [hv]
  · intro hv
    apply htop
    exact SetLike.ext fun z => show z ∈ V ↔ z ∈ (⊤ : Submodule ℂ (H × H)) by rw [hv]

end Badea
