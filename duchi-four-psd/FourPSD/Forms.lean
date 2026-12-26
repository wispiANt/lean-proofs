module

public import FourPSD.Bounds

@[expose] public section

noncomputable section
namespace Four

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
variable {ι : Type}

def Good (f : ι → ι → ℝ) : Prop :=
  ∃ (V : Type) (_add : AddCommGroup V) (_mod : Module ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : ι → V),
    (∀ x y, B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧ ∀ i j, B (v i) (v j) = f i j

def block (a b c : ι → ι → ℝ) : Sum ι ι → Sum ι ι → ℝ :=
  Sum.elim (fun i => Sum.elim (a i) (b i)) (fun j => Sum.elim (fun i => b i j) (c j))

namespace Good
variable {V : Type} [AddCommGroup V] [Module ℝ V]

private def Bilin (a : V → V → ℝ) : Prop :=
  (∀ x y z, a (x+y) z = a x z + a y z) ∧
  (∀ (r : ℝ) x y, a (r • x) y = r * a x y) ∧
  (∀ x y z, a x (y+z) = a x y + a x z) ∧
  (∀ (r : ℝ) x y, a x (r • y) = r * a x y)

private theorem ofForm (v : ι → V) (a : V → V → ℝ) (ha : Bilin a)
    (hs : ∀ x y, a x y = a y x) (hp : ∀ x, 0 ≤ a x x) :
    Good (fun i j => a (v i) (v j)) :=
  ⟨V, inferInstance, inferInstance, LinearMap.mk₂ ℝ a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2,
    v, hs, hp, fun _ _ => rfl⟩

private theorem ofBlock (v w : ι → V) (a b c : V → V → ℝ)
    (ha : Bilin a) (hb : Bilin b) (hc : Bilin c)
    (sa : ∀ x y, a x y = a y x) (sc : ∀ x y, c x y = c y x)
    (hp : ∀ x y, 0 ≤ a x x + 2 * b x y + c y y) :
    Good (block (fun i j => a (v i) (v j)) (fun i j => b (v i) (w j))
      (fun i j => c (w i) (w j))) := by
  let d := fun x y : V × V => a x.1 y.1 + b x.1 y.2 + b y.1 x.2 + c x.2 y.2
  have hd : Bilin d := by
    unfold Bilin
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
        hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] <;> ring
  let z : Sum ι ι → V × V := Sum.elim (fun i => (v i,0)) (fun j => (0,w j))
  have hd' : Good (fun i j => d (z i) (z j)) := by
    apply ofForm z d hd
    · intro x y
      unfold d
      rw [sa x.1, sc x.2]
      ring
    · intro x
      unfold d
      linarith only [hp x.1 x.2]
  have zeroL {f : V → V → ℝ} (h : Bilin f) (x : V) : f 0 x = 0 := by
    simpa using h.2.1 0 x x
  have zeroR {f : V → V → ℝ} (h : Bilin f) (x : V) : f x 0 = 0 := by
    simpa using h.2.2.2 0 x x
  convert hd' using 1
  funext i j
  cases i <;> cases j <;> simp [block, d, z, zeroL ha, zeroR ha, zeroL hb,
    zeroR hb, zeroL hc, zeroR hc]

variable {f g : ι → ι → ℝ}

theorem add (hf : Good f) (hg : Good g) : Good (fun i j => f i j + g i j) := by
  obtain ⟨U, uadd, umod, A, v, sa, pa, ea⟩ := hf
  obtain ⟨W, wadd, wmod, B, w, sb, pb, eb⟩ := hg
  let a := fun x y : U × W => A x.1 y.1 + B x.2 y.2
  have ha : Bilin a := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp [a] <;> ring
  simp_rw [← ea, ← eb]
  refine ofForm (fun i => (v i,w i)) a ha ?_ (fun x => add_nonneg (pa _) (pb _))
  intro x y
  exact congrArg₂ (· + ·) (sa _ _) (sb _ _)

theorem smul {r : ℝ} (hr : 0 ≤ r) (hf : Good f) : Good (fun i j => r * f i j) := by
  obtain ⟨U, uadd, umod, A, v, sa, pa, ea⟩ := hf
  exact ⟨U, uadd, umod, r • A, v, fun x y => congrArg (r * ·) (sa x y),
    fun x => mul_nonneg hr (pa x), fun i j => congrArg (r * ·) (ea i j)⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T I J' K L' : E →L[ℝ] E}

local macro "formlin" : tactic => `(tactic|
  (refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] <;> ring))

theorem gram (v : ι → E) : Good (fun i j => ⟪v i, v j⟫) :=
  ofForm v (fun x y => ⟪x, y⟫) (by formlin) (fun _ _ => real_inner_comm _ _)
    (fun x => by rw [real_inner_self_eq_norm_sq]; positivity)

private theorem symm (ht : T.IsPositive) (x y : E) : ⟪x, T y⟫ = ⟪y, T x⟫ := by
  rw [← ht.inner_left_eq_inner_right, real_inner_comm]

theorem J (ht : T.IsPositive) (v : ι → E) :
    Good (fun i j => ⟪T (v i), T (T (v j))⟫) :=
  ofForm (fun i => T (v i)) (fun x y => ⟪x, T y⟫) (by formlin) (symm ht)
    ht.inner_nonneg_right

theorem M1 (ht : T.IsPositive) (v : ι → E) :
    Good (block (fun i j => ⟪v i, T (v j)⟫) (fun i j => ⟪T (v i), T (v j)⟫)
      (fun i j => ⟪T (v i), T (T (v j))⟫)) := by
  refine ofBlock v v (fun x y => ⟪x, T y⟫) (fun x y => ⟪T x, T y⟫)
    (fun x y => ⟪T x, T (T y)⟫) (by formlin) (by formlin) (by formlin)
    (symm ht) (fun _ _ => symm ht _ _) ?_
  intro x y
  have h := ht.inner_nonneg_right (x + T y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    ← ht.inner_left_eq_inner_right x (T y), real_inner_comm (T x) (T y)] at h
  linarith only [h]

theorem M2 (_ht : T.IsPositive) (v : ι → E) :
    Good (block (fun i j => ⟪T (v i), T (v j)⟫) (fun i j => ⟪T (v i), T (T (v j))⟫)
      (fun i j => ‖T‖^4 * ⟪v i, v j⟫)) := by
  refine ofBlock v v (fun x y => ⟪T x, T y⟫) (fun x y => ⟪T x, T (T y)⟫)
    (fun x y => ‖T‖^4 * ⟪x, y⟫) (by formlin) (by formlin) (by formlin)
    (fun _ _ => real_inner_comm _ _) (fun _ _ => congrArg (‖T‖^4 * ·) (real_inner_comm _ _)) ?_
  intro x y
  have h : 0 ≤ ⟪T x + T (T y), T x + T (T y)⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (T x) (T (T y)),
    real_inner_self_eq_norm_sq (T (T y))] at h
  have hy := (T.le_opNorm (T y)).trans (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq y]
  linarith only [h, pow_le_pow_left₀ (norm_nonneg _) hy 2]

private theorem scalar {u v w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v^2 ≤ u*w) :
    0 ≤ u + 2*v + w := by
  have h : (-2*v)^2 ≤ (u+w)^2 := by nlinarith only [hv, sq_nonneg (u-w)]
  have h' := le_of_sq_le_sq h (add_nonneg hu hw)
  linarith only [h']

theorem R {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b^2 ≤ a*c) (v : ι → E) :
    Good (block (fun i j => a * ⟪v i, v j⟫) (fun i j => b * ⟪v i, v j⟫)
      (fun i j => c * ⟪v i, v j⟫)) := by
  refine ofBlock v v (fun x y => a * ⟪x, y⟫) (fun x y => b * ⟪x, y⟫)
    (fun x y => c * ⟪x, y⟫) (by formlin) (by formlin) (by formlin)
    (fun _ _ => congrArg (a * ·) (real_inner_comm _ _))
    (fun _ _ => congrArg (c * ·) (real_inner_comm _ _)) ?_
  intro x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  apply scalar (by positivity) (by positivity)
  rw [mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs] at h
  calc
    _ ≤ (a*c) * (‖x‖ * ‖y‖)^2 := mul_le_mul hb h (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem N (hI : I.IsPositive) (hJ : J'.IsPositive) (_hK : K.IsPositive) (_hL : L'.IsPositive)
    (v w : ι → E) :
    Good (block (fun i j => ‖I * J' * K * L'‖ * ⟪v i, v j⟫)
      (fun i j => ⟪J' (I (v i)), K (L' (w j))⟫)
      (fun i j => ‖I * J' * K * L'‖ * ⟪w i, w j⟫)) := by
  let U := I * J' * K * L'
  refine ofBlock v w (fun x y => ‖U‖ * ⟪x, y⟫) (fun x y => ⟪J' (I x), K (L' y)⟫)
    (fun x y => ‖U‖ * ⟪x, y⟫) (by formlin) (by formlin) (by formlin)
    (fun _ _ => congrArg (‖U‖ * ·) (real_inner_comm _ _))
    (fun _ _ => congrArg (‖U‖ * ·) (real_inner_comm _ _)) ?_
  intro x y
  rw [hJ.inner_left_eq_inner_right, hI.inner_left_eq_inner_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  apply scalar (by positivity) (by positivity)
  have h := (abs_real_inner_le_norm x (U y)).trans
    (mul_le_mul_of_nonneg_left (U.le_opNorm y) (norm_nonneg _))
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  exact h'.trans_eq (by ring)

theorem pal (hI : I.IsPositive) (hJ : J'.IsPositive) (v : ι → E) :
    Good (fun i j => ‖I * J' * J' * I‖ * ⟪v i, v j⟫ - ⟪J' (I (v i)), J' (I (v j))⟫) := by
  let U := I * J' * J' * I
  refine ofForm v (fun x y => ‖U‖ * ⟪x, y⟫ - ⟪J' (I x), J' (I y)⟫) (by formlin) ?_ ?_
  · intro x y
    rw [real_inner_comm x y, real_inner_comm (J' (I x)) (J' (I y))]
  · intro x
    rw [sub_nonneg, hJ.inner_left_eq_inner_right, hI.inner_left_eq_inner_right,
      real_inner_self_eq_norm_sq]
    exact ((real_inner_le_norm x (U x)).trans
      (mul_le_mul_of_nonneg_left (U.le_opNorm x) (norm_nonneg _))).trans_eq (by ring)

theorem L [FiniteDimensional ℝ E] (ht : T.IsPositive) (hn : ‖T‖ ≤ 4) (v : ι → E) :
    Good (fun i j => 4 * ⟪v i, T (v j)⟫ - ⟪T (v i), T (v j)⟫) := by
  refine ofForm v (fun x y => 4 * ⟪x,T y⟫ - ⟪T x,T y⟫) (by formlin) ?_ ?_
  · intro x y
    rw [symm ht x y, real_inner_comm (T x) (T y)]
  · intro x
    rw [sub_nonneg]
    obtain ⟨S, rfl⟩ := gramFactor ht
    change ⟪star S (S x), star S (S x)⟫ ≤ 4 * ⟪x, star S (S x)⟫
    rw [star_eq_adjoint, adjoint_inner_right S x (S x), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    rw [star_eq_adjoint, mul_def, norm_adjoint_comp_self] at hn
    have h := pow_le_pow_left₀ (norm_nonneg _) ((adjoint S).le_opNorm (S x)) 2
    rw [mul_pow, LinearIsometryEquiv.norm_map, sq ‖S‖] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

end Good
end Four
