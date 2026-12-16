module

public import FT.Basic

@[expose] public section

/-! The uniform probability inner product and the filtration by containment degree. -/
noncomputable section
open Module Finset
open scoped Classical

namespace FT

section
variable {α : Type} [Fintype α] (f g h : α → ℝ) (c : ℝ)

theorem ip_comm : ip f g = ip g f := by simp only [ip, mul_comm]

theorem ip_add_left : ip (f + g) h = ip f h + ip g h := by
  simp [ip, avg, add_mul, sum_add_distrib, add_div]

theorem ip_add_right : ip f (g + h) = ip f g + ip f h := by
  rw [ip_comm, ip_add_left, ip_comm g, ip_comm h]

theorem ip_sub_left : ip (f - g) h = ip f h - ip g h := by
  simp [ip, avg, sub_mul, sum_sub_distrib, sub_div]

theorem ip_sub_right : ip f (g - h) = ip f g - ip f h := by
  rw [ip_comm, ip_sub_left, ip_comm g, ip_comm h]

theorem ip_smul_left : ip (c • f) g = c * ip f g := by
  simp [ip, avg, mul_assoc, mul_sum, ← mul_div_assoc]

theorem ip_smul_right : ip f (c • g) = c * ip f g := by
  rw [ip_comm, ip_smul_left, ip_comm]

@[simp] theorem ip_one_right : ip f 1 = avg f := by simp [ip]

@[simp] theorem ip_one_left : ip 1 f = avg f := by simp [ip]

theorem ip_self_nonneg : 0 ≤ ip f f :=
  div_nonneg (sum_nonneg fun x _ => mul_self_nonneg (f x)) (Nat.cast_nonneg _)

@[simp] theorem ip_self_eq_zero : ip f f = 0 ↔ f = 0 := by
  constructor
  · intro he
    ext i
    let : Nonempty α := ⟨i⟩
    have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
    have hs : ∑ x, f x * f x = 0 := (div_eq_zero_iff.mp he).resolve_right hc
    have hi := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (f x))).mp hs i (mem_univ i)
    simpa using hi
  · rintro rfl
    simp [ip, avg]

theorem ip_cs : ip f g ^ 2 ≤ ip f f * ip g g := by
  unfold ip avg
  rw [div_pow, div_mul_div_comm, sq (Fintype.card α : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ f g

/-- Orthogonal splitting by the restriction of the Gram form to a subspace. -/
theorem ip_split (M : Submodule ℝ (α → ℝ)) :
    ∃ p h, f = p + h ∧ p ∈ M ∧ ∀ g ∈ M, ip h g = 0 := by
  let form : (α → ℝ) →ₗ[ℝ] Module.Dual ℝ M :=
    { toFun := fun u =>
        { toFun := fun v => ip u v.val
          map_add' := fun _ _ => ip_add_right _ _ _
          map_smul' := fun _ _ => ip_smul_right _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => ip_add_left _ _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => ip_smul_left _ _ _ }
  have inj : Function.Injective (form.comp M.subtype) := by
    intro u v he
    have h : ip (u.val - v.val) (u.val - v.val) = 0 := by
      rw [ip_sub_left]
      exact sub_eq_zero.mpr (LinearMap.congr_fun he (u - v))
    exact Subtype.ext (sub_eq_zero.mp ((ip_self_eq_zero _).mp h))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℝ M = finrank ℝ (Module.Dual ℝ M) from Subspace.dual_finrank_eq.symm)).mp inj
  obtain ⟨p, hp⟩ := sur (form f)
  refine ⟨p.val, f - p.val, ?_, p.property, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · intro g hg
    rw [ip_sub_left]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hp.symm ⟨g,hg⟩)

end

variable (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

def odds (a : ℕ) : ℝ :=
  qnum (Fintype.card K) a /
    (qnum (Fintype.card K) (finrank K V) - qnum (Fintype.card K) a)

def inc {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (k : ℕ) (S : Submodule K V) (A : Gr K V k) : ℝ := if S ≤ A.val then 1 else 0

def layer (a j : ℕ) : Submodule ℝ (Gr K V a → ℝ) :=
  Submodule.span ℝ {f | ∃ S : Submodule K V, finrank K S ≤ j ∧ f = inc a S}

abbrev points (a : ℕ) := layer K V a 1

variable {K V} {a b i j : ℕ}

def high (f : Gr K V a → ℝ) : Prop := ∀ g ∈ points K V a, ip f g = 0

theorem point_split (f : Gr K V a → ℝ) :
    ∃ p h, f = p + h ∧ p ∈ points K V a ∧ high h :=
  ip_split f _

omit [Fintype K] [FiniteDimensional K V] in
theorem inc_mem_layer (a : ℕ) {S : Submodule K V} (hs : finrank K S ≤ j) :
    inc a S ∈ layer K V a j :=
  Submodule.subset_span ⟨S, hs, rfl⟩

omit [Fintype K] [FiniteDimensional K V] in
theorem layer_mono (hij : i ≤ j) : layer K V a i ≤ layer K V a j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S,hS,rfl⟩
  exact inc_mem_layer _ (hS.trans hij)

omit [Fintype K] [FiniteDimensional K V] in
@[simp] theorem inc_bot (a : ℕ) : inc a (⊥ : Submodule K V) = 1 := by
  ext
  simp [inc]

omit [Fintype K] [FiniteDimensional K V] in
theorem one_mem_layer : (1 : Gr K V a → ℝ) ∈ layer K V a j := by
  rw [← inc_bot]
  exact inc_mem_layer _ (by simp)

theorem high_avg_eq_zero {f : Gr K V a → ℝ} (hf : high f) : avg f = 0 := by
  rw [← ip_one_right]
  exact hf _ one_mem_layer

theorem layer_full (f : Gr K V a → ℝ) : f ∈ layer K V a a := by
  have hf : f = ∑ A : Gr K V a, f A • inc a A.val := by
    ext B
    have he : ∀ A : Gr K V a, A.val ≤ B.val ↔ A = B := by
      intro A
      refine ⟨fun h => Subtype.ext (Submodule.eq_of_le_of_finrank_eq h ?_), by rintro rfl; exact le_rfl⟩
      rw [A.property, B.property]
    simp [Finset.sum_apply, inc, he]
  rw [hf]
  exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (inc_mem_layer _ A.property.le)

end FT
