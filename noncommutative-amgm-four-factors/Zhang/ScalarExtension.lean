module

public import Zhang.Sharp

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] (K : Type*) [RCLike K]

/-- The same two real models attain the endpoints over either scalar field. -/
def extend : Mat n ℝ →ₐ[ℝ] Mat n K := (Algebra.ofId ℝ K).mapMatrix

lemma extend_pos {M : Mat n ℝ} (h : 0 ≤ M) : 0 ≤ extend K M := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  have e : extend K (star X) = (extend K X)ᴴ := by
    ext i j
    change (algebraMap ℝ K) (star (X j i)) = star ((algebraMap ℝ K) (X j i))
    simp
  rw [map_mul,e]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

lemma extend_data {P E Q F : Mat n ℝ} (d : Data P E Q F) :
    Data (extend K P) (extend K E) (extend K Q) (extend K F) := by
  refine ⟨extend_pos K d.pp,extend_pos K d.qq,?_,?_,?_,?_,?_⟩
  · rw [← map_add]; exact extend_pos K d.pe
  · rw [← map_sub]; exact extend_pos K d.me
  · rw [← map_add]; exact extend_pos K d.qf
  · rw [← map_sub]; exact extend_pos K d.mf
  · simpa only [map_sub,map_one] using extend_pos K d.slack

lemma extend_eig {M : Mat n ℝ} {v : n → ℝ} {t : ℝ} (hv : v ≠ 0) (e : M *ᵥ v = t • v) :
    t ∈ spectrum ℝ (extend K M) := by
  let f := algebraMap ℝ K
  rw [mem_iff]
  refine ⟨f ∘ v,fun h => hv ?_,?_⟩
  · funext i
    exact (algebraMap ℝ K).injective ((congrFun h i).trans (map_zero f).symm)
  · funext i
    change (M.map f *ᵥ (f ∘ v)) i = t • f (v i)
    rw [← RingHom.map_mulVec,e,Pi.smul_apply,smul_eq_mul,map_mul,Algebra.smul_def]

theorem lower_model_over {r : ℝ} (hr : Root r) :
    ∃ P E Q F : Mat (Fin 3) K, Data P E Q F ∧ P+Q = 1 ∧ ‖word P E Q F‖ = f r := by
  obtain ⟨P,E,Q,F,d,s,h⟩ := negative_model hr
  have a := extend_data K d
  refine ⟨_,_,_,_,a,by rw [← map_add,s,map_one],(a.norm_eq hr).mpr ?_⟩
  simp_rw [← neg_smul]
  rw [← mem_iff]
  simpa only [word,map_mul,map_sub] using extend_eig K
    (show (![1,0,0] : Fin 3 → ℝ) ≠ 0 by simp) (t := -f r) (M := word P E Q F)
    (by rw [neg_smul]; exact h)

theorem upper_model_over :
    ∃ P E Q F : Mat (Fin 4) K, Data P E Q F ∧ c ∈ spectrum ℝ (word P E Q F) ∧
      (1:ℝ) ∈ spectrum ℝ (P+Q) := by
  obtain ⟨P,E,Q,F,d,h,s⟩ := positive_model
  refine ⟨_,_,_,_,extend_data K d,?_,?_⟩
  · simpa only [word,map_mul,map_sub] using extend_eig K
      (show (![1,0,0,0] : Fin 4 → ℝ) ≠ 0 by simp) h
  · rw [← map_add]
    exact extend_eig K (show (![0,1,0,0] : Fin 4 → ℝ) ≠ 0 by simp) (by rw [one_smul,s])
