module
public import PSizeLocal

@[expose] public section

/-! Conditional probability of a mixed local test, using disjoint coordinate blocks. -/
namespace PSize
open KS KSWarning KSExposure KSRandom Finset KSLocal KSScalar KSApprox Topology Filter ULocal
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V] {K d : ℕ} {p c ε δ : ℝ}
local notation "Graph" => Finset (V × V)

theorem joint (p : ℝ) (A B : Graph) :
    avg p (fun s => ind (predicts false A s ∧ predicts true B s)) =
      chance false p A.card * chance true p (B \ A).card := by
  have eq (s : Graph) :
      ind (predicts false A s ∧ predicts true B s) =
        ind (Disjoint A s) * ind (predicts true B s) := by
    by_cases h : Disjoint A s
    · simp [predicts,h,ind]
    simp [predicts,h,ind]
  simp_rw [eq]
  rw [erase_bias, ← avg_predicts true p (B \ A)]
  congr 1
  apply avg_congr
  intro s
  have h : B ∩ (s \ A) = (B \ A) ∩ s := by ext x; simp [and_assoc,and_left_comm,and_comm]
  simp [predicts,h]

theorem diff_card (d : ℕ) (s : Graph) (i : V) :
    (keys (d+1) s i \ keys d s i).card = count (liftTest (extra d)) (s \ star i) := by
  let S := active (extra d) (U.net (s \ star i))
  have eq : keys (d+1) s i \ keys d s i = S.image (U.key i) := by
    ext e
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp a
      exact mem_image.mpr ⟨j,mem_active.mpr ⟨mem_active.mp hj,fun t => b (keys_mem.mpr t)⟩,rfl⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_sdiff.mpr ⟨keys_mem.mpr (mem_active.mp hj).1,fun t => (mem_active.mp hj).2 (keys_mem.mp t)⟩
  rw [eq,card_image_of_injective _ (key_inj i)]
  rfl

theorem key_error₂ (hp : 0 ≤ p) (hq : p ≤ 1) (K d : ℕ) (i : V) :
    avg p (fun s => |avg p (fun t => ind (mixed d (U.net (mix (star i) s t)) i))
      - chance false p (count (liftTest (root d)) (s \ star i)) *
        chance true p (count (liftTest (extra d)) (s \ star i))|) ≤
    avg p (fun s => bad K (d+1) (net s) i) +
    avg p (fun s => bad K (d+1+1) (net s) i) := by
  conv_rhs => rw [← avg_add, ← resample p (star i)]
  apply avg_mono hp hq
  intro s
  rw [← keys_card, ← diff_card, ← joint, ← avg_sub]
  refine (abs_avg hp hq _).trans (avg_mono hp hq ?_)
  intro t
  let E := net (mix (star i) s t)
  unfold bad mixed
  by_cases h : clean K (d+1) E i
  · by_cases g : clean K (d+1+1) E i
    · rw [key_iff _ h,key_iff _ g,sub_self,abs_zero]
      exact add_nonneg (ind_bounds _).1 (ind_bounds _).1
    rw [ind_yes g]
    exact (unit_abs (ind_bounds _) (ind_bounds _)).trans (le_add_of_nonneg_left (ind_bounds _).1)
  rw [ind_yes h]
  exact (unit_abs (ind_bounds _) (ind_bounds _)).trans (le_add_of_nonneg_right (ind_bounds _).1)

theorem chance_err (hp : 0 ≤ p) (hq : p ≤ 1)
    (q : Bool) (i : V) (f : (V → V → Prop) → V → Prop) (x : ℝ) :
    avg p (fun s : Graph => |chance q p (count (liftTest f) (s \ star i)) - x|) ≤
      p*avg p (fun s => |(count (liftTest f) s : ℝ) - count (liftTest f) (s \ star i)|) +
      avg p (fun s : Graph => |chance q p (count (liftTest f) s) - x|) := by
  rw [← avg_mul,← avg_add]
  apply avg_mono hp hq
  intro s
  refine (abs_sub_le _ (chance q p (count (liftTest f) s)) _).trans (add_le_add ?_ le_rfl)
  rw [abs_sub_comm]
  exact chance_lip q hp hq _ _

theorem mulerr {a b x y : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |a*b-x*y| ≤ |a-x| + |b-y| := by
  refine (abs_sub_le _ (a*y) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hy.1,add_comm]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy.2)
    (mul_le_of_le_one_left (abs_nonneg _) ha.2)

theorem key_product (hp : 0 ≤ p) (hq : p ≤ 1) {x y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1)
    (K d : ℕ) (i : V) :
    avg p (fun s => |avg p (fun t => ind (mixed d (U.net (mix (star i) s t)) i)) - x*y|) ≤
    (avg p (fun s => bad K (d+1) (net s) i) +
     avg p (fun s => bad K (d+1+1) (net s) i)) +
    ((p*avg p (fun s => |(count (liftTest (root d)) s : ℝ) - count (liftTest (root d)) (s \ star i)|) +
      avg p (fun s : Graph => |chance false p (count (liftTest (root d)) s) - x|)) +
     (p*avg p (fun s => |(count (liftTest (extra d)) s : ℝ) - count (liftTest (extra d)) (s \ star i)|) +
      avg p (fun s : Graph => |chance true p (count (liftTest (extra d)) s) - y|))) := by
  refine le_trans ?_ (add_le_add (key_error₂ hp hq K d i)
    (add_le_add (chance_err hp hq false i (root d) x) (chance_err hp hq true i (extra d) y)))
  rw [← avg_add,← avg_add]
  apply avg_mono hp hq
  intro s
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (mulerr (chance_range _ hp hq _) hy))

end
end PSize
