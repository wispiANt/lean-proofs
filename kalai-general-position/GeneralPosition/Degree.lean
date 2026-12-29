module

public import GeneralPosition.Chambers
public import GeneralPosition.Determinant

@[expose] public section

open Matrix
namespace Cascade.Degree
open Chambers
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
abbrev Mat (I : Type) := Matrix I I ℝ

def coord (M : Mat I) (i : I) : (I → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp M⁻¹.mulVecLin

lemma coord_mul (M : Mat I) (h : M.det ≠ 0) (i : I) (v : I → ℝ) :
    coord M i (M *ᵥ v) = v i := by
  change (M⁻¹ *ᵥ M *ᵥ v) i = _
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

def forms (A : K → Mat I) (j : {a // (A a).det ≠ 0} × I) :=
  coord (A j.1.val) j.2

def covered (J : Finset I) (M : Mat I) (x : I → ℝ) := ∀ i ∈ J, 0 < coord M i x

open Classical in
def term (J : Finset I) (M : Mat I) (x : I → ℝ) : ℝ :=
  if covered J M x then |M.det| else 0

def weight (J : Finset I) (A : K → Mat I) (x : I → ℝ) : ℝ :=
  ∑ a, term J (A a) x

open Classical in
def jump (J : Finset I) (M : Mat I) (x y : I → ℝ) (i : I) : ℝ :=
  if Same (coord M i x) (coord M i y) then 0 else
  if covered (J.erase i) M x then (if 0 < coord M i x then |M.det| else -|M.det|) else 0

variable {A : K → Mat I} {x y : I → ℝ}

lemma other_same (ha : Adjacent (forms A) x y) (a : K) (hd : (A a).det ≠ 0)
    (i : I) (hi : ¬Same (coord (A a) i x) (coord (A a) i y)) (j : I) (hj : j ≠ i) :
    Same (coord (A a) j x) (coord (A a) j y) := by
  by_contra hn
  have h := ha (⟨a,hd⟩,i) ((mem_changes ..).mpr hi)
    (⟨a,hd⟩,j) ((mem_changes ..).mpr hn) ((A a) *ᵥ Pi.single j 1)
  simp only [forms, coord_mul _ hd] at h
  simp [hj.symm] at h

lemma term_diff (J : Finset I) (ha : Adjacent (forms A) x y) (a : K) :
    term J (A a) x - term J (A a) y = ∑ i ∈ J, jump J (A a) x y i := by
  classical
  by_cases hd : (A a).det = 0
  · simp [term,jump,hd]
  by_cases he : ∀ i ∈ J, Same (coord (A a) i x) (coord (A a) i y)
  · have hc : covered J (A a) x ↔ covered J (A a) y :=
      forall_congr' fun i => forall_congr' fun hi => he i hi
    rw [Finset.sum_eq_zero (fun i hi => by simp [jump,he i hi])]
    simp [term,hc]
  push Not at he
  obtain ⟨i,hi,hne⟩ := he
  have ho := other_same ha a hd i hne
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [jump, ho j hj])]
  have hcover (z) : covered J (A a) z ↔
      0 < coord (A a) i z ∧ covered (J.erase i) (A a) z := by
    unfold covered
    rw [← Finset.insert_erase hi, Finset.forall_mem_insert, Finset.erase_insert
      (Finset.notMem_erase i J)]
  have hrest : covered (J.erase i) (A a) x ↔ covered (J.erase i) (A a) y :=
    forall_congr' fun j => forall_congr' fun hj => ho j (Finset.mem_erase.mp hj).1
  by_cases hr : covered (J.erase i) (A a) y
  · by_cases h : 0 < coord (A a) i x
    · have hn : ¬ 0 < coord (A a) i y := fun hy => hne (iff_of_true h hy)
      simp [term,hcover,jump,hrest,hr,h,hn,hne]
    · have hy : 0 < coord (A a) i y := by
        by_contra hy
        exact hne (iff_of_false h hy)
      simp [term,hcover,jump,hrest,hr,h,hy,hne]
  · simp [term,hcover,jump,hrest,hr,hne]

def Agree (M N : Mat I) (i : I) := ∀ j, j ≠ i → ∀ u, M u j = N u j

lemma coord_det {M N : Mat I} {i : I} (h : Agree M N i)
    (hm : M.det ≠ 0) (hn : N.det ≠ 0) (z : I → ℝ) :
    M.det * coord M i z = N.det * coord N i z := by
  have he : M.updateCol i z = N.updateCol i z := by
    ext u j
    by_cases hj : j = i
    · subst j; simp
    rw [updateCol_ne hj,updateCol_ne hj,h j hj]
  have aux (B : Mat I) (hb : B.det ≠ 0) :
      B.det * coord B i z = (B.updateCol i z).det := by
    rw [← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr hb)]
    rfl
  rw [aux M hm,aux N hn,he]

lemma on_wall {M N : Mat I} {i : I} (h : Agree M N i)
    (hm : M.det ≠ 0) (hn : N.det ≠ 0) {z : I → ℝ} (hz : coord M i z = 0) (j) :
    coord M j z = coord N j z := by
  have he : N *ᵥ (M⁻¹ *ᵥ z) = M *ᵥ (M⁻¹ *ᵥ z) := by
    ext u
    apply Finset.sum_congr rfl
    intro a _
    change N u a * (M⁻¹ *ᵥ z) a = M u a * (M⁻¹ *ᵥ z) a
    by_cases ha : a = i
    · change (M⁻¹ *ᵥ z) i = 0 at hz
      simp [ha,hz]
    rw [h a ha]
  rw [mulVec_mulVec z M M⁻¹, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm), one_mulVec] at he
  exact ((congrArg (coord N j) he).symm.trans (coord_mul N hn j _)).symm

lemma cross_nonzero {a b t : ℝ} (ha : a ≠ 0) (ht : 0 < t) (he : a+t*b = 0) :
    ¬Same a b := by
  intro h
  have hb : b ≠ 0 := fun h0 => ha (by simpa [h0] using he)
  exact (keep ha hb h ht).1 he

lemma orientation {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : a*c = b*d) :
    (if 0 < d then |b| else -|b|) * a = (if 0 < c then |a| else -|a|) * b := by
  have hh : 0 < a*c ↔ 0 < b*d := by rw [he]
  rw [mul_pos_iff, mul_pos_iff] at hh
  rcases ha.lt_or_gt with h1|h1 <;> rcases hb.lt_or_gt with h2|h2 <;>
    rcases hc.lt_or_gt with h3|h3 <;> rcases hd.lt_or_gt with h4|h4 <;>
    simp [abs_of_neg,abs_of_pos, *,mul_comm] at * <;> grind

lemma jump_ratio (J : Finset I) (ha : Adjacent (forms A) x y) (hx : Regular (forms A) x)
    (hy : Regular (forms A) y) (a b : K) (i : I) (h : Agree (A a) (A b) i)
    (hm : (A a).det ≠ 0) (hn : (A b).det ≠ 0)
    (hi : ¬Same (coord (A a) i x) (coord (A a) i y)) :
    jump J (A b) x y i * (A a).det = jump J (A a) x y i * (A b).det := by
  classical
  have reg (z) (hz : Regular (forms A) z) (u) (hu : (A u).det ≠ 0) (j) :
      coord (A u) j z ≠ 0 := hz (⟨u,hu⟩,j)
  obtain ⟨t,ht,he⟩ := between (reg _ hx a hm i) (reg _ hy a hm i) hi
  let p := x + t • y
  have hp : coord (A a) i p = 0 := by simpa [p] using he
  have hw := on_wall h hm hn hp
  have hi' : ¬Same (coord (A b) i x) (coord (A b) i y) :=
    cross_nonzero (reg _ hx b hn i) ht (by simpa [p] using (hw i).symm.trans hp)
  have ho (u) (hu : (A u).det ≠ 0)
      (hc : ¬Same (coord (A u) i x) (coord (A u) i y)) :
      covered (J.erase i) (A u) x ↔ covered (J.erase i) (A u) p := by
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    have hj' := other_same ha u hu i hc j (Finset.mem_erase.mp hj).1
    simpa [Same,p] using (keep (reg _ hx u hu j) (reg _ hy u hu j) hj' ht).2
  have hr : covered (J.erase i) (A a) x ↔ covered (J.erase i) (A b) x := by
    rw [ho a hm hi, ho b hn hi']
    simp only [covered,hw]
  simp only [jump,ite_eq_right hi,ite_eq_right hi', hr]
  split
  · exact orientation hm hn (reg _ hx a hm i) (reg _ hx b hn i) (coord_det h hm hn x)
  · simp

open Classical in
/-- Index assignments by a finite type K. For each free column, partition
the assignments into groups sharing the other columns. -/
def Balanced (J : Finset I) (A : K → Mat I) : Prop :=
  ∀ i ∈ J, ∃ g : K → K, ∀ c,
    (∀ a b, g a = c → g b = c → Agree (A a) (A b) i) ∧
    ∑ a ∈ Finset.univ.filter (fun a => g a = c), (A a).det = 0

lemma group_cancel (J : Finset I) (ha : Adjacent (forms A) x y) (hx : Regular (forms A) x)
    (hy : Regular (forms A) y) (s : Finset K) (i : I)
    (hs : ∀ a ∈ s, ∀ b ∈ s, Agree (A a) (A b) i)
    (hd : ∑ a ∈ s, (A a).det = 0) :
    ∑ a ∈ s, jump J (A a) x y i = 0 := by
  classical
  by_cases h : ∀ a ∈ s, jump J (A a) x y i = 0
  · exact Finset.sum_eq_zero h
  push Not at h
  obtain ⟨a,has,hne⟩ := h
  have hm : (A a).det ≠ 0 := fun h => hne (by simp [jump,h])
  have hc : ¬Same (coord (A a) i x) (coord (A a) i y) :=
    fun h => hne (by simp [jump,h])
  apply mul_right_cancel₀ hm
  rw [Finset.sum_mul, zero_mul]
  calc
    _ = ∑ b ∈ s, jump J (A a) x y i * (A b).det := by
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hn : (A b).det = 0
      · simp [jump,hn]
      exact jump_ratio J ha hx hy a b i (hs a has b hb) hm hn hc
    _ = 0 := by rw [← Finset.mul_sum, hd,mul_zero]

theorem weight_eq (J : Finset I) (hb : Balanced J A) (hx : Regular (forms A) x)
    (hy : Regular (forms A) y) : weight J A x = weight J A y := by
  classical
  refine constant_of_adjacent (forms A) (weight J A) ?_ x y hx hy
  intro u v hu hv ha
  apply sub_eq_zero.mp
  unfold weight
  rw [← Finset.sum_sub_distrib]
  simp_rw [term_diff J ha]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨g,hg⟩ := hb i hi
  rw [← Finset.sum_fiberwise _ g]
  refine Finset.sum_eq_zero fun c _ => group_cancel J ha hu hv _ i ?_ (hg c).2
  exact fun a h1 b h2 => (hg c).1 a b (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

theorem exists_regular (A : K → Mat I) : ∃ x, Regular (forms A) x := by
  classical
  suffices ∀ s : Finset ({a // (A a).det ≠ 0} × I),
      ∃ x, ∀ i ∈ s, forms A i x ≠ 0 by
    obtain ⟨z,h⟩ := this Finset.univ
    exact ⟨z,fun i => h i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨z,h⟩ := ih
    let v := A i.1.val *ᵥ (fun _ => 1)
    have hv : forms A i v ≠ 0 := by rw [forms,coord_mul _ i.1.property]; exact one_ne_zero
    obtain ⟨w,h1,h2,_⟩ := perturb (forms A) z v
    refine ⟨w,?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨?_,fun j hj => (h1 j (h j hj)).1⟩
    by_cases hi : forms A i z = 0
    · exact (h2 i hi hv).1
    exact (h1 i hi).1

theorem weight_pos (J : Finset I) (hb : Balanced J A) (hx : Regular (forms A) x)
    (a : K) (hd : (A a).det ≠ 0) : 0 < weight J A x := by
  classical
  let v := A a *ᵥ (fun _ => 1)
  obtain ⟨z,hz,hp⟩ := regularize (forms A) hx v
  have hc : covered J (A a) z := by
    intro i _
    have he : forms A (⟨a,hd⟩,i) v = 1 := coord_mul _ hd i _
    exact (hp _ (he.trans_ne one_ne_zero)).mp (by rw [he]; exact one_pos)
  rw [weight_eq J hb hx hz]
  apply Finset.sum_pos'
  · intro b _
    unfold term
    split <;> positivity
  exact ⟨a,Finset.mem_univ _,by simpa [term,hc] using abs_pos.mpr hd⟩

end
end Cascade.Degree
