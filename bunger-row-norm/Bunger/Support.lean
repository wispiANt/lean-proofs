module

public import Bunger.Weak

@[expose] public section

open Matrix Finset Filter Topology
noncomputable section
namespace Bunger
variable {I : Type} [Fintype I] [DecidableEq I]

def Strict (A : Matrix I I ℝ) := ∃ x, ∀ i, |x i| < |(A *ᵥ x) i|
def Gain (A : Matrix I I ℝ) := ∃ x : I → ℝ, x ≠ 0 ∧ ∀ i, x i ≠ 0 → |x i| < |(A *ᵥ x) i|

omit [DecidableEq I] in
lemma scale_gain (A : Matrix I I ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : Weak (t • A)) : Gain A := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,fun i hi ↦ ?_⟩
  have e := he i
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht] at e
  have hp := (abs_pos.mpr hi).trans_le e
  exact e.trans_lt (mul_lt_of_lt_one_left (pos_of_mul_pos_right hp ht.le) ht')

omit [DecidableEq I] in
lemma margin (A : Matrix I I ℝ) [Nonempty I]
    (h : ∀ i, max 1 ((Fintype.card I : ℝ)-1) < ∑ j, A i j ^ 2) : Gain A := by
  by_cases hs : Subsingleton I
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨1,one_ne_zero,fun j _ ↦ ?_⟩
    have hj := (le_max_left _ _).trans_lt (h j)
    rw [Fintype.sum_eq_single j (fun k hk ↦ (hk (hs.elim k j)).elim)] at hj
    simp only [Pi.one_apply, abs_one, mulVec, dotProduct, mul_one]
    rw [Fintype.sum_eq_single j (fun k hk ↦ (hk (hs.elim k j)).elim)]
    nlinarith [sq_abs (A j j), abs_nonneg (A j j)]
  have hn : 2 ≤ Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hs)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ i, (Fintype.card I : ℝ)-1 < ∑ j, (t*A i j)^2 := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ ↦ ∑ j, (t*A i j)^2) := by fun_prop
    exact (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).eventually
      (lt_mem_nhds (by simpa using (le_max_right _ _).trans_lt (h i)))
  obtain ⟨t,he,ht,ht'⟩ := (hev.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and (show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin))).exists
  apply scale_gain A ht ht'
  let e := Fintype.equivFin I
  let B := (t • A).submatrix e.symm e.symm
  obtain ⟨x,hx,hb⟩ := row_norm B hn (fun i ↦ by
    simpa [B, ← Equiv.sum_comp e.symm] using (he (e.symm i)).le)
  refine ⟨x ∘ e,fun h0 ↦ hx (funext fun i ↦ by simpa using congrFun h0 (e.symm i)), fun i ↦ ?_⟩
  have hi := hb (e i)
  unfold mulVec dotProduct at *
  rw [← Equiv.sum_comp e] at hi
  simpa [B] using hi

omit [DecidableEq I] in
/-- Strict coordinates persist under a sufficiently small perturbation. -/
lemma perturb (A : Matrix I I ℝ) (x y : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, |x i| < |(A *ᵥ x) i| →
      |(x + t • y) i| < |(A *ᵥ (x + t • y)) i| := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, |x i| < |(A *ᵥ x) i| →
      |(x + t • y) i| < |(A *ᵥ (x + t • y)) i| := by
    apply eventually_all.mpr
    intro i
    by_cases hi : |x i| < |(A *ᵥ x) i|
    · simp only [hi, true_implies, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact eventually_nhdsWithin_of_eventually_nhds
        (IsOpen.mem_nhds (isOpen_lt (by fun_prop) (by fun_prop)) (by simpa))
    exact Eventually.of_forall fun _ h ↦ (hi h).elim
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and he).exists

theorem extend_gain (A : Matrix I I ℝ) (hn : 3 ≤ Fintype.card I)
    (h : ∀ i, (Fintype.card I : ℝ)-1 ≤ ∑ j, A i j ^ 2) (hg : Gain A) : Strict A := by
  classical
  let P := fun s : Finset I ↦ ∃ x : I → ℝ, (∀ i ∈ s, |x i| < |(A *ᵥ x) i|) ∧
    ∀ i ∉ s, x i = 0
  obtain ⟨u,hu,gu⟩ := hg
  let r := univ.filter fun i ↦ u i ≠ 0
  have hr : P r := ⟨u,by simpa [r] using gu,by simp [r]⟩
  obtain ⟨s,hs,hm⟩ := exists_max_image (univ.filter P) card
    ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  obtain ⟨x,hx,hz⟩ := (mem_filter.mp hs).2
  have maximal (t) (ht : P t) (hst : s ⊆ t) : t ⊆ s :=
    (eq_of_subset_of_card_le hst (hm t (mem_filter.mpr ⟨mem_univ _,ht⟩))).symm.subset
  have out (i) (hi : i ∉ s) (y : I → ℝ) (hy : ∀ j ∈ s, |y j| < |(A *ᵥ y) j|)
      (hy' : ∀ j ∉ s, y j = 0) : (A *ᵥ y) i = 0 := by
    by_contra he
    apply hi
    apply maximal (insert i s) _ (subset_insert _ _) (mem_insert_self ..)
    refine ⟨y,?_,fun j hj ↦ hy' j (fun hj' ↦ hj (mem_insert_of_mem hj'))⟩
    intro j hj
    rcases mem_insert.mp hj with e|e
    · subst j
      rw [hy' i hi, abs_zero]
      exact abs_pos.mpr he
    exact hy j e
  by_cases hall : ∀ i, i ∈ s
  · exact ⟨x,fun i ↦ hx i (hall i)⟩
  push Not at hall
  obtain ⟨k,hk⟩ := hall
  let J := {i // i ∉ s}
  have : Nonempty J := ⟨⟨k,hk⟩⟩
  have sn : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact card_pos.mp ((card_pos.mpr (show r.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)).trans_le
      (hm r (mem_filter.mpr ⟨mem_univ _,hr⟩)))
  obtain ⟨l,hl⟩ := sn
  have cj : Fintype.card J < Fintype.card I :=
    Fintype.card_subtype_lt (p := fun i ↦ i ∉ s) (not_not.mpr hl)
  have cross (i : J) (j) (hj : j ∈ s) : A i j = 0 := by
    obtain ⟨t,ht,he⟩ := perturb A x (Pi.single j 1)
    have e := out i i.property _ (fun a ha ↦ he a (hx a ha)) (fun a ha ↦ by
      simp [hz a ha, show a ≠ j by rintro rfl; contradiction])
    simpa [mulVec_add,mulVec_smul,out i i.property x hx hz,mulVec_single,ht.ne'] using e
  let B : Matrix J J ℝ := A.submatrix Subtype.val Subtype.val
  have hb (i : J) : max 1 ((Fintype.card J : ℝ)-1) < ∑ j, B i j ^ 2 := by
    have hi := h i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a ↦ a ∈ s)] at hi
    simp only [cross i _ (Subtype.property _), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero, zero_add] at hi
    refine lt_of_lt_of_le (max_lt ?_ ?_) hi
    · linarith [show (3 : ℝ) ≤ Fintype.card I by exact_mod_cast hn]
    linarith [show (Fintype.card J : ℝ) < Fintype.card I by exact_mod_cast cj]
  obtain ⟨y,hy,gy⟩ := margin B hb
  let z : I → ℝ := fun i ↦ if hi : i ∉ s then y ⟨i,hi⟩ else 0
  obtain ⟨t,ht,he⟩ := perturb A x z
  let T := s ∪ univ.filter (fun i ↦ z i ≠ 0)
  have hT : P T := by
    refine ⟨x+t • z,?_,fun i hi ↦ by
      simp only [T,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hi
      simp [hz i hi.1,hi.2]⟩
    intro i hi
    by_cases hsi : i ∈ s
    · exact he i (hx i hsi)
    let j : J := ⟨i,hsi⟩
    have hj : y j ≠ 0 := by simpa [T,hsi,z,j] using hi
    have ez : (A *ᵥ z) i = (B *ᵥ y) j := by
      unfold mulVec dotProduct
      rw [← Fintype.sum_subtype_add_sum_subtype (fun a ↦ a ∈ s)]
      simp [z,B,j]
      exact sum_congr rfl fun a _ ↦ ite_eq_right a.property
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      hz i hsi,out i hsi x hx hz,zero_add,zero_add,ez,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
      show z i = y j from dite_eq_left hsi]
    exact mul_lt_mul_of_pos_left (gy j hj) (abs_pos.mpr ht.ne')
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  exact (i.property (maximal T hT subset_union_left (mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _,by simpa [z,i.property] using hi⟩)))).elim

end Bunger
