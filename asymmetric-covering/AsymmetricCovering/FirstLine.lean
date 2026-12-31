module
public import AsymmetricCovering.FirstDegree
import Mathlib.Tactic.Ring

/-! First matching, live line and one- and two-edge moments. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]
variable (F : Frame I A K) (z : Space I K) (w : K) (a : A)
  (p : Space I K → Bool → ℝ) (hp : ∀ y, ∑ u, p y u = 1)
  (q : ℝ) (hq : ∀ y, p y false = q)
  (t : K → Bool → ℝ) (ht : ∀ y, ∑ u, t y u = 1)
  (ρ : ℝ) (hρ : ∀ y, t y false = ρ)

abbrev Sample (I K : Type) := (Space I K → Bool) × (K → Bool)

def lineWeight (s : Sample I K) :=
  (if absent (fixedTests F z w a) s.1 then mass p s.1 else 0) * mass t s.2

def lineX (s : Sample I K) (x : K) :=
  if absent (remaining F z w a x) s.1 ∧ s.2 x = false then (1:ℝ) else 0

omit [Fintype K] in
theorem rem_card (x : K) (hr : regular F (z + ray F a x) w)
    {T : ℕ} (hT : (others F a).card + T = Fintype.card A) :
    (remaining F z w a x).card = pairs F + T - 1 := by
  unfold remaining
  rw [← fixed_along F a x,card_sdiff_of_subset (fixed_subset F a),all_card F hr,fixed_card F hr]
  omega

omit [DecidableEq A] in
theorem joint_mass (S : Finset (Space I K)) (U : Finset K) :
    (∑ s : Sample I K, lineWeight F z w a p t s *
      (if absent S s.1 ∧ ∀ x ∈ U, s.2 x = false then (1:ℝ) else 0)) =
    prob p (absent (fixedTests F z w a ∪ S)) *
    prob t (fun r => ∀ x ∈ U, r x = false) := by
  rw [Fintype.sum_prod_type,prob,prob,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : absent (fixedTests F z w a) m <;>
    by_cases h' : absent S m <;> by_cases hu : ∀ x ∈ U, r x = false <;>
      simp [lineWeight,absent_union,h,h',hu]

include hp hq ht hρ in
omit [DecidableEq A] in
theorem line_moment (S : Finset (Space I K)) (hd : Disjoint (fixedTests F z w a) S)
    (U : Finset K) :
    (∑ s : Sample I K, lineWeight F z w a p t s *
      (if absent S s.1 ∧ ∀ x ∈ U, s.2 x = false then (1:ℝ) else 0)) =
    (∑ s, lineWeight F z w a p t s) * (ρ ^ U.card * q ^ S.card) := by
  have he (R : Finset K) : prob t (fun r => ∀ x ∈ R, r x = false) = ρ ^ R.card :=
    cylinder t ht R (fun _ u => u = false) ρ (by intro y _; simp [hρ])
  have h := joint_mass F z w a p t ∅ ∅
  rw [union_empty,he,card_empty,pow_zero,mul_one] at h
  have hw : (∑ s, lineWeight F z w a p t s) = prob p (absent (fixedTests F z w a)) := by
    simpa [absent] using h
  rw [joint_mass,he,hw,absent_law p hp q hq,absent_law p hp q hq,card_union_of_disjoint hd,
    pow_add]
  ring

include hp hq ht hρ in
theorem line_mean (x : K) (hr : regular F (z + ray F a x) w)
    {T : ℕ} (hT : (others F a).card + T = Fintype.card A) :
    (∑ s, lineWeight F z w a p t s * lineX F z w a s x) =
      (∑ s, lineWeight F z w a p t s) * (ρ * q ^ (pairs F + T - 1)) := by
  have h := line_moment F z w a p hp q hq t ht ρ hρ (remaining F z w a x)
    disjoint_sdiff_self_right {x}
  rw [rem_card F z w a x hr hT] at h
  simpa [lineX] using h

include hp hq ht hρ in
theorem line_pair (x y : K) (hx : regular F (z + ray F a x) w)
    (hy : regular F (z + ray F a y) w) (hne : x ≠ y)
    (hd : Disjoint (remaining F z w a x) (remaining F z w a y))
    {T : ℕ} (hT : (others F a).card + T = Fintype.card A) :
    (∑ s, lineWeight F z w a p t s * (lineX F z w a s x * lineX F z w a s y)) =
      (∑ s, lineWeight F z w a p t s) *
        ((ρ * q ^ (pairs F + T - 1)) * (ρ * q ^ (pairs F + T - 1))) := by
  have h := line_moment F z w a p hp q hq t ht ρ hρ
    (remaining F z w a x ∪ remaining F z w a y)
    (disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,disjoint_sdiff_self_right⟩) {x,y}
  rw [card_pair hne,card_union_of_disjoint hd,rem_card F z w a x hx hT,
    rem_card F z w a y hy hT,pow_add] at h
  refine Eq.trans ?_ (h.trans (by ring))
  refine sum_congr rfl fun s _ => ?_
  simp [lineX,absent_union,mul_ite]
  split_ifs <;> first | rfl | tauto

def loss := (Fintype.card A + pairs F) * (Fintype.card A + Fintype.card A * Fintype.card A) + 1

include hp hq ht hρ in
theorem line_degree (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ b u, 0 ≤ t b u)
    {T : ℕ} (hT : (others F a).card + T = Fintype.card A) (hw : w ≠ height F a z)
    (D : ℝ) (he : |Fintype.card K * (ρ * q ^ (pairs F + T - 1)) - D| ≤ 1) :
    ∑ s, lineWeight F z w a p t s * ((∑ x, lineX F z w a s x) - D)^2 ≤
      2 * ((Fintype.card K:ℝ) * loss F + ((Fintype.card A:ℝ) + 1)^2) := by
  let S := univ.filter fun x => regular F (z + ray F a x) w
  let d := ρ * q ^ (pairs F + T - 1)
  have hS (x) (h : x ∈ S) : regular F (z + ray F a x) w := (mem_filter.mp h).2
  have h₀ : 0 ≤ q := by rw [← hq z]; exact hn _ _
  have h₁ : q ≤ 1 := by
    have h := hp z
    simp [hq] at h
    linarith [hn z true]
  have hr : ρ ≤ 1 := by
    have h := ht 0
    simp [hρ] at h
    linarith [hn' 0 true]
  have hr' : 0 ≤ ρ := by rw [← hρ 0]; exact hn' _ _
  have hd : d ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hr' (pow_nonneg h₀ _),
    (mul_le_of_le_one_left (pow_nonneg h₀ _) hr).trans (pow_le_one₀ h₀ h₁)⟩
  have hpos (s) : 0 ≤ lineWeight F z w a p t s := by
    refine mul_nonneg ?_ (prod_nonneg fun b _ => hn' _ _)
    split
    · exact prod_nonneg fun b _ => hn _ _
    · exact le_rfl
  have hu : (∑ s, lineWeight F z w a p t s) ≤ 1 := by
    have h := joint_mass F z w a p t ∅ ∅
    rw [union_empty,absent_law p hp q hq] at h
    have h' : prob t (fun r => ∀ x ∈ (∅ : Finset K), r x = false) = 1 := by
      simp only [prob,notMem_empty,false_implies,implies_true,ite_true,total,ht,prod_const_one]
    rw [h',mul_one] at h
    simp only [absent,notMem_empty,false_implies,implies_true,and_true,ite_true,mul_one] at h
    rw [h]
    exact pow_le_one₀ h₀ h₁
  have hX (s x) : lineX F z w a s x ∈ Set.Icc (0:ℝ) 1 := by
    unfold lineX
    split <;> simp
  let X := fun s x => lineX F z w a s x - d
  have hx (s x) (_ : x ∈ S) : |X s x| ≤ 1 := by
    obtain ⟨b,c⟩ := hX s x
    unfold X
    rw [abs_le]
    constructor <;> linarith [hd.1,hd.2]
  let R := remaining F z w a
  let B := fun x => insert x (S.filter fun y => ¬ Disjoint (R x) (R y))
  have hb (x) (hx : x ∈ S) : ((B x).card:ℝ) ≤ loss F := by
    exact Nat.cast_le.mpr (card_insert_le _ _ |>.trans
      (Nat.add_le_add_right (line_overlap F z w a S hS x hx) 1))
  have hv := overlap_variance _ hpos hu S X hx B _ hb (by
    intro x hx y hy hne
    have hn : x ≠ y := fun h => hne (mem_insert.mpr (Or.inl h.symm))
    have hdis : Disjoint (R x) (R y) := by
      by_contra h
      exact hne (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hy,h⟩)))
    exact centered_pair _ _ _ _ _
      (line_mean F z w a p hp q hq t ht ρ hρ x (hS x hx) hT)
      (line_mean F z w a p hp q hq t ht ρ hρ y (hS y hy) hT)
      (line_pair F z w a p hp q hq t ht ρ hρ x y (hS x hx) (hS y hy) hn hdis hT))
  simp only [X,sum_sub_distrib,sum_const,nsmul_eq_mul] at hv
  have hi : (univ \ S).card ≤ Fintype.card A := by
    have heq : univ \ S = univ.filter (fun x => ¬regular F (z + ray F a x) w) := by
      ext x
      simp [S]
    rw [heq]
    exact irregular_line F hw univ
  refine (restore _ hpos hu univ S (subset_univ _) _ hX _ hd D _ 1
    (by rw [card_univ]; exact he) hv).trans ?_
  have hc := card_le_univ S
  gcongr

end
end AsymmetricCovering.Geometry.First
