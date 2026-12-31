module
public import AsymmetricCovering.UnmarkedMatching
public import AsymmetricCovering.PrefixUniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option synthInstance.maxSize 4096

/-! Ye Lemma 8. A bad proposal is charged even when it is never selected. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq K] [Fintype K]

omit [Fintype A] in
theorem outside_height (F : Frame I A K) (a : A) (W : Finset K) :
    (∑ x : Pt I K, if height F a x.2 ∉ W then (1:ℝ) else 0) =
      Fintype.card (Pt I K) * (1 - (W.card:ℝ)/Fintype.card K) := by
  let f := fun x : Pt I K => height F a x.2
  have h (i j : K) : ∃ e : Equiv.Perm (Pt I K), ∀ x, f x = i ↔ f (e x) = j := by
    let d : Space I K := fun u => if u = F.row a then (0,j-i) else (0,0)
    have hd : first d = 0 := by simp [first,d,apply_ite]
    have he : second d = j-i := by simp [second,d,apply_ite]
    refine ⟨(Equiv.refl I).prodCongr (Equiv.addRight d),fun x => ?_⟩
    change height F a x.2 = i ↔ height F a (x.2+d) = j
    rw [height, height,first_add,second_add,hd,he,add_zero]
    constructor <;> intro h <;> linear_combination h
  have hs : ∑ y : K, (if y ∉ W then (1:ℝ) else 0) = Fintype.card K - (W.card:ℝ) := by
    rw [sum_boole]
    have hh : univ.filter (fun y => y ∉ W) = univ \ W := by ext; simp
    rw [hh,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ W)]
  have hu := Prefix.uniform f h (fun y => if y ∉ W then (1:ℝ) else 0)
  rw [hs,sub_div,div_self (by positivity : (Fintype.card K:ℝ) ≠ 0)] at hu
  exact hu

variable (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
  (l : Bool → ℝ) (hl : ∑ u, l u = 1) (q : ℝ) (hq : ∀ b, p b true = q)

include hp hl hq in
omit [Field K] in
theorem marked_law (h : I) (y : Space I K) :
    (∑ z, law p l z * (if marks z h y then (1:ℝ) else 0)) = q := by
  have he := project_mark p hp l hl h (fun m => if m y = true then (1:ℝ) else 0)
  have hh := coordinate p hp y (fun b => if b = true then (1:ℝ) else 0)
  have hr := he.trans hh
  simp [hq] at hr
  rw [← hr]
  apply sum_congr rfl
  intro z _
  by_cases h₀ : marks z h y
  · rw [ite_eq_left h₀,ite_eq_left (show z.2 h y = true from h₀),mul_one]
  · rw [ite_eq_right h₀,ite_eq_right (show ¬z.2 h y = true from h₀),mul_zero]

def badProp (F : Frame I A K) (W : Finset K) (j : I) (z : Draw I K) (x : Pt I K) :=
  ∃ a, marks z x.1 (foot F a x.2) ∧ (F.row a = j ∨ height F a x.2 ∉ W)

def badSet (F : Frame I A K) (W : Finset K) (j : I) (z : Draw I K) :=
  univ.filter (badProp F W j z)

include hp hl hq in
theorem proposal_union (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ u, 0 ≤ l u)
    (F : Frame I A K) (W : Finset K) (j : I) (x : Pt I K) :
    ∑ z, law p l z * (if badProp F W j z x then (1:ℝ) else 0) ≤
      ∑ a, ((if F.row a = j then (1:ℝ) else 0) +
        (if height F a x.2 ∉ W then 1 else 0)) * q := by
  let c := fun a => ((if F.row a = j then (1:ℝ) else 0) +
        (if height F a x.2 ∉ W then 1 else 0))
  let b := fun z a => if marks z x.1 (foot F a x.2) then (1:ℝ) else 0
  have h (z) : (if badProp F W j z x then (1:ℝ) else 0) ≤ ∑ a, c a * b z a := by
    have hn₀ (a) (_ : a ∈ univ) : 0 ≤ c a * b z a := by
      unfold c b
      split_ifs <;> norm_num
    split
    · rename_i h
      obtain ⟨a,ha,hh⟩ := h
      apply le_trans _ (single_le_sum hn₀ (mem_univ a))
      unfold c b
      rw [ite_eq_left ha]
      rcases hh with hh|hh <;> simp [hh] <;> split <;> norm_num
    · exact sum_nonneg hn₀
  apply (sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (h z) (nonnegative p l hn hn' z)).trans
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  change ∑ z, law p l z * (c a * b z a) ≤ c a * q
  have hh : ∑ z, law p l z * b z a = q := marked_law p hp l hl q hq _ _
  rw [← hh,mul_sum]
  exact sum_le_sum fun z _ => (mul_left_comm _ _ _).le

include hp hl hq in
theorem proposals_bound (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ u, 0 ≤ l u)
    (F : Frame I A K) (W : Finset K) (j : I) (T : ℕ)
    (hT : (univ.filter (fun a => F.row a = j)).card = T) :
    ∑ z, law p l z * ((badSet F W j z).card:ℝ) ≤
      Fintype.card (Pt I K) * (T*q + Fintype.card A*q*(1-(W.card:ℝ)/Fintype.card K)) := by
  unfold badSet
  simp only [← sum_boole,mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) fun x _ => proposal_union p hp l hl q hq hn hn' F W j x).trans
  rw [sum_comm]
  simp only [← sum_mul,sum_add_distrib]
  rw [sum_congr rfl (fun a _ => outside_height F a W)]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_boole,hT]
  exact le_of_eq (by ring)

omit [DecidableEq K] [Fintype K] in
theorem tower_row {L : Type} [Field L] [Field I] [Fintype Lˣ]
    (T : Tower L I K) (j : I) :
    (univ.filter (fun a => T.frame.row a = j)).card = Fintype.card Lˣ := by
  have he : (univ.filter (fun a => T.frame.row a = j)) =
      univ.image (fun u : Lˣ => (j,u)) := by
    ext ⟨i,u⟩
    simp [Tower.frame,eq_comm]
  rw [he,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_univ]

end
end AsymmetricCovering.Geometry.First
