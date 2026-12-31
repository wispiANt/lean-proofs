module
public import AsymmetricCovering.LiuPlane

/-! Parity-check fibers via translation by symmetric difference. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
open scoped Classical symmDiff
noncomputable section
variable {D G : Type} [AddCommGroup G] [DecidableEq D] (v : D → G)
    (h2 : ∀ g : G, g + g = 0)

def syn (x : Finset D) := ∑ i ∈ x, v i

omit [DecidableEq D] in
theorem syn_empty : syn v ∅ = 0 := sum_empty

include h2 in
theorem syn_add (x y : Finset D) :
    syn v (x ∆ y) = syn v x + syn v y := by
  have hx : syn v (x \ y) + syn v (x ∩ y) = syn v x := by
    unfold syn
    rw [← sum_union (by exact disjoint_left.mpr fun i hi hj =>
      (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)]
    congr 1
    ext
    simp
  have hy : syn v (y \ x) + syn v (x ∩ y) = syn v y := by
    unfold syn
    rw [← sum_union (by exact disjoint_left.mpr fun i hi hj =>
      (mem_sdiff.mp hi).2 (mem_inter.mp hj).1)]
    congr 1
    ext
    simp
    tauto
  rw [← hx,← hy,add_add_add_comm,h2,add_zero]
  unfold syn
  exact sum_union (by exact disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1)

variable [Fintype D] [Fintype G]
include h2 in
theorem syn_surj (R : ℕ)
    (large : Fintype.card G < 2 * (univ.filter (represented R v)).card) :
    Function.Surjective (syn v) := by
  intro g
  let T := univ.filter (represented R v)
  by_contra hn
  have hd : Disjoint T (T.image (g + ·)) := by
    refine disjoint_left.mpr ?_
    intro b hb hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨x,_,hx⟩ := (mem_filter.mp ha).2
    obtain ⟨y,_,hy⟩ := (mem_filter.mp hb).2
    apply hn
    exact ⟨y ∆ x, by rw [syn_add v h2]; unfold syn; rw [hy,hx,add_assoc,h2,add_zero]⟩
  have h := card_le_univ (T ∪ T.image (g + ·))
  rw [card_union_of_disjoint hd,card_image_of_injective _ (add_right_injective g),← two_mul] at h
  exact large.not_ge h

def code := univ.filter (fun x => syn v x = 0)

include h2 in
omit [Fintype G] in
theorem fiber_size (hs : Function.Surjective (syn v)) (g : G) :
    (univ.filter (fun x => syn v x = g)).card = (code v).card := by
  obtain ⟨y,rfl⟩ := hs g
  have eq : univ.filter (fun x => syn v x = syn v y) = (code v).image (· ∆ y) := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,hx⟩
      exact ⟨x ∆ y,mem_filter.mpr ⟨mem_univ _,by rw [syn_add v h2,hx,h2]⟩,by simp⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨mem_univ _,by rw [syn_add v h2,(mem_filter.mp hz).2,zero_add]⟩
  rw [eq,card_image_of_injective _ (symmDiff_left_injective y)]

include h2 in
theorem density_count (hs : Function.Surjective (syn v)) (P : G → Prop) :
    (univ.filter (fun x => P (syn v x))).card =
      (univ.filter P).card * (code v).card := by
  have hn : ∀ x, (∑ g ∈ univ.filter P, if syn v x = g then (1:ℕ) else 0) =
      if P (syn v x) then 1 else 0 := by
    intro x
    simp [eq_comm]
  rw [card_filter]
  simp_rw [← hn]
  rw [sum_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun g _ => ?_
  rw [← card_filter]
  exact fiber_size v h2 hs g

def missed (A : Finset (Finset D)) (R : ℕ) (x : Finset D) :=
  ¬ ∃ y ∈ A, (x ∆ y).card = R

include h2 in
omit [Fintype G] in
theorem missed_iff (R : ℕ) (x : Finset D) :
    missed (code v) R x ↔ ¬represented R v (syn v x) := by
  unfold missed
  apply not_congr
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨x ∆ y,h,(syn_add v h2 x y).trans (by rw [(mem_filter.mp hy).2,add_zero])⟩
  · rintro ⟨t,ht,h⟩
    change syn v t = _ at h
    exact ⟨x ∆ t,mem_filter.mpr ⟨mem_univ _,by rw [syn_add v h2,h,h2]⟩,by simpa⟩

include h2 in
theorem code_counts (R : ℕ)
    (large : Fintype.card G < 2 * (univ.filter (represented R v)).card) :
    (code v).card * Fintype.card G = 2 ^ Fintype.card D ∧
    (univ.filter (missed (code v) R)).card =
      (univ.filter (fun g => ¬represented R v g)).card * (code v).card := by
  have hs := syn_surj v h2 R large
  constructor
  · have h := density_count v h2 hs (fun _ => True)
    simpa [Fintype.card_finset,mul_comm] using h.symm
  · convert density_count v h2 hs (fun g => ¬represented R v g) using 1
    · congr 1
      ext x
      simp only [mem_filter,missed_iff v h2]
    · congr 3

end
end AsymmetricCovering.Liu
