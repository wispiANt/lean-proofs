module

public import GeneralPosition.Palette

@[expose] public section

open Matrix Finset
namespace Cascade
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

/-- When columns D fill rows R, the remaining entries on R are irrelevant. -/
theorem saturated_det {D R : Finset I} (h : D.card = R.card)
    {M N : Matrix I I ℝ}
    (hz : ∀ i ∉ R, ∀ j ∈ D, M i j = 0)
    (hc : ∀ i j, j ∈ D ∨ i ∉ R → M i j = N i j) : M.det = N.det := by
  rw [Matrix.det_apply,Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases hi : ∀ j ∈ D, σ j ∈ R
  · have he : D.image σ = R :=
      eq_of_subset_of_card_le (image_subset_iff.mpr hi)
        (by rw [card_image_of_injective _ σ.injective,h])
    apply prod_congr rfl
    intro j _
    apply hc
    by_cases hj : j ∈ D
    · exact Or.inl hj
    exact Or.inr (by rw [← he]; simpa)
  push Not at hi
  obtain ⟨j,hj,hn⟩ := hi
  have hm := hz _ hn j hj
  have hn' := (hc (σ j) j (Or.inl hj)).symm.trans hm
  exact (prod_eq_zero (f := fun k => M (σ k) k) (mem_univ _) hm).trans
    (prod_eq_zero (f := fun k => N (σ k) k) (mem_univ _) hn').symm

namespace Failure
open Generic
variable {d r k : ℕ} {f : Failure d r k} {J : Finset f.Slot}
  (l : Order J ↥f.U) (a : ↥J → Fin r) (b : Fin r)
  {p q : Params f.Slot ↥f.U}

theorem assigned_mem (j : ↥J) (hj : a j = b) : l (some j) ∈ assigned l a b :=
  mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

theorem minor_preserved (h : (assigned l a b).card = rowRank (f.A b))
    (hf : ∀ i : f.Slot, i.1 ≠ b → p.1 i = q.1 i)
    (hv : ∀ u, u ≠ l none → u ∉ assigned l a b → p.2 u = q.2 u)
    (he : ∀ u ∈ assigned l a b, ∀ i : f.Slot, i.1 = b →
      evalRow J p u i = evalRow J q u i) :
    (minor Sigma.fst p l a).det = (minor Sigma.fst q l a).det := by
  let D := (univ.filter fun j => a j = b).map (Function.Embedding.subtype (· ∈ J))
  let R := univ.filter fun i : f.Slot => i.1 = b
  have hc : D.card = R.card := by
    rw [assigned,card_map] at h
    rw [card_map,h,← f.fibre_count b,Fintype.card_subtype]
  have hd (j : ↥J) : j.val ∈ D ↔ a j = b := by
    constructor
    · intro hm
      obtain ⟨z,hz,heq⟩ := mem_map.mp hm
      have : z = j := Subtype.ext heq
      exact this ▸ (mem_filter.mp hz).2
    exact fun ha => mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  apply saturated_det hc
  · intro i hi j hj
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hj
    have hn : i.1 ≠ b := by simpa [R] using hi
    change minor Sigma.fst p l a i z.val = 0
    simp [minor,matrix,Degree.assign,offer,(mem_filter.mp hz).2,hn]
  intro i j hij
  by_cases hj : j ∈ J
  · let z : ↥J := ⟨j,hj⟩
    change minor Sigma.fst p l a i z.val = minor Sigma.fst q l a i z.val
    by_cases ha : a z = b
    · by_cases hi : i.1 = b
      · suffices evalRow J p (l (some z)) i = evalRow J q (l (some z)) i by
          simpa [minor,matrix,Degree.assign,offer,ha,hi,evalRow] using this
        exact he _ (assigned_mem l a b z ha) _ hi
      simp [minor,matrix,Degree.assign,offer,ha,hi]
    have hi : i.1 ≠ b := by simpa [R] using hij.resolve_left (mt (hd z).mp ha)
    have hn : l (some z) ∉ assigned l a b := by
      intro hmem
      obtain ⟨w,hw,hwz⟩ := mem_map.mp hmem
      have : w = z := Option.some.inj (l.injective hwz)
      exact ha (this ▸ (mem_filter.mp hw).2)
    have hu := hv (l (some z)) (by simp) hn
    simp [minor,matrix,Degree.assign,offer,hu,hf i hi]
  have hn : j ∉ D := by
    intro hm
    obtain ⟨z,_,rfl⟩ := mem_map.mp hm
    exact hj z.property
  have hi : i.1 ≠ b := by simpa [R] using hij.resolve_left hn
  simp [minor,matrix,Degree.assign,hj,hf i hi]

theorem assigned_distinct (hd : (minor Sigma.fst p l a).det ≠ 0)
    {u v} (hu : u ∈ assigned l a b) (hv : v ∈ assigned l a b)
    (he : ∀ i : f.Slot, i.1 = b → evalRow J p u i = evalRow J p v i) : u = v := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  change l (some x) = l (some y)
  by_contra hn
  apply hd
  apply det_zero_of_column_eq (show x.val ≠ y.val by
    intro h; exact hn (by rw [show x = y from Subtype.ext h]))
  intro i
  by_cases hi : i.1 = b
  · have hh : evalRow J p (l (some x)) i = evalRow J p (l (some y)) i := he i hi
    simpa [minor,matrix,Degree.assign,offer,(mem_filter.mp hx).2,(mem_filter.mp hy).2,
      hi,evalRow] using hh
  simp [minor,matrix,Degree.assign,offer,(mem_filter.mp hx).2,(mem_filter.mp hy).2,hi]

theorem assigned_hits (hd : (minor Sigma.fst p l a).det ≠ 0)
    (h : (assigned l a b).card = rowRank (f.A b)) (i : f.Slot) (hi : i.1 = b) :
    ∃ u ∈ assigned l a b, evalRow J p u i ≠ 0 := by
  let M := minor Sigma.fst p l a
  change M.det ≠ 0 at hd
  rw [det_apply] at hd
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hn (j) : M (σ j) j ≠ 0 := by
    intro hz
    apply hs
    rw [prod_eq_zero (f := fun j => M (σ j) j) (mem_univ j) hz,smul_zero]
  let D := univ.filter fun j => a j = b
  let R := univ.filter fun i : f.Slot => i.1 = b
  have hc : D.card = R.card := by
    rw [assigned,card_map] at h
    rw [show D.card = _ from h,← f.fibre_count b,Fintype.card_subtype]
  let z := fun j : ↥J => σ j.val
  have he : D.image z = R := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hh
      exact hn j.val (by simp [M,minor,matrix,Degree.assign,offer,(mem_filter.mp hj).2,
        show (σ j.val).1 ≠ b from hh])
    rw [card_image_of_injective _ (show Function.Injective z from
      σ.injective.comp Subtype.val_injective),hc]
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (show i ∈ D.image z by simp [he,R,hi])
  refine ⟨_,assigned_mem l a b j (mem_filter.mp hj).2,?_⟩
  change (σ j.val).1 = b at hi
  simpa [M,minor,matrix,Degree.assign,offer,hi,(mem_filter.mp hj).2,evalRow,z] using hn j.val

end Failure
end
end Cascade
