module

public import GeneralPosition.Grouped
public import GeneralPosition.Isolate

@[expose] public section

open Finset
namespace Cascade.Failure
open Generic
noncomputable section
variable {d r k : ℕ} {f : Failure d r k} {J : Finset f.Slot}
    (p : Params f.Slot ↥f.U) (V : ↥(Jᶜ) → f.Slot → ℝ)
    (g : ↥(Jᶜ) ↪ f.Slot) (c : ↥f.U → ↥(Jᶜ)) (b : Fin r)
    (A : Finset ↥f.U)

def recolour : Params f.Slot ↥f.U :=
  (fun i => if i.1 = b then ∑ x ∈ A, evalRow J p x i • p.1 (g (c x)) else p.1 i,
    fun u => V (c u))

variable {p V g c b A} (hv : ∀ k i, ∑ j ∈ Jᶜ, V k j * p.1 (g i) j =
    if i = k then 1 else 0)
include hv in
theorem recolour_eval (i : f.Slot) (hi : i.1 = b) (u : ↥f.U) :
    evalRow J (recolour p V g c b A) u i =
      ∑ x ∈ A, if c x = c u then evalRow J p x i else 0 := by
  simp only [evalRow,recolour,ite_eq_left hi,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_left_comm (V (c u) _) (∑ j ∈ Jᶜ, p.2 x j * p.1 i j),← mul_sum,hv]
  simp [mul_ite]

variable {t : ↥f.U}
include hv in
theorem recolour_same (hi : Set.InjOn c ↑(insert t A)) (u) (hu : u ∈ A)
    (i : f.Slot) (hb : i.1 = b) :
    evalRow J p u i = evalRow J (recolour p V g c b A) u i := by
  rw [recolour_eval hv i hb,sum_eq_single_of_mem u hu]
  · simp
  intro x hx hne
  exact ite_eq_right (fun he => hne (hi (mem_insert_of_mem hx) (mem_insert_of_mem hu) he))

variable [Fintype ↥f.U] {F : Order J ↥f.U → Signs J (Fin r)}
include hv in
theorem recolour_cover (hf : Filled F b) (hA : A.card = rowRank (f.A b)) (hnt : t ∉ A) (hi : Set.InjOn c ↑(insert t A))
    {B : Finset ↥f.U} {u : ↥f.U} (hu : c u = c t)
    (hn : group F u b B (recolour p V g c b A) ≠ 0) :
    t ∉ B ∧ ∀ x ∈ insert t A, ∃ y ∈ insert u B, c y = c x := by
  obtain ⟨_,_,hB,l,a,ha,hd⟩ := group_witness hf hn
  have hsub (y) (hy : y ∈ B) : c y ∈ A.image c := by
    by_contra h
    rw [← ha] at hy
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    change c (l (some j)) ∉ A.image c at h
    apply hd
    apply Matrix.det_eq_zero_of_column_eq_zero j.val
    intro i
    by_cases he : i.1 = b
    · have hz : evalRow J (recolour p V g c b A) (l (some j)) i = 0 := by
        rw [recolour_eval hv i he]
        exact sum_eq_zero fun x hx => ite_eq_right (fun hh => h (mem_image.mpr ⟨x,hx,hh⟩))
      simpa [minor,matrix,Degree.assign,offer,(mem_filter.mp hj).2,he,evalRow] using hz
    simp [minor,matrix,Degree.assign,offer,(mem_filter.mp hj).2,he]
  have hin : Set.InjOn c ↑B := by
    rw [← ha]
    intro x hx y hy he
    exact assigned_distinct l a b hd hx hy (by intro i _; simp [evalRow,recolour,he])
  have hmiss : t ∉ B := by
    intro ht
    obtain ⟨x,hx,he⟩ := mem_image.mp (hsub t ht)
    exact hnt ((hi (mem_insert_of_mem hx) (mem_insert_self ..) he) ▸ hx)
  refine ⟨hmiss,fun x hx => ?_⟩
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨u,mem_insert_self ..,hu⟩
  by_cases hs : A.card ≤ B.card
  · have he : B.image c = A.image c := eq_of_subset_of_card_le (image_subset_iff.mpr hsub)
      (by rw [card_image_of_injOn hin]; exact card_image_le.trans hs)
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem c hx : c x ∈ B.image c)
    exact ⟨y,mem_insert_of_mem hy,hy'⟩
  omega

include hv in
theorem single_bound (hf : Filled F b)
    (hb : ∀ q : Params f.Slot ↥f.U, ∀ i,
      ∑ u, total Sigma.fst F u q * evalRow J (p.1,q.2) u (g i) = 0)
    (hc : ∀ u, u ≠ t → p.2 u = V (c u))
    (hn : group F t b A p ≠ 0) (hs : (A ∩ singles (univ.erase t) c).Nonempty) :
    (singles (univ.erase t) c).card ≤ (rowRank (f.A b)+1).choose 2 := by
  classical
  by_contra! h
  obtain ⟨hnt,hcir,hA,_⟩ := group_witness hf hn
  have hsize : (insert t A).card = rowRank (f.A b)+1 := by
    rw [card_insert_of_notMem hnt,hA]
  obtain ⟨c',hi,he,hiso⟩ := (f.uniform_labels b univ).isolate
    (subset_univ _) hcir (mem_insert_self t A)
    (show (insert t A ∩ singles (univ.erase t) c).Nonempty from
      hs.mono (inter_subset_inter_right (subset_insert _ _))) (by rwa [hsize])
  let q := recolour p V g c' b A
  have huniq (u) (hu : c' u = c' t) (B) (hB : group F u b B q ≠ 0) :
      u = t ∧ B = A := by
    obtain ⟨ht,hh⟩ := recolour_cover hv hf hA hnt hi hu hB
    have heq := hiso _ (subset_univ _) (group_witness hf hB).2.1 hh
    have hut : u = t := by
      have hm : t ∈ insert u B := heq.symm ▸ mem_insert_self ..
      exact ((mem_insert.mp hm).resolve_right ht).symm
    subst u
    exact ⟨rfl,by simpa [ht,hnt] using congrArg (fun s : Finset ↥f.U => s.erase t) heq⟩
  have hz : total Sigma.fst F t q = 0 := by
    have hsum := hb q (c' t)
    rw [sum_eq_single_of_mem t (mem_univ _) ?_] at hsum
    · simpa [evalRow,q,recolour,hv] using hsum
    intro u _ hne
    by_cases hu : c' u = c' t
    · have hh : total Sigma.fst F u q = 0 := by
        rw [← groups_sum F u b]
        exact sum_eq_zero fun B _ => by_contra fun hB => hne (huniq u hu B hB).1
      rw [hh,zero_mul]
    simp [evalRow,q,recolour,hv,Ne.symm hu]
  obtain ⟨B,hne,hB⟩ := group_move hf hn hz
    (by intro i hi; simp [q,recolour,hi])
    (by intro u hut hua; simp [q,recolour,hc u hut,he u (by simp [hut,hua])])
    (recolour_same hv hi)
  exact hne (huniq t rfl B hB).2

end
end Cascade.Failure
