module

public import GeneralPosition.Paths

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

def labelsOf (D : Finset (Point d)) := D.subtype (· ∈ f.U)

theorem labels_card (D : Finset (Point d)) :
    (f.labelsOf D).card ≤ D.card :=
  card_le_card_of_injOn Subtype.val (fun _ h => (mem_subtype.mp h)) Subtype.val_injective.injOn

theorem input_of_circuit (i : Fin r) {A : Finset ↥f.U} (hc : Circuit (f.vectors f.data i) A) :
    Row.Input f.x (f.support i) (A.map (Function.Embedding.subtype _)) := by
  classical
  let e := Function.Embedding.subtype (· ∈ f.U)
  suffices hh : Circuit (f.projected i) (A.map e) by
    exact (congrArg (fun T : Set (Point d) => Circuit
      (fun y => (vectorSpan ℝ T).mkQ (y - f.x)) (A.map e)) (f.coe_support i)).mpr hh
  obtain ⟨ha,w,hp,he⟩ := hc
  let v := Function.extend e w (fun _ => 0)
  have hv (y) : v (e y) = w y := e.injective.extend_apply _ _ _
  refine ⟨by rw [card_map];exact ha,v,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    rw [hv];exact hp z hz
  rw [sum_map]
  simp_rw [hv]
  exact he

theorem unblocked (i : Fin r) : f.Unblocked ∅ i := by
  obtain ⟨A,ha,hc⟩ := f.circuit i
  refine ⟨A,by simpa,?_⟩
  exact (congrArg (fun T : Set (Point d) => Circuit
    (fun y => (vectorSpan ℝ T).mkQ (y - f.x)) A) (f.coe_support i)).mpr hc

theorem blocked {D : Finset (Point d)} {i : Fin r} (h : ¬ f.Unblocked D i) :
    f.Blocker i (f.labelsOf D) := by
  classical
  intro A hc
  by_contra! hn
  apply h
  refine ⟨_,?_,f.input_of_circuit i hc⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
  exact mem_sdiff.mpr ⟨by change u.val ∈ f.pool; simp [pool],
    fun h => hn u hu (mem_subtype.mpr h)⟩

theorem sparse (D : Finset (Point d)) (q u : ℕ) (hu : 1 ≤ u) (hd : D.card ≤ u)
    (hm : q*u ≤ transverse f.X f.x) (hs : q+u ≤ transverse f.X f.x)
    (J : Finset (Fin r)) (hj : ∀ i ∈ J, f.rank i ≤ q ∧ ¬ f.Unblocked D i) :
    J.card < u := by
  classical
  by_contra! hn
  obtain ⟨I,hi,hc⟩ := exists_subset_card_eq hn
  have hsum : ∑ i ∈ I, rowRank (f.A i) ≤ transverse f.X f.x := by
    apply le_trans (sum_le_sum (s := I) (g := fun _ => q)
      (fun i h => (hj i (hi h)).1))
    rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hm
  let R := f.labelsOf D
  have hR : R.card ≤ u := (f.labels_card D).trans hd
  have ht : ∃ t : ↥f.U, (R.erase t).card < u := by
    by_cases h : R.Nonempty
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,by rw [card_erase_of_mem ht];omega⟩
    obtain ⟨t,ht⟩ := f.unused_nonempty
    exact ⟨⟨t,ht⟩,by rw [not_nonempty_iff_eq_empty.mp h];simp;omega⟩
  obtain ⟨t,ht⟩ := ht
  obtain ⟨v,hv⟩ := f.blockers I hsum (fun _ => R)
    (fun i h => f.blocked (hj i (hi h)).2)
    (fun i h => (Nat.add_le_add hR (hj i (hi h)).1).trans (by rwa [add_comm])) t
  have he : I.attach.image v ⊆ R.erase t := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨(hv j).2,(hv j).1⟩
  have := card_le_card he
  rw [card_image_of_injective _ v.injective,card_attach,hc] at this
  omega

end
end Cascade.Failure
