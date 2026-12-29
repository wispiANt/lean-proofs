module

public import GeneralPosition.Excess
public import GeneralPosition.Generic

@[expose] public section

namespace Cascade.Failure
open Module Matrix Generic Set
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

abbrev Slot := Σ i : Fin r, Fin (rowRank (f.A i))

theorem slot_count : Fintype.card f.Slot = ∑ i, rowRank (f.A i) := by
  simp [Slot,Fintype.card_sigma]

theorem fibre_count (i : Fin r) :
    Fintype.card {s : f.Slot // s.1 = i} = rowRank (f.A i) := by
  let e : Fin (rowRank (f.A i)) ≃ {s : f.Slot // s.1 = i} :=
    Equiv.ofBijective (fun j => ⟨⟨i,j⟩,rfl⟩) (by
      constructor
      · intro a b h
        simpa using h
      · rintro ⟨⟨b,j⟩,rfl : b = i⟩
        exact ⟨j,rfl⟩)
  rw [← Fintype.card_congr e,Fintype.card_fin]

theorem frame_exists : ∃ J : Finset f.Slot, Jᶜ.card = transverse f.X f.x ∧
    J.card+1 = f.U.ncard := by
  have h := f.excess
  obtain ⟨S,_,he⟩ := Finset.exists_subset_card_eq
    (show transverse f.X f.x ≤ (Finset.univ : Finset f.Slot).card by
      rw [Finset.card_univ,f.slot_count]; exact h.le)
  exact ⟨Sᶜ,by simpa,by rw [Finset.card_compl,he,f.slot_count,f.count]⟩

theorem vdim : finrank ℝ f.V = transverse f.X f.x := by
  have h := f.H.finrank_quotient_add_finrank
  rw [show finrank ℝ (Point d) = d by simp [Point]] at h
  exact Nat.eq_sub_of_add_eq h

def rowCoords (i : Fin r) : f.E i ≃ₗ[ℝ] (Fin (rowRank (f.A i)) → ℝ) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_pi,Fintype.card_fin]; exact (f.pack.supp i).rank)

variable {f} {J : Finset f.Slot} (e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ))

def slice (p : Params f.Slot ↥f.U) (J : Finset f.Slot) (i : Fin r) :
    Matrix (Fin (rowRank (f.A i))) ↥(Jᶜ) ℝ :=
  Matrix.of fun a j => p.1 ⟨i,a⟩ j.val

def decode (p : Params f.Slot ↥f.U) : Data f.V ↥f.U f.E :=
  (fun i => LinearMap.toContinuousLinearMap
    ((f.rowCoords i).symm.toLinearMap.comp ((toLin' (slice p J i)).comp e.toLinearMap)),
    fun l => e.symm (fun j => p.2 l j.val))

theorem decoded (p : Params f.Slot ↥f.U) (i : Fin r) (x : f.V) :
    f.rowCoords i ((decode e p).1 i x) = slice p J i *ᵥ e x :=
  (f.rowCoords i).apply_symm_apply _

theorem decode_onto : Function.Surjective (decode e) := by
  intro q
  let M := fun i => Matrix.toLin'.symm ((f.rowCoords i).toLinearMap.comp
    ((q.1 i).toLinearMap.comp e.symm.toLinearMap))
  let p : Params f.Slot ↥f.U :=
    (fun s j => if h : j ∈ Jᶜ then M s.1 s.2 ⟨j,h⟩ else 0,
     fun l j => if h : j ∈ Jᶜ then e (q.2 l) ⟨j,h⟩ else 0)
  refine ⟨p,Prod.ext ?_ ?_⟩
  · funext i
    apply ContinuousLinearMap.ext
    intro x
    apply (f.rowCoords i).injective
    have he : slice p J i = M i := by ext a j; simp [slice,p]
    rw [decoded,he]
    change Matrix.toLin' (M i) (e x) = _
    simp [M]
  · funext l
    apply e.injective
    change e (e.symm _) = _
    rw [e.apply_symm_apply]
    funext j
    simp [p,j.property]

theorem decode_continuous : Continuous (decode e) := by
  let _ := f.finite.fintype
  let L : Params f.Slot ↥f.U →ₗ[ℝ] Data f.V ↥f.U f.E :=
    { toFun := decode e
      map_add' := by
        intro p q
        apply Prod.ext
        · funext i
          apply ContinuousLinearMap.ext
          intro x
          apply (f.rowCoords i).injective
          change f.rowCoords i ((decode e (p+q)).1 i x) =
            f.rowCoords i ((decode e p).1 i x + (decode e q).1 i x)
          rw [decoded,map_add,decoded,decoded]
          exact Matrix.add_mulVec _ _ _
        · funext l
          exact e.symm.map_add (fun j => p.2 l j.val) (fun j => q.2 l j.val)
      map_smul' := by
        intro a p
        apply Prod.ext
        · funext i
          apply ContinuousLinearMap.ext
          intro x
          apply (f.rowCoords i).injective
          change f.rowCoords i ((decode e (a • p)).1 i x) = f.rowCoords i (a • (decode e p).1 i x)
          rw [decoded,map_smul,decoded]
          exact Matrix.smul_mulVec a (slice p J i) (e x)
        · funext l
          exact e.symm.map_smul a (fun j => p.2 l j.val) }
  exact L.continuous_of_finiteDimensional

theorem generic_near (he : Jᶜ.card = transverse f.X f.x)
    (s : Set (Data f.V ↥f.U f.E)) (hs : s ∈ nhds f.data) :
    ∃ p : Params f.Slot ↥f.U, decode e p ∈ s ∧ f.NoMotion (decode e p) ∧
      Complete J Sigma.fst p := by
  classical
  let _ := f.finite.fintype
  let _ : Nonempty (Fin r) := ⟨⟨0,by have := f.hr; omega⟩⟩
  have h := dense_complete (L := ↥f.U) J Sigma.fst (fun i => by
    rw [f.fibre_count,he]; exact (f.rank_lt i).le)
  obtain ⟨p,hp⟩ := decode_onto e f.data
  have hn := (decode_continuous e).continuousAt (x := p)
  rw [ContinuousAt,hp] at hn
  obtain ⟨q,⟨hq,hm⟩,hc⟩ := mem_closure_iff_nhds.mp (h p) _
    (hn (Filter.inter_mem hs f.stable_no_motion))
  exact ⟨q,hq,hm,hc⟩

end
end Cascade.Failure
