module

public import Frucht.Recover

@[expose] public section

namespace Frucht

universe u

variable {G : Type u} [Group G] [Finite G]

/-- R16: fixing each ring setwise fixes each arc gadget setwise and each spine vertex pointwise. -/
theorem cayley_fix_gadget_spine (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (hf : ∀ g, cayleyRingPerm h f g = g) (g : G) (i : Fin (genCount G)) :
    f '' arcGadget g i = arcGadget g i ∧
      ∀ j : Fin (i.val + 2), f (.spine g ⟨i, j⟩) = .spine g ⟨i, j⟩ := by
  refine ⟨by simpa only [hf] using cayley_image_arcGadget h f g i, ?_⟩
  have he : f '' arcSpine g i = arcSpine g i := by
    simpa only [hf] using cayley_image_arcSpine_tail h f g i
  have fixPos (n : ℕ) (hn : n < i.val + 2) :
      f (.spine g ⟨i, ⟨n, hn⟩⟩) = .spine g ⟨i, ⟨n, hn⟩⟩ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact cayley_map_arc_first h f he
      | succ n =>
        let j : Fin (i.val + 2) := ⟨n, by omega⟩
        let k : Fin (i.val + 2) := ⟨n + 1, hn⟩
        have hj : f (.spine g ⟨i, j⟩) = .spine g ⟨i, j⟩ :=
          ih n (by omega) j.isLt
        have hm : f (.spine g ⟨i, k⟩) ∈ arcSpine g i := he ▸ ⟨_, ⟨k, rfl⟩, rfl⟩
        obtain ⟨l, hl⟩ := hm
        change BuildVertex.spine g ⟨i, l⟩ = f (.spine g ⟨i, k⟩) at hl
        have ha : (cayleyBuild G).Adj (.spine g ⟨i, j⟩) (.spine g ⟨i, k⟩) :=
          ⟨rfl, rfl, Or.inl rfl⟩
        have ha' := f.map_adj_iff.mpr ha
        rw [hj, ← hl] at ha'
        change g = g ∧ i = i ∧ (n + 1 = l.val ∨ l.val + 1 = n) at ha'
        rcases ha'.2.2 with hnext | hprev
        · have hkl : k = l := Fin.ext hnext
          exact hl.symm.trans (congrArg (fun x => BuildVertex.spine g ⟨i, x⟩) hkl.symm)
        · have hfix : f (.spine g ⟨i, l⟩) = .spine g ⟨i, l⟩ :=
            ih l.val (by omega) l.isLt
          have hp := (BuildVertex.spine.inj (f.injective (hl.symm.trans hfix.symm))).2
          have hn' : n + 1 = l.val := congrArg (fun p : ArcPoint (genCount G) => p.2.val) hp
          omega
  exact fun j => fixPos j.val j.isLt

/-- R17: a graph automorphism fixing each ring setwise is the identity. -/
theorem cayley_eq_one_of_fix_rings (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (hf : ∀ g, cayleyRingPerm h f g = g) : f = 1 := by
  have endPorts (g : G) (i : Fin (genCount G)) :=
    cayley_map_arc_endPorts h f (g := g) (a := g) (i := i) (by
      simpa only [hf] using cayley_image_arcSpine_tail h f g i)
  have fixSpine (g : G) (p : ArcPoint (genCount G)) : f (.spine g p) = .spine g p :=
    (cayley_fix_gadget_spine h f hf g p.1).2 p.2
  apply RelIso.ext
  intro v
  change f v = v
  cases v with
  | port g p =>
    obtain ⟨i, b⟩ := p
    cases b
    · exact (endPorts g i).1
    · simpa only [mul_assoc, inv_mul_cancel, mul_one] using
        (endPorts (g * (genEquiv G i).val⁻¹) i).2
  | spine g p => exact fixSpine g p
  | mark g p z =>
    have hr := cayley_map_attachment_root h f (fixSpine g p)
    let e := cayleyMarkerCopyIso h g p
    obtain ⟨w, _, hw⟩ := marker_copy_iso_existsUnique e e
    have he : cayleyMarkerRestrict f hr = (1 : cayleyMarkerCopy g p ≃g cayleyMarkerCopy g p) := by
      refine (hw _ ?_).trans (hw 1 rfl).symm
      simpa only [e, cayleyMarkerCopyIso_symm_root] using cayleyMarkerRestrict_root f hr
    have hz := congrArg (fun t : cayleyMarkerCopy g p ≃g cayleyMarkerCopy g p =>
      (t (e.symm z)).val) he
    change (cayleyMarkerRestrict f hr (e.symm z)).val = (e.symm z).val at hz
    simpa only [cayleyMarkerRestrict_val, e, cayleyMarkerCopyIso_symm_val] using hz

#print axioms cayley_fix_gadget_spine
#print axioms cayley_eq_one_of_fix_rings

end Frucht
