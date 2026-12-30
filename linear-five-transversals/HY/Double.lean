module

public import HY.Swap

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V T A B : Finset α}
  {E : Finset (Finset α)} {x y z : α}

theorem common_edge_unique (l : Linear E) (ha : A ∈ E) (hb : B ∈ E)
    (ne : x ≠ y) (xa : x ∈ A) (xb : x ∈ B) (ya : y ∈ A) (yb : y ∈ B) : A = B := by
  by_contra ab
  exact ne (card_le_one_iff.mp (l A ha B hb ab) (mem_inter.mpr ⟨xa,xb⟩)
    (mem_inter.mpr ⟨ya,yb⟩))

theorem private_exists (t : Minimum V E T) (hx : x ∈ T) :
    ∃ e ∈ E, x ∈ e ∧ ∀ v ∈ T, v ∈ e → v = x := by
  by_contra! no
  have hit : Hits E (T.erase x) := by
    intro e he
    obtain ⟨v,hv,ve⟩ := t.2.1 e he
    by_cases eq : v = x
    · subst v
      obtain ⟨u,hu,ue,ne⟩ := no e he ve
      exact ⟨u,mem_erase.mpr ⟨ne,hu⟩,ue⟩
    exact ⟨v,mem_erase.mpr ⟨eq,hv⟩,ve⟩
  have := tau_le (Subset.trans (erase_subset _ _) t.1) hit
  have := card_erase_add_one hx
  have := t.2.2
  omega

def Double (T e : Finset α) (x y : α) :=
  x ∈ e ∧ y ∈ e ∧ x ≠ y ∧ x ∈ T ∧ y ∈ T ∧ ∀ v ∈ T, v ∈ e → v = x ∨ v = y

/-- Without a double the meeting point would replace both owners. -/
theorem forced_double (h : Five V E) (l : Linear E) (t : Minimum V E T)
    (a : Light E T x A) (b : Light E T y B) (ne : x ≠ y)
    (za : z ∈ A) (zb : z ∈ B) : ∃! e, e ∈ E ∧ Double T e x y := by
  suffices ex : ∃ e ∈ E, Double T e x y by
    obtain ⟨e,he,d⟩ := ex
    exact ⟨e,⟨he,d⟩,fun f hf => common_edge_unique l hf.1 he ne hf.2.1 d.1 hf.2.2.1 d.2.1⟩
  by_contra! no
  let U := (T.erase x).erase y
  have hit : Hits E (insert z U) := by
    intro e he
    by_cases hz : z ∈ e
    · exact ⟨z,mem_insert_self _ _,hz⟩
    have ea : e ≠ A := fun eq => hz (eq.symm ▸ za)
    have eb : e ≠ B := fun eq => hz (eq.symm ▸ zb)
    obtain ⟨v,hv,ve⟩ := a.2.2.2.2 e (mem_erase.mpr ⟨ea,he⟩)
    obtain ⟨u,hu,ue⟩ := b.2.2.2.2 e (mem_erase.mpr ⟨eb,he⟩)
    by_cases vy : v = y
    · by_cases ux : u = x
      · subst v u
        by_contra! fail
        refine no e he ⟨ue,ve,ne,a.1,b.1,fun w hw we => ?_⟩
        by_cases wx : w = x
        · exact Or.inl wx
        by_cases wy : w = y
        · exact Or.inr wy
        exact (fail w (mem_insert_of_mem (mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,hw⟩⟩)) we).elim
      exact ⟨u,mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hu).1,
        mem_erase.mpr ⟨ux,(mem_erase.mp hu).2⟩⟩),ue⟩
    exact ⟨v,mem_insert_of_mem (mem_erase.mpr ⟨vy,hv⟩),ve⟩
  have sub : U ⊆ V := Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) t.1)
  have := tau_le (insert_subset ((h A a.2.1).1 za) sub) hit
  have := card_insert_le z U
  have eq : U.card + 1 = (T.erase x).card := card_erase_add_one (mem_erase.mpr ⟨ne.symm,b.1⟩)
  have := card_erase_add_one a.1
  have := t.2.2
  omega

end HenningYeo
