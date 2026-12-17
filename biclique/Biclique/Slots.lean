module
public import Biclique.Swap
@[expose] public section
namespace Biclique.Permutation
open Finset Equiv
open scoped Classical
variable {G V K : Type} [Fintype G]

/-- Match two finite sets of slots by their type and an extra membership bit. -/
theorem match_subset (a : G → K) (S T : Finset G)
    (same : ∀ t, (S.filter fun g => a g = t).card = (T.filter fun g => a g = t).card) :
    ∃ p ∈ typed a a, S.image p = T := by
  let key := fun (U : Finset G) (g : G) => (a g, g ∈ U)
  have fiber (z : K × Prop) : Fintype.card {g // key S g = z} =
      Fintype.card {g // key T g = z} := by
    obtain ⟨t,P⟩ := z
    rw [Fintype.card_subtype,Fintype.card_subtype]
    by_cases h : P
    · have e (U : Finset G) :
          (univ.filter fun g => key U g = (t,P)) = (U.filter fun g => a g = t) := by
        ext g
        simp [key,h,and_comm]
      rw [e,e,same]
    · let Y := univ.filter fun g => a g = t
      have e (U : Finset G) : (univ.filter fun g => key U g = (t,P)).card +
          (U.filter fun g => a g = t).card = Y.card := by
        have e₁ : (univ.filter fun g => key U g = (t,P)) = Y.filter fun g => g ∉ U := by
          ext g; simp [Y,key,h]
        have e₂ : (U.filter fun g => a g = t) = Y.filter fun g => g ∈ U := by
          ext g; simp [Y,and_comm]
        rw [e₁,e₂,add_comm]
        exact card_filter_add_card_filter_not _
      have es := e S
      rw [same] at es
      exact Nat.add_right_cancel (es.trans (e T).symm)
  let f := fun z => Fintype.equivOfCardEq (fiber z)
  let p := ofFiberEquiv (f := key S) (g := key T) f
  have e (x : G) : a (p x) = a x ∧ (p x ∈ T) = (x ∈ S) :=
    Prod.mk.inj (ofFiberEquiv_map (f := key S) (g := key T) f x)
  refine ⟨p,by simp only [typed,mem_filter,mem_univ,true_and]; exact fun x => (e x).1,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  rw [(e x).2]
  exact ⟨fun h => by obtain ⟨z,hz,e⟩ := mem_image.mp h; exact p.injective e ▸ hz,mem_image_of_mem _⟩

/-- Match the kind fibers of the disjoint union of the boards' slots to
the group pool. A board can apply its own type-preserving permutation. -/
theorem slots (a : G → K) (x : Finset V) (S : V → Finset G)
    (balance : ∀ t, ∑ v ∈ x, ((S v).filter fun g => a g = t).card =
      (univ.filter fun g => a g = t).card) :
    ∃ p : V → (G ≃ G), (∀ v, p v ∈ typed a a) ∧
      ∀ g, ∃! v, v ∈ x ∧ g ∈ (S v).image (p v) := by
  let Z := x.sigma (α := fun _ => G) S
  let k := fun z : ↥Z => a z.val.2
  have fiber (t : K) : Fintype.card {z // k z = t} = Fintype.card {g // a g = t} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    change (Z.attach.filter fun z => a z.val.2 = t).card = _
    rw [filter_attach (fun z : Σ _ : V, G => a z.2 = t),card_map,card_attach]
    unfold Z
    rw [filter_sigma,card_sigma]
    exact balance t
  let f := fun t => Fintype.equivOfCardEq (fiber t)
  let q := ofFiberEquiv (f := k) (g := a) f
  have eq (z : ↥Z) : a (q z) = a z.val.2 := ofFiberEquiv_map (f := k) (g := a) f z
  let owner := fun g => (q.symm g).val.1
  let T := fun v => univ.filter fun g => owner g = v
  have exist (v : V) : ∃ p ∈ typed a a, v ∈ x → (S v).image p = T v := by
    by_cases hv : v ∈ x
    case neg => exact ⟨Equiv.refl _,by simp [typed],fun h => (hv h).elim⟩
    suffices ∀ t, ((S v).filter fun g => a g = t).card = ((T v).filter fun g => a g = t).card by
      obtain ⟨p,hp,e⟩ := match_subset a _ _ this
      exact ⟨p,hp,fun _ => e⟩
    intro t
    let z := fun g (hg : g ∈ (S v).filter fun h => a h = t) =>
      (⟨⟨v,g⟩,mem_sigma.mpr ⟨hv,(mem_filter.mp hg).1⟩⟩ : ↥Z)
    refine card_bij (fun g hg => q (z g hg)) ?_ ?_ ?_
    · intro g hg
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(eq _).trans (mem_filter.mp hg).2⟩
      unfold owner
      rw [q.symm_apply_apply]
    · intro g hg h hh e
      exact congrArg (fun i : ↥Z => i.val.2) (q.injective e)
    · intro g hg
      obtain ⟨hg,e⟩ := mem_filter.mp hg
      have o := (mem_filter.mp hg).2
      revert o
      generalize hu : q.symm g = u
      intro o
      unfold owner at o
      rw [hu] at o
      obtain ⟨⟨w,b⟩,hb⟩ := u
      change w = v at o
      subst w
      have m := eq ⟨⟨v,b⟩,hb⟩
      have e' := q.symm_apply_eq.mp hu
      rw [← e',e] at m
      exact ⟨b,mem_filter.mpr ⟨(mem_sigma.mp hb).2,m.symm⟩,e'.symm⟩
  choose p hp h using exist
  refine ⟨p,hp,fun g => ?_⟩
  have o : owner g ∈ x := (mem_sigma.mp (q.symm g).property).1
  refine ⟨owner g,⟨o,?_⟩,?_⟩
  · rw [h _ o]; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · rintro v ⟨hv,hm⟩
    rw [h v hv] at hm
    exact (mem_filter.mp hm).2.symm
end Biclique.Permutation
