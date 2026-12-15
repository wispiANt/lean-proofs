module

public import BollobasScott.RankFourFull.Blocks

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset Reserve Hub
attribute [local instance] Block.fin
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

/- Strengthen Hub.packing from BollobasScott/RankFour.lean, retaining a
realization by disjoint update blocks for every parameter choice. -/
def BlockPacking (A U : Finset V) (M : Hypergraph V) :=
  ∀ p u : ℝ, 0 ≤ p → 2*p ≤ 1 → 0 ≤ u → u ≤ p →
    ∃ P : Law V, Realizes A P ∧ Neg P ∧
      (∀ i v, mass P i {v} = prob (if v ∈ U then u else p) i) ∧
      ∀ e ∈ M, ∃ x ∈ e ∩ A, ∃ y ∈ e ∩ A, x ≠ y ∧
        ∀ i, mass P i {x,y} = if i then 0 else 1-2*p

/-- Greedily choose two unused vertices of A in a previously unused edge of F.
Mark that edge and split the pair with probability 2p. -/
theorem block_packing [Fintype V] (F : Hypergraph V) (A : Finset V) :
    ∃ U ⊆ A, ∃ M ⊆ F, A.card = U.card + 2*M.card ∧
      Reserve.separated (F \ M) U ∧ BlockPacking A U M := by
  induction F using Finset.strongInductionOn generalizing A with
  | _ F ih =>
    by_cases h : Reserve.separated F A
    · refine ⟨A,Subset.rfl,∅,empty_subset _,by simp,by simpa using h,?_⟩
      intro p u hp hp' hu hu'
      let z v := if v ∈ A then u else p
      have hz (v : V) : z v ∈ Set.Icc (0 : ℝ) 1 := by
        unfold z; split <;> constructor <;> linarith
      refine ⟨independent z hz, realizes_independent z hz A, ?_,fun i v => by rw [independent_mass,prod_singleton],
        fun e he => (notMem_empty e he).elim⟩
      intro i e f hef
      rw [independent_mass,independent_mass,independent_mass,prod_union hef]
    unfold Reserve.separated at h
    push Not at h
    obtain ⟨e,he,hxy⟩ := h
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hxy
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    obtain ⟨ye,ya⟩ := mem_inter.mp hy
    have sub : ({x,y} : Finset V) ⊆ A := insert_subset xa (singleton_subset_iff.mpr ya)
    obtain ⟨U,hu,M,hm,hcard,hsep,hpack⟩ :=
      ih (F.erase e) (erase_ssubset he) (A \ {x,y})
    have hen : e ∉ M := fun hm' => notMem_erase _ _ (hm hm')
    refine ⟨U,hu.trans sdiff_subset,insert e M,insert_subset he (hm.trans (erase_subset _ _)),?_,?_,?_⟩
    · have h₂ := card_sdiff_add_card_eq_card sub
      rw [card_insert_of_notMem (by simpa using hne : x ∉ ({y} : Finset V)), card_singleton] at h₂
      rw [card_insert_of_notMem hen]
      omega
    · intro f hf
      obtain ⟨hf,hfn⟩ := mem_sdiff.mp hf
      simp only [mem_insert,not_or] at hfn
      exact hsep f (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hfn.1,hf⟩,hfn.2⟩)
    intro p u hp hp' hp₁ hp₂
    obtain ⟨P,real,hP,hmarg,hpair⟩ := hpack p u hp hp' hp₁ hp₂
    obtain ⟨Q,hQ⟩ := two_point P hne hp hp'
    have blk := realizes_pair real (show Disjoint ({x,y} : Finset V) (A \ {x,y}) from disjoint_sdiff_self_right)
      hne hp hp' hQ
    rw [union_sdiff_of_subset sub] at blk
    refine ⟨Q,blk,two_neg hP hp hp' hQ,?_,?_⟩
    · intro i v
      rw [hQ]
      by_cases hv : v ∈ ({x,y} : Finset V)
      · have hvu : v ∉ U := fun hv' => (mem_sdiff.mp (hu hv')).2 hv
        have hz : ({v} : Finset V) \ {x,y} = ∅ :=
          sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hv)
        rw [hz,mass_empty,one_mul,ite_eq_right hvu]
        rcases mem_insert.mp hv with rfl | h
        · simp [factor,hne.symm]
        · rw [mem_singleton.mp h]; simp [factor,hne]
      · have hdiff : ({v} : Finset V) \ {x,y} = {v} := by ext; simp; grind
        rw [hdiff,hmarg]
        simp only [mem_insert,mem_singleton,not_or] at hv
        simp [factor,Ne.symm hv.1,Ne.symm hv.2]
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · refine ⟨x,mem_inter.mpr ⟨xe,xa⟩,y,mem_inter.mpr ⟨ye,ya⟩,hne,fun i => ?_⟩
        rw [hQ]
        simp [factor]
      obtain ⟨v,hv,w,hw,vw,hvw⟩ := hpair f hf
      obtain ⟨fv,hv⟩ := mem_inter.mp hv
      obtain ⟨fw,hw⟩ := mem_inter.mp hw
      obtain ⟨av,hv⟩ := mem_sdiff.mp hv
      obtain ⟨aw,hw⟩ := mem_sdiff.mp hw
      refine ⟨v,mem_inter.mpr ⟨fv,av⟩,w,mem_inter.mpr ⟨fw,aw⟩,vw,fun i => ?_⟩
      simp only [mem_insert,mem_singleton,not_or] at hv hw
      have hdiff : ({v,w} : Finset V) \ {x,y} = {v,w} := by ext; simp; grind
      rw [hQ,hdiff,hvw]
      simp [factor,Ne.symm hv.1,Ne.symm hv.2,Ne.symm hw.1,Ne.symm hw.2]

end
end BollobasScott.RankFour.Full
