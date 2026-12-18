module

public import EF.Weight
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open Finset
namespace EF
variable {n r t u a : ℕ} {F : Family n}

theorem Shape.cross (hs : Shape r t a F) (ht : t ≤ n) : Cross t (fun _ : Fin r => F) := by
  obtain ⟨C,hc,rfl⟩ := hs
  apply (cross_iff ht _).mpr
  simp only [dual_omissions]
  apply balls_union
  have h := card_finset_fin_le C
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hc]
  omega

theorem Shape.weight {R : Type} [CommSemiring R] (hs : Shape r t a F) (w : R) :
    EF.weight w (dual F) = single w r n t a := by
  obtain ⟨C,hc,rfl⟩ := hs
  rw [dual_omissions,weight_ball,hc,single,Nat.sub_add_eq]

theorem Shape.card (hs : Shape r t a F) : F.card = single (1 : ℕ) r n t a := by
  simpa using hs.weight (1 : ℕ)

theorem single_attainment (hr : 0 < r) (ht : t ≤ n) :
    ∃ F : Family n, Cross t (fun _ : Fin r => F) ∧ F.card = D r n t := by
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (range ((n-t)/r+1)) ⟨0,by simp⟩
    (single (1 : ℕ) r n t)
  have hb := (Nat.le_div_iff_mul_le hr).mp (Nat.lt_succ_iff.mp (mem_range.mp ha))
  rw [Nat.mul_comm] at hb
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq
    (show t+r*a ≤ (univ : PointSet n).card by simp only [card_univ,Fintype.card_fin]; omega)
  have hs : Shape r t a (omissions C a) := ⟨C,hc,rfl⟩
  exact ⟨_,hs.cross ht,hs.card.trans he.symm⟩

/-- Up to the first full group, one witness for each label of a putative
oversized support fits into a transversal. Repetitions fill unused slots. -/
theorem small_support (hu : u < r) (h : UnionBound u (fun _ : Fin r => F)) :
    (F.biUnion id).card ≤ u := by
  by_contra! hbig
  obtain ⟨W,hw,hwc⟩ := exists_subset_card_eq (show u+1 ≤ (F.biUnion id).card from hbig)
  have hmem (x : W) : ∃ X ∈ F, x.val ∈ X := mem_biUnion.mp (hw x.property)
  choose X hx hm using hmem
  have hc : Fintype.card W = u+1 := by simp [hwc]
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card (Fin r) by rw [Fintype.card_fin]; omega)
  let f := Function.invFun e
  have hf : Function.Surjective f := (Function.leftInverse_invFun e.injective).surjective
  have sub : W ⊆ univ.biUnion (fun i => X (f i)) := by
    intro x hxx
    obtain ⟨i,hi⟩ := hf ⟨x,hxx⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [hi]; exact hm _⟩
  have := (card_le_card sub).trans (h _ fun i => hx _)
  omega

theorem small_single (ht : t ≤ n) (hu : n-t < r) (h : Cross t (fun _ : Fin r => F)) :
    F.card ≤ D r n t ∧
    (F.card = D r n t ↔ ∃ a, r*a ≤ n-t ∧ single (1 : ℕ) r n t a = D r n t ∧ Shape r t a F) := by
  have hb := small_support hu ((cross_iff ht _).mp h)
  obtain ⟨W,hs,_,hw⟩ := exists_subsuperset_card_eq
    (subset_univ ((dual F).biUnion id)) hb (by simp)
  have sub : dual F ⊆ W.powerset := by
    intro X hx
    exact mem_powerset.mpr fun x hxx => hs (mem_biUnion.mpr ⟨X,hx,hxx⟩)
  have hd : D r n t = 2^(n-t) := by
    simp [D,Nat.div_eq_of_lt hu,single,S]
  have hc : W.powerset.card = D r n t := by rw [card_powerset,hw,hd]
  refine ⟨by simpa only [card_dual,hc] using card_le_card sub, ?_⟩
  constructor
  · intro he
    have eq := eq_of_subset_of_card_le sub (by rw [hc,card_dual,he])
    refine ⟨0,by simp,by simp [hd,single,S], Wᶜ, ?_, ?_⟩
    · rw [card_compl,Fintype.card_fin,hw]; simp [Nat.sub_sub_self ht]
    · rw [← dual_dual F,eq]
      ext X
      simp only [mem_dual,mem_powerset,omissions,mem_filter,mem_univ,true_and,
        Nat.le_zero,card_eq_zero,sdiff_eq_empty_iff_subset]
      simp only [Finset.subset_iff, mem_compl]
      exact ⟨fun h x hx => by by_contra hn; exact hx (h hn),
        fun h x hx => by by_contra hn; exact hx (h hn)⟩
  · rintro ⟨a,_,he,hs⟩
    exact hs.card.trans he
end EF
