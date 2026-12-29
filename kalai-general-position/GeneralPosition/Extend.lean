module

public import GeneralPosition.FrameLayer

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k c q l m n : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L : Family d r}

theorem Cut.promote (h : f.Cut J Y I Z c) (h7 : 7 ≤ c)
    (hD : 0 < transverse f.X f.x) (h1 : 1 ≤ l) (hq : l+1 ≤ q)
    (layer : f.Layer (J \ I) Z q l n m)
    (he : (8*(5*transverse f.X f.x*2^q))^2*(9*m) ≤ c*(n*m)^2)
    {p : ℕ} (hp : ∀ w : ℕ, c*(n*m) ≤ 16*w^2 → p ≤ w) :
    f.Layer J Y q (l+1) I.card p := by
  obtain ⟨N,B,obj,hN,hB,hb,hobj⟩ := layer.exists_set
  obtain ⟨M,hM,hsub,hs,hh⟩ := h.extend N hN
  have hle (i) (hi : i ∈ I) : p ≤ (f.winners J Y M q (l+1) i).card := by
    apply hp
    rw [← hB] at he ⊢
    exact hop hN (fun h => (mem_sdiff.mp h).2 hi) hsub sdiff_subset (h.sub hi) hs
      (hh i hi).1 (hh i hi).2 h7 hD h1 hq hb hobj he
  choose! W hw hc using fun i hi => exists_subset_card_eq (hle i hi)
  have hW (i) (hi : i ∈ I) : W i ⊆ M i := (hw i hi).trans (filter_subset ..)
  have hsep : (I : Set (Fin r)).PairwiseDisjoint W :=
    fun i hi j hj hn => (hM.sep (h.sub hi) (h.sub hj) hn).mono (hW i hi) (hW j hj)
  let A := I.biUnion W
  have : Nonempty (Fin r) := ⟨f.row_positive.choose⟩
  choose! src hsrc hmem using fun y (hy : y ∈ A) => mem_biUnion.mp hy
  let obj' := fun y => ({Sum.inl (src y)} : Resources d r)
  refine ⟨M,A,obj',hM,?_,?_,?_⟩
  · unfold A
    rw [card_biUnion hsep,← smul_eq_mul,← sum_const]
    exact sum_congr rfl hc
  · intro y hy
    exact ⟨singleton_nonempty _,by simp [obj'],
      (mem_filter.mp (hw _ (hsrc y hy) (hmem y hy))).2⟩
  intro z
  by_cases hz : ∃ y ∈ A, z ∈ obj' y
  · obtain ⟨y,hy,hz⟩ := hz
    suffices A.filter (fun x => z ∈ obj' x) ⊆ W (src y) from
      (card_le_card this).trans ((hc _ (hsrc y hy)).trans_le (by omega))
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have he' : src x = src y := Sum.inl.inj
      ((mem_singleton.mp he).symm.trans (mem_singleton.mp hz))
    rw [← he']
    exact hmem x hx
  have hempty : A.filter (fun x => z ∈ obj' x) = ∅ := eq_empty_of_forall_notMem
    fun x hx => hz ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [hempty,card_empty]
  omega

theorem Layer.finish (h : f.Layer J Y q l n m) :
    n*m ≤ (f.strict J Y).card := by
  obtain ⟨L,B,obj,hL,hB,hrob,_⟩ := h.exists_set
  rw [← hB]
  apply card_le_card
  intro u hu
  obtain ⟨_,hg,_⟩ := (hrob u hu).2.2 ∅ (by simp) (by simp)
  exact hg.strict hL

end
end Cascade.Failure
