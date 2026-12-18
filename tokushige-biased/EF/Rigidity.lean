module

public import EF.Residue

@[expose] public section

open Finset
namespace EF
variable {n r t u : ℕ} {F : Family (n+1)} {A B C D' : PointSet n}

theorem proper_present (hd : Downward F) (hs : Right F)
    (ha : A ∈ absent F) (hb : B ⊂ A) : B ∈ present F := by
  obtain ⟨x,hx,hn⟩ := exists_of_ssubset hb
  have hh := hs _ (mem_absent.mp ha) _ (cast_in.mpr hx) (Fin.last n)
    (Fin.castSucc_lt_last x) (last_out _)
  apply mem_present.mpr
  apply hd _ hh
  exact insert_subset_insert _ (subset_erase.mpr ⟨map_subset_map.mpr hb.1,mt cast_in.mp hn⟩)

def ThinDifference (G H : Family n) :=
  ∀ A ∈ G, A ∉ H → ∀ B ∈ G, B ∉ H → ¬ A ⊂ B

theorem keep_thin (hd : Downward F) (hs : Right F)
    (P Q : PointSet n → Prop) [DecidablePred P] [DecidablePred Q] :
    ThinDifference (keep F P) (keep F Q) := by
  intro A _ hn B hb _ hab
  have ha : B ∈ absent F := (mem_union.mp hb).elim
    (fun h => hd.nested h) (fun h => (mem_filter.mp h).1)
  exact hn (mem_union.mpr (.inl (proper_present hd hs ha hab)))

/-- The extra block labels give a comparable pair even when the blocks
are not known to be nested. -/
theorem thin_caps {a b : ℕ} (hr : 3 ≤ r) (hc : C.card = t+r*a) (hd : D'.card = t+r*b)
    (h : ThinDifference (ball C a) (ball D' b)) : b ≤ a := by
  by_contra! lt
  have big : b-a+2 ≤ (D' \ C).card := by
    have h1 := card_inter_add_card_sdiff D' C
    have h2 : (D' ∩ C).card ≤ C.card := card_le_card inter_subset_right
    have h3 := Nat.mul_le_mul_right (b-a) hr
    rw [Nat.mul_sub r] at h3
    omega
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq big
  obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq (show b-a+1 ≤ S.card by omega)
  have sub : S ⊆ D' := hS.trans sdiff_subset
  have size : a ≤ (D' \ S).card := by
    rw [card_sdiff_of_subset sub]
    have := Nat.mul_le_mul_right b hr
    omega
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq size
  have good (V : PointSet n) (hv : V ⊆ S) (hv' : b-a+1 ≤ V.card) :
      P ∪ V ∈ ball C a ∧ P ∪ V ∉ ball D' b := by
    have dis : Disjoint P V := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hP h1)).2 (hv h2)
    have ss : P ∪ V ⊆ D' := union_subset (hP.trans sdiff_subset) (hv.trans sub)
    constructor
    · apply mem_ball.mpr
      rw [← hp]
      apply card_le_card
      intro x hx
      obtain ⟨hu,hc⟩ := mem_inter.mp hx
      exact (mem_union.mp hu).resolve_right fun h => (mem_sdiff.mp (hS (hv h))).2 hc
    rw [mem_ball,inter_eq_left.mpr ss,card_union_of_disjoint dis]
    omega
  obtain ⟨h1,h2⟩ := good T hT ht'.ge
  obtain ⟨h3,h4⟩ := good S Subset.rfl (by omega)
  apply h _ h1 h2 _ h3 h4
  refine ⟨union_subset_union_right hT,?_⟩
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
  intro hsub
  exact (mem_union.mp (hsub (mem_union.mpr (.inr hx)))).elim
    (fun h => (mem_sdiff.mp (hP h)).2 hx) hn

theorem distinguishing {a : ℕ} (hc : a < C.card) (hne : ¬ C ⊆ D') :
    ∃ A : PointSet n, A.card = a+1 ∧ A ∈ ball D' a ∧ A ∉ ball C a := by
  obtain ⟨x,hx,hn⟩ := not_subset.mp hne
  obtain ⟨A,hxA,hA,ha⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (show ({x} : PointSet n).card ≤ a+1 by simp) hc
  refine ⟨A,ha,mem_ball.mpr ?_,?_⟩
  · have hlt : A ∩ D' ⊂ A := ⟨inter_subset_left,fun h =>
      hn (mem_inter.mp (h (singleton_subset_iff.mp hxA))).2⟩
    have := card_lt_card hlt
    omega
  rw [mem_ball,inter_eq_left.mpr hA,ha]
  omega

theorem residue_rigid (ht : 1 ≤ t) (hr : 3 ≤ r) (hd : Downward F) (hs : Right F)
    {a b : ℕ} (hc : C.card = t+r*a) (he : D'.card = t+r*b)
    (hl : lowRanks F r u = ball C a) (hh : highRanks F r u = ball D' b) :
    present F = absent F ∧ absent F = ball C a := by
  have h1 : ThinDifference (ball C a) (ball D' b) := by rw [← hl,← hh]; apply keep_thin hd hs
  have h2 : ThinDifference (ball D' b) (ball C a) := by rw [← hl,← hh]; apply keep_thin hd hs
  have eq := le_antisymm (thin_caps hr he hc h2) (thin_caps hr hc he h1)
  subst b
  have ac : a < C.card := by have := Nat.mul_le_mul_right a hr; omega
  have ce : C = D' := by
    by_contra ne
    have hcd : ¬ C ⊆ D' := fun h => ne (eq_of_subset_of_card_le h (by omega))
    have hdc : ¬ D' ⊆ C := fun h => ne (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨X,hx,hH,hnL⟩ := distinguishing ac hcd
    obtain ⟨Y,hy,hL,hnH⟩ := distinguishing (show a < D'.card by omega) hdc
    rw [← hl] at hL hnL
    rw [← hh] at hH hnH
    simp only [lowRanks,highRanks,keep,mem_union,mem_filter,hx,hy] at hL hnL hH hnH
    tauto
  subst D'
  have hun : lowRanks F r u ∪ highRanks F r u = absent F := by
    ext A
    have := fun h : A ∈ present F => hd.nested h
    simp only [lowRanks,highRanks,keep,mem_union,mem_filter]
    tauto
  have hin : lowRanks F r u ∩ highRanks F r u = present F := by
    ext A
    simp only [lowRanks,highRanks,keep,mem_inter,mem_union,mem_filter]
    tauto
  rw [hl,hh,union_idempotent] at hun
  rw [hl,hh,inter_self] at hin
  exact ⟨hin.symm.trans hun,hun.symm⟩
end EF
