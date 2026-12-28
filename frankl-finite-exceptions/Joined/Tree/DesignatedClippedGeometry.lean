module

public import Joined.Tree.ClippedNesting
public import Joined.Tree.DesignatedClippedPartition

@[expose] public section

open Finset Window

namespace WindowTree

/-- A union of disjoint clipped pools retains the recipient attached to each row. -/
theorem designated_clipped_partition_union {n a b d low high : ℕ} {D : Family n}
    {I P Q : Row n} {R : Fin a → Row n} {S : Fin b → Row n} (hPQ : Disjoint P Q)
    (hP : designatedClippedPartition D I d low high R P)
    (hQ : designatedClippedPartition D I d low high S Q) :
    designatedClippedPartition D I d low high (Fin.append R S) (P∪Q) := by
  obtain ⟨U,hU,hdU,hRU⟩ := hP
  obtain ⟨V,hV,hdV,hSV⟩ := hQ
  have hsubU (i : Fin a) : U i ⊆ P := by
    rw [← hU]
    exact subset_biUnion_of_mem _ (mem_univ i)
  have hsubV (i : Fin b) : V i ⊆ Q := by
    rw [← hV]
    exact subset_biUnion_of_mem _ (mem_univ i)
  refine ⟨Fin.append U V,?_,?_,?_⟩
  · rw [← hU,← hV]
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hi⟩
      refine Fin.addCases (m := a) (n := b) (motive := fun i => x ∈ Fin.append U V i → _) ?_ ?_ i hi
      · exact fun j hj => Or.inl ⟨j,by simpa using hj⟩
      · exact fun j hj => Or.inr ⟨j,by simpa using hj⟩
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · exact ⟨Fin.castAdd b i,by simpa using hi⟩
      · exact ⟨Fin.natAdd a i,by simpa using hi⟩
  · intro i
    refine Fin.addCases (m := a) (n := b) (motive := fun i => ∀ ⦃j⦄, i ≠ j →
      Disjoint (Fin.append U V i) (Fin.append U V j)) ?_ ?_ i
    · intro l j
      refine Fin.addCases (m := a) (n := b) (motive := fun j => Fin.castAdd b l ≠ j → Disjoint (Fin.append U V (Fin.castAdd b l)) (Fin.append U V j)) ?_ ?_ j
      · intro l' h
        simpa using hdU (fun he => h (congrArg (Fin.castAdd b) he))
      · intro r _
        simpa using hPQ.mono (hsubU l) (hsubV r)
    · intro r j
      refine Fin.addCases (m := a) (n := b) (motive := fun j => Fin.natAdd a r ≠ j → Disjoint (Fin.append U V (Fin.natAdd a r)) (Fin.append U V j)) ?_ ?_ j
      · intro l _
        simpa using (hPQ.mono (hsubU l) (hsubV r)).symm
      · intro r' h
        simpa using hdV (fun he => h (congrArg (Fin.natAdd a) he))
  · intro i
    refine Fin.addCases (m := a) (n := b) (motive := fun i =>
      Fin.append R S i ⊆ Fin.append U V i ∧ clippedRowPass D I d low high (Fin.append U V i)) ?_ ?_ i
    · intro j
      simpa using hRU j
    · intro j
      simpa using hSV j

/-- Adjacent shifts preserve a clipped test on a free ordered block
with fixed outside designations. -/
theorem designated_clipped_chain_nesting {m N n b K g M L : ℕ} {D : Family n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (marks : Fin b → Row n) (hfree : Disjoint (univ.map σ∪univ.map τ) (univ.biUnion marks))
    (hD : Shifted D) (hMK : M ≤ K) (s u : ℕ) :
    let lo := -(b : ℤ)*M
    let hi := (b : ℤ)*L
    let g' := b*g-(univ.biUnion marks).card
    let pass z := designatedClippedPartition D (univ.map σ) (K+g) (K-M) (K+L) marks
      (chainBlock σ τ s u (b*K) g' z ∪ univ.biUnion marks)
    (∀ z ∈ Icc lo hi, 0 ≤ ((b*K : ℕ) : ℤ)+z ∧ (s : ℤ)+(b*K : ℕ)+z ≤ m ∧
      0 ≤ (g' : ℤ)-z ∧ (u : ℤ)+(g' : ℤ)-z ≤ N) →
    ∀ z t, lo ≤ z → z ≤ t → t ≤ hi → pass t → pass z := by
  intro lo hi g' pass hsize
  refine nested_from_steps lo hi pass ?_
  intro z hzl hzh htest
  have hprev := hsize (z-1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hcur := hsize z (mem_Icc.mpr ⟨hzl.le,hzh⟩)
  obtain ⟨x,hx,y,hy,hx',hy',he⟩ := chainBlock_adjacent_exchange σ τ hd s u (b*K) g' z
    hprev.1 hcur.2.1 hcur.2.2.1 hprev.2.2.2
  let P := chainBlock σ τ s u (b*K) g' z
  let R := univ.biUnion marks
  have hRI : Disjoint R (univ.map σ) := hfree.symm.mono_right subset_union_left
  have hxR : x ∉ R := disjoint_left.mp hfree (mem_union_left _ hx)
  have hyR : y ∉ R := disjoint_left.mp hfree (mem_union_right _ hy)
  have hyI : y ∉ univ.map σ := disjoint_right.mp hd hy
  have hshift : rightShift (P∪R) x y = rightShift P x y ∪ R := by
    ext v
    simp only [rightShift,mem_insert,mem_erase,mem_union]
    by_cases hv : v = x
    · subst v
      simp [hxR]
    · tauto
  have hroom : b*(K-M) < ((P∪R) ∩ univ.map σ).card := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hRI,union_empty]
    change b*(K-M) < ((chainBlock σ τ s u (b*K) g' z) ∩ univ.map σ).card
    rw [chainBlock_inside_card σ τ hd s u z (by omega)]
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg hcur.1]
    dsimp only [lo] at hzl
    push_cast [Int.ofNat_sub hMK]
    nlinarith only [hzl]
  change designatedClippedPartition D (univ.map σ) (K+g) (K-M) (K+L) marks
    (chainBlock σ τ s u (b*K) g' (z-1) ∪ R)
  rw [he,← hshift]
  exact designated_clipped_partition_shift marks hRI hD htest (mem_union_left _ hx')
    (by simpa only [mem_union,not_or] using And.intro hy' hyR) hxR (hsep _ hx _ hy)
    (fun _ => hx) (fun j hj _ => hsep j (mem_inter.mp hj).2 y hy) (fun _ _ => hroom)

end WindowTree
